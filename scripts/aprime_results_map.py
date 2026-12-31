#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Write the results map of CubicBlowupAtoms against "Atoms of cubic threefolds and fourfolds
under blow-up".

Usage:
    aprime_results_map.py MAIN_TEX --aux MAIN_AUX --supplement-aux SUPP_AUX
                          [--supplement-tex SUPP_TEX] [--root DIR] [--lib NAME] [--dep-root DEP]
                          --map OUT.md

MAIN_TEX is the main.tex of the paper's TeX source and MAIN_AUX the main.aux of a LaTeX run on it;
SUPP_TEX (default: supplement.tex beside MAIN_TEX) is the TeX source of the supplement to the
paper and SUPP_AUX the supplement.aux of a LaTeX run on it. The numbers of the labels of main.tex
come from MAIN_AUX, those of the labels of supplement.tex (sections S.1, S.2, ..., tables S.1,
...) from SUPP_AUX; the map prints the latter as "Supplement §S.n" or "Supplement, Table S.n".
Every label that the map cites must have a number: a label that neither file defines, or that
has no number (or "??") in the aux files, is an error. DIR (default: the
current directory) holds the library NAME (default CubicBlowupAtoms), as NAME/*.lean. DEP (default
DIR/.lake/packages/K3Atoms, present after `lake build`) holds the dependency as K3Atoms/*.lean; its
structures count as hypothesis structures too (an abstract model such as
`GluedGeometric.TwoBlock`).

The Lean docstrings name the results of the paper by their LaTeX labels: in backquotes, such as
`tr:thm:transport` or `lem:blp-spectrum`(2), or on a line `Follow-on paper: <labels>`. This script
lists, section by section of the paper, every label that a docstring cites, with the declarations
whose docstrings cite it (or the module, when only the module docstring does), and a status:

* "definition" for a `def`, `abbrev`, `inductive`, `instance` or `opaque`, and for a `structure`
  that only names something: the class rings marked `@[ext]` and the predicates named `Is...`
  (explicit roots of explicit polynomials), and for a field of such a structure or a constructor
  of an `inductive`;
* "hypothesis" for every other `structure` or `class` of the library (a hypothesis structure) and
  for each of its fields: the fields are inputs that are not formalized (cited results, or steps
  of the paper);
* "proved from hypotheses" for a theorem that takes a hypothesis structure as an argument or lives
  in its namespace, or that is in the namespace of a structure named `...Data`, `...Hyp`,
  `...Input(s)`, `...Model`, ..., or that takes hypothesis arguments (binders before the colon
  whose type is a proposition: a relation, a connective or a quantifier, or whose name starts with
  `h`) of which its docstring says that they are results taken as hypotheses or inputs, that it
  is conditional, or that it lives in an abstract model. The status comes from the signature: a
  theorem without hypothesis arguments is never conditional, whatever its docstring says (for
  example "the hypothesis of" another result that it checks);
* "proved outright" for the other theorems.

A row ties a declaration to a result; it does not claim that the declaration is the whole result.
Appendix "Formalization" of the paper summarises the formalization, and §S.1 of the supplement,
"Formalization: detailed status", says, result by result, what is proved outright, what in an
abstract model, and what is not formalized. Labels of arXiv:2608.12191v4 that the docstrings cite
(the paper lists their v4 numbers with \\vfourlabel) are listed at the end.
Errors (exit status 1): a module without a module docstring; a label cited in a docstring that the
paper, the supplement and v4-labels.tex do not define; a cited label, section or appendix without
a number in the aux files.
"""

import argparse
import os
import re
import sys
from collections import OrderedDict, defaultdict

LABEL_TOKEN = re.compile(r"`([A-Za-z]+(?::[A-Za-z0-9_.\-]+)+)`")
FOLLOW = re.compile(r"^\s*Follow-on paper:\s*(.*)$", re.M)
BARE = re.compile(r"(?<![\w`:\-])([A-Za-z]+(?::[A-Za-z0-9_\-]+)+)")
STRUCT_RE = re.compile(r"^\s*(@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)?(structure|class)\s+"
                       r"([A-Z][^\s:({\[]*)")
HYP_WORDS = re.compile(r"hypothes|abstract model|taken as|as an? inputs?\b|as inputs\b|"
                       r"[Cc]onditional|enters? as|given as|assum", re.I)
HYP_NS = re.compile(r"(Data|Hyp|Hyps|Input|Inputs|Model|Asymp|System|Setup|Hypotheses)$")
DECL_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|"
                     r"partial|unsafe)\s+)*(theorem|lemma|def|abbrev|structure|class|"
                     r"instance|inductive|opaque)\s+([^\s:({\[]+)?")
# Results of this paper whose Lean is in the dependency (k3-atoms-lean, release 4.0.0), as the
# supplement, §S.1 "Formalization: detailed status", says: label -> (module, what is checked).
DEP_ROWS = {"lem:simple-asym": ("K3Atoms.SimpleEigenvalue", "the linear-algebra steps")}
# The paper's appendix "Formalization" (in main.tex) and the section of the supplement with the
# detailed status (in supplement.tex), cited at the top of the map.
FORMAL_LABEL, DETAIL_LABEL = "app:formal", "app:formal-A"
# How the paper's own appendices differ in numbering from the sections of the supplement.
SUPP_NOTE = (", unlike the paper's supplementary appendices S1, S2, …"
             ", which are part of the paper")
ENV_NAMES = {"TheoremLetter": "Theorem", "CorollaryLetter": "Corollary", "table": "Table",
             "figure": "Figure"}


def die(msg):
    sys.stderr.write(f"aprime_results_map.py: {msg}\n")
    sys.exit(1)


def labels_of(doc):
    """The labels a docstring cites: backquoted, or on a `Follow-on paper:` line."""
    labs = LABEL_TOKEN.findall(doc)
    for m in FOLLOW.finditer(doc):
        labs += BARE.findall(m.group(1))
    return list(OrderedDict.fromkeys(labs))


def strip_tex_comments(text):
    return "\n".join(re.sub(r"(?<!\\)%.*", "", ln) for ln in text.split("\n"))


def read_tex(tex_path, aux_path):
    """The labels of a TeX file (label -> (line, environment)), its sections (line, level, label,
    starred, title, number) and the numbers of its labels (label -> (number, anchor, title)), from
    the aux file of a LaTeX run on it."""
    tex = strip_tex_comments(open(tex_path, encoding="utf-8").read())
    lines = tex.split("\n")
    # \label -> (line, environment); sections in order
    labels = OrderedDict()
    sections = []                       # (line, level, label or None, title)
    env_stack = []
    sec_re = re.compile(r"\\(section|subsection)(\*?)\{(.*)")
    for i, ln in enumerate(lines, 1):
        for m in re.finditer(r"\\begin\{([A-Za-z]+)\*?\}|\\end\{([A-Za-z]+)\*?\}|"
                             r"\\label\{([^}]+)\}", ln):
            if m.group(1):
                env_stack.append(m.group(1))
            elif m.group(2):
                if env_stack and env_stack[-1] == m.group(2):
                    env_stack.pop()
            else:
                env = next((e for e in reversed(env_stack)
                            if e[0].isupper() or e in ("equation", "align", "gather", "table",
                                                       "figure")), None)
                labels[m.group(3)] = (i, env)
        m = sec_re.match(ln.strip())
        if m:
            lab = re.search(r"\\label\{([^}]+)\}", ln)
            title = m.group(3)
            depth, out = 1, ""
            for ch in title:
                depth += ch == "{"
                depth -= ch == "}"
                if depth == 0:
                    break
                out += ch
            sections.append((i, m.group(1), lab.group(1) if lab else None, m.group(2) == "*",
                             clean_title(out)))
    numbers = {}
    aux = open(aux_path, encoding="utf-8").read()
    for ln in aux.split("\n"):
        m = re.match(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{([^}]*)\}\{(.*)\}\{([^}]*)\}\{", ln)
        if m:
            numbers[m.group(1)] = (m.group(2), m.group(5), clean_title(m.group(4)))
    # Numbers and titles of the sections, from the table of contents in the aux file: its
    # numbered entries are the unstarred \section and \subsection commands, in order.
    toc = re.findall(r"\\contentsline \{(?:sub)?section\}\{\\numberline \{([^}]*)\}(.*)\}"
                     r"\{[^{}]*\}\{[^{}]*\}\\protected@file@percent", aux)
    unstarred = [k for k, s in enumerate(sections) if not s[3]]
    if len(toc) != len(unstarred):
        die(f"{aux_path}: {len(toc)} numbered sections in the table of contents, {tex_path}: "
            f"{len(unstarred)} unstarred sections; rerun LaTeX on the current source")
    for k, (num, title) in zip(unstarred, toc):
        line, level, lab, star, _ = sections[k]
        sections[k] = (line, level, lab, star, clean_title(title), num)
    sections = [s if len(s) == 6 else s + ("",) for s in sections]
    return labels, sections, numbers


def read_v4(tex_path):
    v4 = {}
    v4_path = os.path.join(os.path.dirname(tex_path), "v4-labels.tex")
    if os.path.exists(v4_path):
        for m in re.finditer(r"\\vfourlabel\{([^}]+)\}\{([^}]*)\}", open(v4_path).read()):
            v4[m.group(1)] = m.group(2)
    else:
        sys.stderr.write(f"aprime_results_map.py: warning: no {v4_path}; the labels of "
                         "arXiv:2608.12191v4 are listed without their v4 numbers\n")
    return v4


def clean_title(t):
    t = re.sub(r"\\texorpdfstring\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}\{([^{}]*)\}", r"\2", t)
    t = re.sub(r"\\label\{[^}]*\}", "", t)
    t = re.sub(r"\\ref \{([^}]*)\}", r"`\1`", t)
    for a, b in (("\\varepsilon", "ε"), ("\\kappa", "κ"), ("\\_", "_"), ("\\,", " "),
                 ("\\'", ""), ("~", " "), ("$", "")):
        t = t.replace(a, b)
    t = re.sub(r"\\(mathcal|mathbb|mathrm|operatorname)\s*\{([^}]*)\}", r"\2", t)
    t = re.sub(r"\\([A-Za-z]+)", r"\1", t)
    return re.sub(r"[{}]", "", t).strip()


def number_of(label, numbers, where):
    """The number of LABEL in the aux file of WHERE (the paper or the supplement); an error if
    there is none."""
    num = numbers.get(label, ("",))[0]
    if not num or "?" in num:
        die(f"the label {label} of the {where} has no number in its aux file; rerun LaTeX "
            "(twice) on the current source")
    return num


def describe(label, labels, numbers, supp=False):
    """The result of LABEL as the map prints it: "Theorem 5.3", "§5.4", "(5.2)"; for a label of
    the supplement "Supplement §S.2", "Supplement, Table S.1"."""
    line, env = labels[label]
    num = number_of(label, numbers, "supplement" if supp else "paper")
    if label.split(":")[0] in ("sec", "subsec", "app") or (env is None
                                                           and "section" in numbers[label][1]):
        return f"Supplement §{num}" if supp else f"§{num}"
    if env in ("equation", "align", "gather") or label.startswith("eq:") or ":eq:" in label:
        what = f"({num})"
    else:
        name = ENV_NAMES.get(env, env) if env else ""
        what = f"{name} {num}".strip()
    return f"Supplement, {what}" if supp else what


def section_of(line, sections, numbers):
    cur_sec, cur_sub = None, None
    for s in sections:
        if s[0] > line:
            break
        if s[1] == "section":
            cur_sec, cur_sub = s, None
        else:
            cur_sub = s
    return cur_sec, cur_sub


def sec_heading(s, numbers, supp=False):
    if s is None:
        return "Supplement, front matter" if supp else "Front matter"
    num = s[5] or (numbers.get(s[2], ("", ""))[0] if s[2] else "")
    if s[3]:
        return f"Supplement, {s[4]}" if supp else s[4]
    if not num or "?" in num:
        die(f"the section {s[4]!r} of the {'supplement' if supp else 'paper'} has no number")
    return f"Supplement §{num} {s[4]}" if supp else f"{num} {s[4]}"


def read_lean(root, lib):
    """Return modules: name -> dict(title, refs=[(label, decl or None, docstring)])."""
    base = os.path.join(root, lib)
    mods = OrderedDict()
    for dirpath, _, files in os.walk(base):
        for fn in sorted(files):
            if not fn.endswith(".lean"):
                continue
            path = os.path.join(dirpath, fn)
            mod = os.path.relpath(path, root)[:-5].replace(os.sep, ".")
            mods[mod] = parse_lean(open(path, encoding="utf-8").read(), mod)
    return OrderedDict(sorted(mods.items()))


def parse_lean(text, mod):
    lines = text.split("\n")
    title, refs, ns = None, [], []
    structs = {}                        # name -> hypothesis structure?
    cur = None                          # (name, kind) of the enclosing structure/class/inductive
    i, n = 0, len(lines)
    while i < n:
        ln = lines[i]
        s = ln.strip()
        m = re.match(r"namespace\s+(\S+)", s)
        if m:
            ns.append(m.group(1))
        m = re.match(r"end\s+(\S+)\s*$", s)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
        dm0 = DECL_RE.match(ln)
        if dm0 and dm0.group(2) and not ln[:1].isspace():
            cur = (".".join(ns + [dm0.group(2)]), dm0.group(1))
        sm = STRUCT_RE.match(ln)
        if sm:
            base = sm.group(3).split(".")[-1]
            structs[base] = not ("@[ext" in (sm.group(1) or "") or re.match(r"Is[A-Z]", base))
        if s.startswith("/-!") or s.startswith("/--"):
            kind = s[:3]
            buf = [ln]
            if "-/" not in s[3:]:
                while i + 1 < n:
                    i += 1
                    buf.append(lines[i])
                    if "-/" in lines[i]:
                        break
            doc = "\n".join(buf)
            if kind == "/-!":
                if title is None:
                    t = re.search(r"^\s*#\s+(.*)$", doc, re.M)
                    title = t.group(1).strip() if t else ""
                for lab in labels_of(doc):
                    refs.append((lab, None, None))
            else:
                j = i + 1
                while j < n and (not lines[j].strip() or lines[j].strip().startswith("@[")
                                 and DECL_RE.match(lines[j]) is None):
                    j += 1
                name, kind, sig = None, None, ""
                if j < n:
                    dm = DECL_RE.match(lines[j])
                    if dm and dm.group(2):
                        kind = dm.group(1)
                        name = dm.group(2)
                        if not name.startswith("_root_."):
                            name = ".".join(ns + [name])
                        else:
                            name = name[len("_root_."):]
                        # the signature: from the name to `:=` (or `where`, `|`)
                        k, buf2 = j, []
                        while k < n and k < j + 40:
                            buf2.append(lines[k])
                            if ":=" in lines[k] or re.search(r"\bwhere\s*$", lines[k]):
                                break
                            k += 1
                        sig = "\n".join(buf2)
                        sig = sig.split(":=")[0]
                        sig = sig[sig.find(dm.group(2)) + len(dm.group(2)):]
                if (name is None and j < n and lines[j][:1].isspace() and cur
                        and cur[1] in ("structure", "class", "inductive")):
                    fm = re.match(r"\s*\|?\s*([^\s:|({\[]+)", lines[j])
                    if fm:          # a field (or constructor) of the enclosing declaration
                        name, kind, sig = f"{cur[0]}.{fm.group(1)}", cur[1] + " field", ""
                for lab in labels_of(doc):
                    refs.append((lab, name or "(unnamed)", (doc, kind, sig)))
        i += 1
    if title is None:
        die(f"{mod} has no module docstring")
    return {"title": title, "refs": refs, "structs": structs}


def natkey(s):
    """Sort key: numbers numerically, other text alphabetically ("5.10" after "5.9")."""
    return [(0, int(x), "") if x.isdigit() else (1, 0, x) for x in re.findall(r"\d+|\D+", s)]


def says_hypotheses(doc):
    """The docstring says that the declaration takes hypotheses (HYP_WORDS), not merely that it
    checks "the hypothesis of" another result or that it makes "no assumption"."""
    for m in HYP_WORDS.finditer(doc):
        before, after = doc[:m.start()], doc[m.start():]
        if re.search(r"\bthe\s+$", before) and re.match(r"hypothes[ie]s\s+of\b", after):
            continue
        if re.search(r"\bNo\s+$", before, re.I):
            continue
        return True
    return False


PROP_TYPE = re.compile(r"[=≠<>≤≥∀∃↔∧∨¬∈∉⊆⊂∣]|\b(?:Tendsto|Continuous\w*|Differentiable\w*|"
                       r"HasDerivAt|Analytic\w*|Injective|Surjective|Bijective|IsPreconnected|"
                       r"IsOpen|IsClosed|IsCompact|Nonempty|False|True)\b")


def binders(sig):
    """The binder groups `(...)`, `{...}`, `⦃...⦄` before the top-level colon of SIG (instance
    binders `[...]` are skipped), as (names, type) pairs."""
    out, i, n = [], 0, len(sig)
    pairs = {"(": ")", "{": "}", "⦃": "⦄", "[": "]"}
    while i < n:
        ch = sig[i]
        if ch == ":" and not sig.startswith(":=", i):
            break
        if ch in pairs:
            depth, j = 0, i
            while j < n:
                if sig[j] in pairs:
                    depth += 1
                elif sig[j] in pairs.values():
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            grp = sig[i + 1:j]
            if ch != "[":
                d, k = 0, 0
                while k < len(grp):
                    if grp[k] in pairs:
                        d += 1
                    elif grp[k] in pairs.values():
                        d -= 1
                    elif grp[k] == ":" and d == 0:
                        out.append((grp[:k].split(), grp[k + 1:]))
                        break
                    k += 1
            i = j + 1
        else:
            i += 1
    return out


def has_hypothesis_args(sig):
    """SIG takes a hypothesis argument: a binder whose type is a proposition (PROP_TYPE) or whose
    name starts with `h` (the naming convention for hypotheses)."""
    return any(PROP_TYPE.search(ty) or any(nm.startswith("h") for nm in names)
               for names, ty in binders(sig))


DEFINITION, HYPOTHESIS = "definition", "hypothesis"
FROM_HYP, OUTRIGHT = "proved from hypotheses", "proved outright"


def status(decl, info, hyp_structs):
    doc, kind, sig = info
    if kind in ("def", "abbrev", "inductive", "instance", "opaque"):
        return DEFINITION
    if kind in ("structure", "class"):
        return HYPOTHESIS if decl.split(".")[-1] in hyp_structs else DEFINITION
    if kind in ("structure field", "class field"):
        return HYPOTHESIS if decl.split(".")[-2] in hyp_structs else DEFINITION
    if kind == "inductive field":
        return DEFINITION
    parts = decl.split(".")[:-1]
    if any(HYP_NS.search(p) or p in hyp_structs for p in parts):
        return FROM_HYP
    if any(re.search(r"(?<![\w.])(?:[\w]+\.)*%s(?![\w])" % re.escape(h), sig)
           for h in hyp_structs):
        return FROM_HYP
    return FROM_HYP if has_hypothesis_args(sig) and says_hypotheses(doc) else OUTRIGHT


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("tex")
    ap.add_argument("--aux", required=True, help="main.aux of a LaTeX run on MAIN_TEX")
    ap.add_argument("--supplement-tex", help="default: supplement.tex beside MAIN_TEX")
    ap.add_argument("--supplement-aux", required=True,
                    help="supplement.aux of a LaTeX run on the supplement")
    ap.add_argument("--root", default=".")
    ap.add_argument("--lib", default="CubicBlowupAtoms")
    ap.add_argument("--dep-root")
    ap.add_argument("--map", required=True)
    a = ap.parse_args()
    labels, sections, numbers = read_tex(a.tex, a.aux)
    stex = a.supplement_tex or os.path.join(os.path.dirname(os.path.abspath(a.tex)),
                                            "supplement.tex")
    if not os.path.exists(stex):
        die(f"no {stex} (the supplement to the paper; give --supplement-tex)")
    slabels, ssections, snumbers = read_tex(stex, a.supplement_aux)
    both = sorted(set(labels) & set(slabels))
    if both:
        die("labels defined both in the paper and in the supplement: " + ", ".join(both))
    for lab, (L, N, where) in ((FORMAL_LABEL, (labels, numbers, "paper")),
                               (DETAIL_LABEL, (slabels, snumbers, "supplement"))):
        if lab not in L:
            die(f"the {where} defines no label {lab}")
        number_of(lab, N, where)
    v4 = read_v4(a.tex)
    bad = sorted(l for l, n in v4.items() if not n or "?" in n)
    if bad:
        die("labels of v4-labels.tex without a v4 number: " + ", ".join(bad))
    docs = {False: (labels, sections, numbers), True: (slabels, ssections, snumbers)}

    def place(lab):
        """(supp, line, section, subsection) of a label of the paper or the supplement."""
        supp = lab not in labels
        L, S, N = docs[supp]
        cur_sec, cur_sub = section_of(L[lab][0], S, N)
        return supp, L[lab][0], cur_sec, cur_sub
    mods = read_lean(a.root, a.lib)
    hyp_structs = {s for d in mods.values() for s, h in d["structs"].items() if h}
    dep = a.dep_root or os.path.join(a.root, ".lake", "packages", "K3Atoms")
    if os.path.isdir(os.path.join(dep, "K3Atoms")):
        for d in read_lean(dep, "K3Atoms").values():
            hyp_structs |= {s for s, h in d["structs"].items() if h}
    elif a.dep_root:
        die(f"no folder {dep}/K3Atoms")

    rows = defaultdict(OrderedDict)     # label -> decl -> (module, status)
    mod_only = defaultdict(list)        # label -> modules (module docstring only)
    v4_refs = defaultdict(set)          # v4 label -> modules
    other = defaultdict(set)
    mod_secs = defaultdict(set)
    for mod, d in mods.items():
        for lab, decl, doc in d["refs"]:
            if lab in labels or lab in slabels:
                supp, _, cur_sec, _ = place(lab)
                mod_secs[mod].add(sec_heading(cur_sec, docs[supp][2], supp))
                if decl is None:
                    if mod not in mod_only[lab]:
                        mod_only[lab].append(mod)
                else:
                    rows[lab].setdefault(decl, (mod, status(decl, doc, hyp_structs)))
            elif lab in v4:
                v4_refs[lab].add(mod)
            else:
                other[lab].add(mod)
    for lab in list(mod_only):
        have = {m for (m, _) in rows[lab].values()}
        mod_only[lab] = [m for m in mod_only[lab] if m not in have]

    dep_rows = {l: v for l, v in DEP_ROWS.items() if l in labels}
    missing = sorted(set(DEP_ROWS) - set(labels))
    if missing:
        die("labels of DEP_ROWS that the paper does not define: " + ", ".join(missing))
    if other:
        die("labels cited in the docstrings that neither the paper, nor the supplement, nor "
            "v4-labels.tex defines:\n" + "\n".join(
                f"  {lab} (in {', '.join(sorted(other[lab]))})" for lab in sorted(other)))
    cited = sorted(set(rows) | {l for l in mod_only if mod_only[l]} | set(dep_rows),
                   key=lambda l: place(l)[:2])
    by_section = OrderedDict()
    for lab in cited:
        supp, _, cur_sec, cur_sub = place(lab)
        N = docs[supp][2]
        key = (sec_heading(cur_sec, N, supp),
               sec_heading(cur_sub, N, supp) if cur_sub else None)
        by_section.setdefault(key, []).append(lab)

    out = []
    w = out.append
    w("# Results map: *Atoms of cubic threefolds and fourfolds under blow-up*\n")
    w(f"Generated by `scripts/aprime_results_map.py` from the paper's TeX source and the "
      f"docstrings of `{a.lib}/`. Do not edit by hand.\n")
    w("Each row ties a result of the paper, by its number and LaTeX label, to the Lean "
      "declarations whose docstrings cite it (or to a module, when only its module docstring "
      "does). The status is *definition* for a definition; *hypothesis* for a hypothesis "
      "structure or one of its fields (the fields are inputs that are not formalized: cited "
      "results, or categorical and analytic steps of the paper); *proved from hypotheses* for a "
      "theorem that takes such a structure, or results stated in its docstring, as hypotheses, "
      "or works in an abstract model; and *proved outright* for the other theorems. A row does "
      "not claim that the declaration is the whole result: Appendix "
      f"{numbers[FORMAL_LABEL][0]} of the paper, *{numbers[FORMAL_LABEL][2]}*, summarises the "
      f"formalization; §{snumbers[DETAIL_LABEL][0]} of the supplement to the paper, "
      f"*{snumbers[DETAIL_LABEL][2]}* (the supplement is in `papers/`), says, result by result, "
      "what is proved outright, what in an abstract model, and what is not formalized; and each "
      "module docstring says what it takes as input.\n")
    w("Results are numbered as in the paper; results of the supplement are cited as "
      "*Supplement*, with its numbers S.1, S.2, … (with a dot)"
      + SUPP_NOTE + ".\n")
    ndecl = sum(len(v) for v in rows.values())
    counts = defaultdict(int)
    for v in rows.values():
        for (_, st) in v.values():
            counts[st] += 1
    w(f"{len(cited)} results of the paper and its supplement, {ndecl} declaration rows ("
      + ", ".join(f"{counts[st]} {st}" for st in (OUTRIGHT, FROM_HYP, HYPOTHESIS, DEFINITION))
      + f"), {len(mods)} modules.\n")
    last_sec = None
    for (sec, sub), labs in by_section.items():
        if sec != last_sec:
            w(f"## {sec}\n")
            last_sec = sec
        if sub:
            w(f"### {sub}\n")
        w("| Result | Label | Declarations | Module | Status |")
        w("|---|---|---|---|---|")
        for lab in labs:
            supp = place(lab)[0]
            what = describe(lab, *docs[supp][::2], supp=supp)
            first = True
            for decl, (mod, st) in rows[lab].items():
                w(f"| {what if first else ''} | {'`' + lab + '`' if first else ''} | `{decl}` | "
                  f"`{mod}` | {st} |")
                first = False
            for mod in mod_only[lab]:
                w(f"| {what if first else ''} | {'`' + lab + '`' if first else ''} | "
                  f"(module docstring) | `{mod}` | see module |")
                first = False
            if lab in dep_rows:
                mod, what_dep = dep_rows[lab]
                w(f"| {what if first else ''} | {'`' + lab + '`' if first else ''} | "
                  f"({what_dep}, in the dependency) | `{mod}` (k3-atoms-lean 4.0.0) | "
                  f"see module |")
                first = False
        w("")

    w("## Modules\n")
    w("| Module | Title of the module docstring | Sections of the paper |")
    w("|---|---|---|")
    for mod, d in mods.items():
        secs = "; ".join(sorted(mod_secs[mod], key=natkey))
        w(f"| `{mod}` | {d['title'].replace('|', '\\|')} | {secs or '(supporting module)'} |")
    w("")
    if v4_refs:
        w("## Results of arXiv:2608.12191v4 cited in the docstrings\n")
        w("The modules here cite these results of arXiv:2608.12191v4 as background, or use the "
          "Lean checks of them in the dependency `K3Atoms` (k3-atoms-lean, release 4.0.0); its "
          "`docs/V4-RESULTS-MAP.md` says which of them are formalized there.\n")
        w("| Label | Number in v4 | Cited in |")
        w("|---|---|---|")
        for lab in sorted(v4_refs, key=lambda l: natkey(v4[l])):
            w(f"| `{lab}` | {v4[lab]} | {', '.join('`' + m + '`' for m in sorted(v4_refs[lab]))} |")
        w("")
    text = "\n".join(out)
    if "??" in text:
        die("the map contains \"??\" (an unresolved reference); rerun LaTeX on the current source")
    with open(a.map, "w", encoding="utf-8") as f:
        f.write(text)
    sys.stderr.write(f"aprime_results_map.py: {len(cited)} results, {ndecl} rows ("
                     + ", ".join(f"{counts[st]} {st}" for st in
                                 (OUTRIGHT, FROM_HYP, HYPOTHESIS, DEFINITION))
                     + f"), {len(mods)} modules, {len(v4_refs)} v4 labels\n")


if __name__ == "__main__":
    main()
