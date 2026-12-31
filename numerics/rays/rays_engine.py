# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Mutation of a spectral semiorthogonal decomposition across all Stokes directions (class level).

Setting (Corollary tr:cor:rays).  V~ is a hypersurface of class L in a smooth
toric variety B; we work in H = H^*(B; Q) with the Euler form
    chi(a, b) = int_B L . a^vee . b . td(V~),   td(V~) = td(B)/td(L),
which descends to the ambient lattice of V~ (the quotient of H by the annihilator of L), where it
is nondegenerate.  A decomposition is an ordered list of components; each carries an eigenvalue of
the spectrum and a list of class vectors in a fixed basis of the ambient lattice (one vector for an
exceptional object, a basis of the numerical lattice for the atom).

At a Stokes direction psi* (a slope tie) the eigenvalues tied form chains u_1, ..., u_p with
u_{k+1} - u_k in e^{i psi*} R_{>0}.  Before the tie the chain is <B_{u_p}, ..., B_{u_1}>, after it
<B'_{u_1}, ..., B'_{u_{p-1}}, B_{u_p}> with N(B'_{u_k}) = { x in U + N_k : chi(U, x) = 0 },
U = sum_{l>k} N_l   (gc:lem:mutation).  This module applies that rule for theta increasing through
every tie in a given range, checks numerical semiorthogonality and the slope order on every
interval, and compares the result of a full turn with the twist by the canonical bundle.

Exact rational arithmetic (sympy) for classes; floating point for the order of the ties, which the
case scripts certify separately by ball arithmetic (certify_directions).
"""
import math, cmath, itertools
import sympy as sp


class Ambient:
    """Cohomology of a toric variety B = Q[gens]/(rels) and Euler form of a hypersurface of class L."""

    def __init__(self, gens, rels, divisors, L, top, dim):
        self.gens, self.dim, self.L = gens, dim, L
        self.G = sp.groebner(rels, *gens, order='grevlex', domain='QQ')
        self._t = sp.Symbol('_t')
        self.topmono = None
        r = sp.Poly(self.red(top), *gens)
        assert len(r.terms()) == 1, 'top class must reduce to one monomial'
        (self.topmono, self.topc), = r.terms()
        td = sp.Integer(1)
        for D in divisors:
            td = self.red(td * self.todd(D))
        self.td = self.red(td * self.itodd(L))

    def trunc(self, f):
        P = sp.Poly(sp.expand(f), *self.gens)
        return sum(c * sp.prod([g**e for g, e in zip(self.gens, m)]) for m, c in P.terms() if sum(m) <= self.dim)

    def red(self, f):
        f = self.trunc(f)
        if f == 0:
            return sp.Integer(0)
        return self.trunc(self.G.reduce(sp.expand(f))[1])

    def integ(self, f):
        P = sp.Poly(self.red(f), *self.gens)
        tot = sp.Integer(0)
        for m, c in P.terms():
            if sum(m) == self.dim:
                assert m == self.topmono, 'unexpected top monomial %s' % (m,)
                tot += c
        return tot / self.topc

    def _ser(self, fun, D):
        t = self._t
        s = sp.series(fun(t), t, 0, self.dim + 1).removeO()
        return self.red(s.subs(t, D))

    def ex(self, D):
        return self._ser(sp.exp, D)

    def todd(self, D):
        return self._ser(lambda t: t / (1 - sp.exp(-t)), D)

    def itodd(self, D):
        return self._ser(lambda t: (1 - sp.exp(-t)) / t, D)

    def dual(self, f):
        P = sp.Poly(sp.expand(f), *self.gens)
        return sum(c * (-1)**sum(m) * sp.prod([g**e for g, e in zip(self.gens, m)]) for m, c in P.terms())

    def chi(self, a, b):
        return self.integ(self.L * self.red(self.dual(a) * b) * self.td)


class Lattice:
    """Ambient lattice with a basis of classes; coordinates and Gram matrix."""

    def __init__(self, amb, basis):
        self.amb, self.basis = amb, [amb.red(b) for b in basis]
        n = len(basis)
        self.n = n
        self.G = sp.Matrix(n, n, lambda i, j: amb.chi(self.basis[i], self.basis[j]))
        assert self.G.det() != 0, 'the Euler form must be nondegenerate on the basis'
        self.Gi = self.G.inv()

    def coords(self, cls):
        return self.Gi * sp.Matrix([self.amb.chi(b, cls) for b in self.basis])

    def poly(self, v):
        return self.amb.red(sum(v[i] * self.basis[i] for i in range(self.n)))

    def chi(self, v, w):
        return (v.T * self.G * w)[0, 0]

    def twist(self, v, D):
        return self.coords(self.amb.red(self.poly(v) * self.amb.ex(D)))


def atom_basis(amb, span, left, right):
    """Basis (polynomials) of { x in span : chi(G, x) = 0 for G in right, chi(x, G) = 0 for G in left }."""
    rows = []
    for g in right:
        rows.append([amb.chi(g, x) for x in span])
    for g in left:
        rows.append([amb.chi(x, g) for x in span])
    ker = sp.Matrix(rows).nullspace()
    cls = [amb.red(sum(k[i] * span[i] for i in range(len(span)))) for k in ker]
    # reduce to a basis modulo the kernel of chi (the annihilator of L)
    out = []
    for c in cls:
        trial = out + [c]
        M = sp.Matrix([[amb.chi(a, b) for b in span] for a in trial])
        if M.rank() == len(trial):
            out = trial
    return out


def slope(u, th):
    return -(u * cmath.exp(-1j * th)).imag / math.pi


def stokes_directions(spec, lo, hi, tol=1e-9):
    """Sorted distinct psi in (lo, hi) with psi = arg(u - u') mod pi for some pair of eigenvalues."""
    ds = []
    for (a, u), (b, v) in itertools.combinations(spec.items(), 2):
        d = cmath.phase(u - v) % math.pi
        k = math.floor((lo - d) / math.pi) - 1
        while d + k * math.pi < hi + tol:
            x = d + k * math.pi
            if lo + tol < x < hi - tol:
                ds.append(x)
            k += 1
    ds.sort()
    out = []
    for d in ds:
        if not out or d - out[-1] > tol:
            out.append(d)
    return out


def chains(spec, psi, tol=1e-8):
    """Chains of eigenvalue labels tied at psi, each sorted so that u_{k+1} - u_k in e^{i psi} R_{>0}."""
    rot = {a: u * cmath.exp(-1j * psi) for a, u in spec.items()}
    scale = max(1.0, max(abs(u) for u in spec.values()))
    labs = sorted(rot, key=lambda a: rot[a].imag)
    groups, cur = [], [labs[0]]
    for a in labs[1:]:
        if abs(rot[a].imag - rot[cur[-1]].imag) < tol * scale:
            cur.append(a)
        else:
            groups.append(cur); cur = [a]
    groups.append(cur)
    return [sorted(g, key=lambda a: rot[a].real) for g in groups if len(g) > 1]


class Decomposition:
    """Ordered components: dict(label, vecs (list of column vectors), word)."""

    def __init__(self, lat, comps, atom):
        self.lat, self.comps, self.atom = lat, comps, atom

    def copy(self):
        return Decomposition(self.lat, [dict(c, vecs=list(c['vecs'])) for c in self.comps], self.atom)

    def labels(self):
        return [c['label'] for c in self.comps]

    def position(self, lab):
        return self.labels().index(lab)

    def check_semiorthogonal(self):
        """chi(later, earlier) = 0; chi(e, e) = 1 for thin components; chi nondegenerate on the atom."""
        ok = True
        for i, ci in enumerate(self.comps):
            for cj in self.comps[:i]:
                ok &= all(self.lat.chi(v, w) == 0 for v in ci['vecs'] for w in cj['vecs'])
            if ci['label'] != self.atom:
                ok &= self.lat.chi(ci['vecs'][0], ci['vecs'][0]) == 1
            else:
                M = sp.Matrix([[self.lat.chi(v, w) for w in ci['vecs']] for v in ci['vecs']])
                ok &= M.det() != 0
        return ok

    def check_slopes(self, spec, th):
        sl = [slope(spec[c['label']], th) for c in self.comps]
        return all(sl[k] < sl[k + 1] for k in range(len(sl) - 1))

    def mutate(self, spec, psi):
        """Cross the tie psi with theta increasing (gc:lem:mutation, left mutations)."""
        log = []
        for ch in chains(spec, psi):
            p = len(ch)
            pos = [self.position(a) for a in ch]
            # before: <B_{u_p}, ..., B_{u_1}> consecutive
            assert pos == list(range(pos[-1] + p - 1, pos[-1] - 1, -1)), ('chain not consecutive', ch, pos, self.labels())
            start = pos[-1]
            old = {a: self.comps[self.position(a)] for a in ch}
            new = []
            for k in range(p - 1):                      # u_1, ..., u_{p-1}
                U = [v for a in ch[k + 1:] for v in old[a]['vecs']]
                GU = sp.Matrix([[self.lat.chi(a, b) for b in U] for a in U])
                vecs = []
                for b in old[ch[k]]['vecs']:
                    rhs = -sp.Matrix([self.lat.chi(a, b) for a in U])
                    c = GU.LUsolve(rhs)
                    vecs.append(b + sum((c[i] * U[i] for i in range(len(U))), sp.zeros(self.lat.n, 1)))
                thr = ','.join(old[a]['word'] for a in reversed(ch[k + 1:]))
                word = 'L[%s](%s)' % (thr, old[ch[k]]['word'])
                new.append(dict(label=ch[k], vecs=vecs, word=word))
            new.append(old[ch[-1]])
            self.comps[start:start + p] = new
            log.append(ch)
        return log

    def mutate_down(self, spec, psi):
        """Cross the tie psi with theta decreasing (right mutations): the inverse of mutate."""
        log = []
        for ch in chains(spec, psi):
            p = len(ch)
            pos = [self.position(a) for a in ch]
            # above the tie: <B'_{u_1}, ..., B'_{u_{p-1}}, B_{u_p}> consecutive
            assert pos == list(range(pos[0], pos[0] + p)), ('chain not consecutive', ch, pos, self.labels())
            start = pos[0]
            old = {a: self.comps[self.position(a)] for a in ch}
            new = {ch[-1]: old[ch[-1]]}
            for k in range(p - 2, -1, -1):              # recover N_k = { x in U + N'_k : chi(x, U) = 0 }
                U = [v for a in ch[k + 1:] for v in new[a]['vecs']]
                GU = sp.Matrix([[self.lat.chi(a, b) for b in U] for a in U])
                vecs = []
                for b in old[ch[k]]['vecs']:
                    rhs = -sp.Matrix([self.lat.chi(b, a) for a in U])
                    c = GU.T.LUsolve(rhs)
                    vecs.append(b + sum((c[i] * U[i] for i in range(len(U))), sp.zeros(self.lat.n, 1)))
                thr = ','.join(new[a]['word'] for a in reversed(ch[k + 1:]))
                new[ch[k]] = dict(label=ch[k], vecs=vecs, word='R[%s](%s)' % (thr, old[ch[k]]['word']))
            self.comps[start:start + p] = [new[a] for a in reversed(ch)]
            log.append(ch)
        return log

    def same_spaces(self, other):
        """Componentwise equality of the spans (lines up to sign, atom as a subspace), matched by label."""
        ok = True
        for c in self.comps:
            d = other.comps[other.position(c['label'])]
            A = sp.Matrix.hstack(*c['vecs']); B = sp.Matrix.hstack(*d['vecs'])
            ok &= A.rank() == B.rank() == sp.Matrix.hstack(A, B).rank()
        return ok

    def twisted(self, D, relabel=None):
        comps = []
        for c in self.comps:
            lab = relabel[c['label']] if relabel else c['label']
            comps.append(dict(label=lab, vecs=[self.lat.twist(v, D) for v in c['vecs']], word='(%s)(x)' % c['word']))
        return Decomposition(self.lat, comps, relabel[self.atom] if relabel else self.atom)


def sweep(dec, spec, th0, th1, verbose=True, names=None, out=print):
    """Follow dec from the admissible direction th0 up to th1 > th0; report each interval."""
    ties = stokes_directions(spec, th0, th1)
    ends = [th0] + ties + [th1]
    rows = []
    ok = True
    for i in range(len(ends) - 1):
        mid = 0.5 * (ends[i] + ends[i + 1])
        so, sl = dec.check_semiorthogonal(), dec.check_slopes(spec, mid)
        pos = dec.position(dec.atom)
        interior = 0 < pos < len(dec.comps) - 1
        ok &= so and sl
        rows.append(dict(lo=ends[i], hi=ends[i + 1], labels=dec.labels(), words=[c['word'] for c in dec.comps],
                         vecs=[[list(v) for v in c['vecs']] for c in dec.comps], interior=interior, so=so, sl=sl))
        if verbose:
            out('  (%8.5f, %8.5f)  %s   semiorth %s  slopes %s  atom interior %s'
                % (ends[i], ends[i + 1], ' '.join(dec.labels()), so, sl, interior))
            out('        ' + ' | '.join(c['word'] for c in dec.comps))
            if names:
                ids = []
                for c in dec.comps:
                    if len(c['vecs']) == 1:
                        hit = [nm for nm, v in names.items() if v == c['vecs'][0] or v == -c['vecs'][0]]
                        ids.append(hit[0] if hit else '?')
                    else:
                        ids.append('[atom]')
                out('        classes: ' + ' | '.join(ids))
        if i < len(ties):
            log = dec.mutate(spec, ties[i])
            if verbose:
                out('    tie at %.6f: chains %s' % (ties[i], log))
    return rows, ok


def certify_directions(roots, prec_digits=30):
    """roots: dict label -> flint.acb (certified enclosures).  Returns the list of clusters of the
    directions arg(u - u') mod pi, each cluster a list of pairs whose enclosures overlap; distinct
    clusters are certified distinct.  A cluster with more than one pair is an exact coincidence only
    if it is forced by a symmetry; the caller checks this."""
    from flint import arb, acb
    pi = arb.pi()
    items = []
    for (a, u), (b, v) in itertools.combinations(roots.items(), 2):
        d = (u - v)
        # direction mod pi, represented by the ball of sin/cos of twice the argument
        w = d * d / (abs(d) * abs(d))            # e^{2 i arg}
        items.append(((a, b), w))
    clusters = []
    for pr, w in items:
        for cl in clusters:
            if any((w - w2).contains(0) for _, w2 in cl):
                cl.append((pr, w)); break
        else:
            clusters.append([(pr, w)])
    # merge transitively
    merged = True
    while merged:
        merged = False
        for i in range(len(clusters)):
            for j in range(i + 1, len(clusters)):
                if any((w - w2).contains(0) for _, w in clusters[i] for _, w2 in clusters[j]):
                    clusters[i] += clusters[j]; del clusters[j]; merged = True; break
            if merged:
                break
    return [[pr for pr, _ in cl] for cl in clusters]


def dualized(dec, conj, D=None):
    """The decomposition {F^vee (x) O(D)} in reversed order, with eigenvalue labels conjugated."""
    lat, amb = dec.lat, dec.lat.amb
    comps = []
    for c in reversed(dec.comps):
        vecs = []
        for v in c['vecs']:
            p = amb.dual(lat.poly(v))
            if D is not None:
                p = amb.red(p * amb.ex(D))
            vecs.append(lat.coords(p))
        comps.append(dict(label=conj[c['label']], vecs=vecs, word='(%s)^v' % c['word']))
    return Decomposition(lat, comps, conj[dec.atom])
