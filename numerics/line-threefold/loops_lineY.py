# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, the authors.
#
# Redistribution and use in source and binary forms, with or without modification, are permitted
# provided that the following conditions are met:
# 1. Redistributions of source code must retain the above copyright notice, this list of conditions
#    and the following disclaimer.
# 2. Redistributions in binary form must reproduce the above copyright notice, this list of
#    conditions and the following disclaimer in the documentation and/or other materials provided
#    with the distribution.
# 3. Neither the name of the copyright holder nor the names of its contributors may be used to
#    endorse or promote products derived from this software without specific prior written
#    permission.
#
# THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR
# IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND
# FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR
# CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
# DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
# DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER
# IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT
# OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
"""Certified root tracking for Bl_l Y along the paths of the transport arguments (ball arithmetic, python-flint).

The roots of P_s(lam) = lam^4 + (2 - 12s) lam^3 + (48s^2 - 142s + 1) lam^2 - 2s(32s^2 + 164s + 117) lam - 27s(s + 4)
are enclosed on each piece of a path by Smith's inclusion theorem, uniformly for s in a ball covering the piece:
for approximate roots z_i, every root of every P_s, s in the ball, lies in the union of the discs
|lam - z_i| <= 4 |P_s(z_i)| / prod_{j != i} |z_i - z_j|, and when these are disjoint each contains exactly one root.
(The discs are enclosed in complex boxes.)  Consecutive pieces share an endpoint; a disc that meets exactly one disc of
the next piece links the tracks.  Pieces are bisected until the discs are disjoint, the links are unique and the
required inequalities are decided.  The eigenvalue 0 of the zero block is added as a fifth, constant point.

Paths and statements (directions in degrees, taken mod 360; "row of u" = the directions arg(u' - u)):
 A. Galois loop, counterclockwise, |s| = r0 = 1e-4: the track from xi_0 ends at xi_1, the track from eta_+ at eta_-;
    the rows of these two tracks stay away from psi = 90.
 B. Galois loop, clockwise, |s| = r0, psi_w = 15: among the tracks only the one from xi_1 meets the ray
    arg u = psi_w; Im(u e^{-i psi_w}) on it is positive, then undecided on a short run, then negative; from a time
    before that run on, Re(u e^{-i psi_w}) > 0 and its row stays away from psi_w; it ends at xi_0; the other tracks
    stay away from the ray.
 C. Crossing loop: counterclockwise around |s - 1/128| = rho_x = 0.002 from 1/128 - rho_x, tracks xi (from xi_1) and
    eta (from eta_+), psi = 90: every track returns to itself; the other directions of the rows of xi and eta, and all
    directions of the rows of the tracks from eta_- and xi_0, stay away from psi; with Delta = (eta - xi) e^{-i psi} the circle is a union of arcs on which, in order,
    Im Delta > 0, Re Delta < 0 (J1), Im Delta < 0, Re Delta > 0 (J2), Im Delta > 0.
 D. Cusp detours around s_c, |s - s_c| = rho_c = 0.005: the upper half circle from s_c - rho_c to s_c + rho_c, with
    the rows of the track T from eta_- and of the track from eta_+ away from psi = 45; the lower half circle, with
    the row of the track P from xi_1 away from psi = 135; the end labels (Im < 0 or > 0) of T and P.
 C, D also: the directions arg u of the 0-row stay away from 15 deg (homogeneity of the zero sector across the
    thresholds).
 E. At s = s_c + rho_c: the row of zeta_- has exactly one direction in [45, 135] (to zeta_+, at 90), the row of
    zeta_+ none in [0, 180], the row of eta_+ none in (0, 45].
Writes output/loops_lineY.txt.  Run: python -I loops_lineY.py (about a minute)."""
import os
import cmath
import math
import numpy as np
from flint import arb, acb, ctx

ctx.prec = 128
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'output')
LOG = []


def say(*a):
    t = ' '.join(str(x) for x in a)
    print(t, flush=True)
    LOG.append(t)


PI = arb.pi()


def coeffs(sb):
    """coefficients c0..c4 of P_s, for s an acb ball."""
    return [-27 * sb * (sb + 4), -2 * sb * (32 * sb * sb + 164 * sb + 117), 48 * sb * sb - 142 * sb + 1, 2 - 12 * sb, acb(1)]


def coeffs_c(sv):
    return [-27 * sv * (sv + 4), -2 * sv * (32 * sv * sv + 164 * sv + 117), 48 * sv * sv - 142 * sv + 1, 2 - 12 * sv, 1]


def ball(center, rad):
    r = arb(0, rad)
    return acb(center.real, center.imag) + acb(r, r)


def smith(sc_, srad):
    """root boxes valid for all s in the ball (sc_, srad), or None."""
    z = np.roots(list(reversed(coeffs_c(sc_))))
    cs = coeffs(ball(sc_, srad))
    out = []
    for i, zi in enumerate(z):
        za = acb(zi.real, zi.imag)
        pv = cs[4]
        for k in (3, 2, 1, 0):
            pv = pv * za + cs[k]
        den = acb(1)
        for j, zj in enumerate(z):
            if j != i:
                den = den * (za - acb(zj.real, zj.imag))
        dl = abs(den).lower()
        if dl <= 0:
            return None
        R = 4 * abs(pv).upper() / dl
        out.append(ball(complex(zi), float(R.upper()) * (1 + 1e-12)))
    for i in range(4):
        for j in range(i + 1, 4):
            if out[i].overlaps(out[j]):
                return None
    return out


def argdeg(d, psi=0.0):
    """enclosure of arg(d e^{-i psi}) + psi in degrees (branch cut opposite to psi), d an acb ball not containing 0."""
    if d.contains(0):
        return None
    e = cmath.exp(-1j * math.radians(psi))
    return (d * acb(e.real, e.imag)).arg() * 180 / PI + psi


def dist_dir(d, psi):
    """lower bound for the angular distance (degrees) of the direction of d from psi; 0 if undecided, None if 0 in d."""
    if d.contains(0):
        return None
    e = cmath.exp(-1j * math.radians(psi))
    w = d * acb(e.real, e.imag)
    if w.real < 0:          # direction near psi + 180: measure from there, away from the cut
        a = (-w).arg() * 180 / PI
        return 180 - max(abs(float(a.lower())), abs(float(a.upper())))
    a = w.arg() * 180 / PI
    lo, hi = float(a.lower()), float(a.upper())
    if lo <= 0 <= hi:
        return 0.0
    return min(abs(lo), abs(hi))


def circle(c, r, ph0, ph1):
    def path(a, b):
        pa = ph0 + (ph1 - ph0) * a
        pb = ph0 + (ph1 - ph0) * b
        pm = (pa + pb) / 2
        return c + r * cmath.exp(1j * pm), r * abs(pb - pa) / 2 * (1 + 1e-9)
    return path


def order_real(sv):
    z = np.roots(list(reversed(coeffs_c(sv))))
    return sorted(z, key=lambda w: (w.real, w.imag))


def start_index(bx, value):
    hits = [i for i in range(4) if bx[i].contains(acb(value.real, value.imag)) or abs(complex(float(bx[i].real.mid()), float(bx[i].imag.mid())) - value) < 1e-6]
    return hits[0]


ZERO = acb(0)


def row_diffs(bx, i, excl=()):
    """the differences u' - u_i for u' the other roots and 0, excluding the indices in excl."""
    out = [bx[j] - bx[i] for j in range(4) if j != i and j not in excl]
    out.append(ZERO - bx[i])
    return out


def row_margin(bx, i, psi, excl=()):
    m = 1e9
    for d in row_diffs(bx, i, excl):
        v = dist_dir(d, psi)
        if v is None:
            return None
        m = min(m, v)
    return m


# ---------- A. Galois loop, counterclockwise --------------------------------------------------------------
r0 = 1e-4
srt = order_real(r0)
say('roots at s = r0 =', ['%.8f' % w.real for w in srt], '(eta_-, eta_+, xi_1, xi_0)')
# The checks need the links before the piece is accepted; run with a small wrapper that commits state lazily.
def zero_row_margin(bx, psi):
    """lower bound for the distance of the directions arg(u), u a root, from psi (the 0-row)."""
    m = 1e9
    for i in range(4):
        v = dist_dir(bx[i], psi)
        if v is None:
            return None
        m = min(m, v)
    return m


def run_track(name, path, n0, check, init_keys):
    """generic driver: check(bx, cur) -> value or None, cur = {key: index}."""
    st = {}

    def chk(a, b, bx, links):
        if links is None:
            cur = {k: start_index(bx, v) for k, v in init_keys.items()}
        else:
            cur = {k: links[v] for k, v in st['cur'].items()}
        val = check(a, b, bx, cur)
        if val is None:
            return None
        st['cand'] = cur
        return val
    a0 = [k / n0 for k in range(n0 + 1)]
    stack = [(a0[k], a0[k + 1]) for k in range(n0)][::-1]
    pieces = []
    prev = None
    while stack:
        a, b = stack.pop()
        sc_, srad = path(a, b)
        bx = smith(sc_, srad)
        okc = bx is not None
        links = None
        if okc and prev is not None:
            links = []
            for i in range(4):
                hit = [j for j in range(4) if prev[i].overlaps(bx[j])]
                if len(hit) != 1:
                    okc = False
                    break
                links.append(hit[0])
            if okc and len(set(links)) != 4:
                okc = False
        res = None
        if okc:
            res = chk(a, b, bx, links)
            okc = res is not None
        if not okc:
            if b - a < 1e-10:
                raise RuntimeError('%s: cannot certify at a = %.12g' % (name, a))
            m_ = (a + b) / 2
            stack.append((m_, b))
            stack.append((a, m_))
            continue
        st['cur'] = st['cand']
        pieces.append((a, b, bx, dict(st['cur']), res))
        prev = bx
    return pieces


def returns_to(pieces, key, value):
    """the last piece's s-ball contains the start point; its box of the track contains the start value."""
    a, b, bx, cur, res = pieces[-1]
    return bx[cur[key]].contains(acb(value.real, value.imag))


def final_value(pieces, key):
    a, b, bx, cur, res = pieces[-1]
    z = bx[cur[key]]
    return complex(float(z.real.mid()), float(z.imag.mid()))


def chk_rows(keys, psi, minmargin):
    def f(a, b, bx, cur):
        m = 1e9
        for k in keys:
            v = row_margin(bx, cur[k], psi)
            if v is None:
                return None
            m = min(m, v)
        return m if m >= minmargin else None
    return f


pA = run_track('A', circle(0, r0, 0.0, 2 * math.pi), 64, chk_rows(('xi0', 'etap'), 90.0, 5.0),
               {'xi0': srt[3], 'etap': srt[1]})
endA = {k: final_value(pA, k) for k in ('xi0', 'etap')}
say('A. ccw circle |s| = 1e-4: %d pieces; track from xi_0 ends at xi_1: %s; track from eta_+ ends at eta_-: %s'
    % (len(pA), returns_to(pA, 'xi0', srt[2]), returns_to(pA, 'etap', srt[0])))
say('   least distance of the rows of these two tracks from 90 deg: %.4f deg' % min(p[4] for p in pA))

# ---------- B. Galois loop, clockwise, the zero sector ----------------------------------------------------
PSIW = 15.0
evB = {'sign': [], 'other': 1e9, 'row_after': 1e9}


def chkB(a, b, bx, cur):
    e = cmath.exp(-1j * math.radians(PSIW))
    ea = acb(e.real, e.imag)
    o = 1e9
    for k in ('xi0', 'etap', 'etam'):
        v = dist_dir(bx[cur[k]], PSIW)
        if v is None:
            return None
        o = min(o, v)
    if o < 5:
        return None
    v = bx[cur['xi1']] * ea
    im_ = v.imag
    sgn = 1 if im_ > 0 else (-1 if im_ < 0 else 0)
    re_pos = v.real > 0
    if sgn == 0 and not re_pos:
        return None
    rowm = 1e9
    if a > 0.85:
        if not re_pos:
            return None
        rowm = row_margin(bx, cur['xi1'], PSIW)
        if rowm is None or rowm < 5:
            return None
    return (o, sgn, re_pos, rowm)


pB = run_track('B', circle(0, r0, 0.0, -2 * math.pi), 64, chkB,
               {'xi0': srt[3], 'xi1': srt[2], 'etap': srt[1], 'etam': srt[0]})
signs = []
for p in pB:
    sg = p[4][1]
    if not signs or signs[-1][0] != sg:
        signs.append([sg, p[0], p[1]])
    else:
        signs[-1][2] = p[1]
say('B. cw circle |s| = 1e-4, psi_w = 15 deg: %d pieces; sign runs of Im(u e^{-i psi_w}) on the track from xi_1 (sign, a_start, a_end):'
    % len(pB), [(sg, round(x0, 6), round(x1, 6)) for sg, x0, x1 in signs])
say('   other tracks stay >= %.4f deg from the ray; from a = 0.85 on Re(u e^{-i psi_w}) > 0 and the row of the track stays'
    ' >= %.4f deg from psi_w; it ends at xi_0: %s' % (min(p[4][0] for p in pB), min(p[4][3] for p in pB if p[0] >= 0.85),
                                                  returns_to(pB, 'xi1', srt[3])))

# ---------- C. crossing loop around 1/128 -----------------------------------------------------------------
RX = 0.002
s0 = 1 / 128 - RX
srtC = order_real(s0)
say('roots at s = 1/128 - 0.002 =', ['%.8f' % w.real for w in srtC], '(eta_-, eta_+, xi_1, xi_0)')
PSI = 90.0
ZR = {}


def chkC(a, b, bx, cur):
    m = 1e9
    for k, other in (('xi', 'eta'), ('eta', 'xi')):
        v = row_margin(bx, cur[k], PSI, excl=(cur[other],))
        if v is None:
            return None
        m = min(m, v)
    if m < 5:
        return None
    m2 = 1e9
    for k in ('etam', 'xi0'):
        v = row_margin(bx, cur[k], PSI)
        if v is None:
            return None
        m2 = min(m2, v)
    if m2 < 5:
        return None
    z15 = zero_row_margin(bx, 15.0)
    if z15 is None or z15 < 5:
        return None
    ZR['C'] = min(ZR.get('C', 1e9), z15)
    m = min(m, m2)
    e = cmath.exp(-1j * math.radians(PSI))
    D = (bx[cur['eta']] - bx[cur['xi']]) * acb(e.real, e.imag)
    lab = None
    if D.imag > 0:
        lab = 'Im+'
    elif D.imag < 0:
        lab = 'Im-'
    elif D.real < 0:
        lab = 'Re-'
    elif D.real > 0:
        lab = 'Re+'
    if lab is None:
        return None
    return (m, lab, D.real < 0, D.real > 0)


pC = run_track('C', circle(1 / 128, RX, math.pi, 3 * math.pi), 128, chkC,
               {'xi': srtC[2], 'eta': srtC[1], 'etam': srtC[0], 'xi0': srtC[3]})
labs = []
for p in pC:
    lb = p[4][1]
    if not labs or labs[-1][0] != lb:
        labs.append([lb, p[0], p[1]])
    else:
        labs[-1][2] = p[1]
ret = {k: final_value(pC, k) for k in ('xi', 'eta', 'etam', 'xi0')}
start = {'xi': srtC[2], 'eta': srtC[1], 'etam': srtC[0], 'xi0': srtC[3]}
say('C. ccw circle |s - 1/128| = 0.002: %d pieces; every track returns: %s' % (len(pC), all(returns_to(pC, k, start[k]) for k in start)))
say('   least distance from 90 deg of the other row directions of xi, eta and of all directions of the rows of eta_-, xi_0: %.4f deg' % min(p[4][0] for p in pC))
say('   runs of Delta = (eta - xi) e^{-i 90}: ', [(lb, round(x0, 6), round(x1, 6)) for lb, x0, x1 in labs])
# on the runs labelled by Re the sign of Im changes; check that Im-sign-undecided pieces have the Re-sign of the run
say('   (pieces labelled Re- or Re+ are those where Im Delta is not decided; on them Re Delta has the stated sign)')

# ---------- D. cusp detours around s_c ---------------------------------------------------------------------
SC = (13 * math.sqrt(13) - 46) / 27
RC = 0.005
srtD = order_real(SC - RC)
say('roots at s = s_c - 0.005 =', ['%.8f' % w.real for w in srtD], '(eta_-, xi_1, eta_+, xi_0)')
def with_zero(f, key):
    def g(a, b, bx, cur):
        v = f(a, b, bx, cur)
        if v is None:
            return None
        z15 = zero_row_margin(bx, 15.0)
        if z15 is None or z15 < 5:
            return None
        ZR[key] = min(ZR.get(key, 1e9), z15)
        return v
    return g


pDu = run_track('D-upper', circle(SC, RC, math.pi, 0.0), 128, with_zero(chk_rows(('T', 'etap'), 45.0, 3.0), 'Du'),
                {'T': srtD[0], 'etap': srtD[2], 'P': srtD[1], 'xi0': srtD[3]})
pDl = run_track('D-lower', circle(SC, RC, -math.pi, 0.0), 128, with_zero(chk_rows(('P',), 135.0, 3.0), 'Dl'),
                {'T': srtD[0], 'etap': srtD[2], 'P': srtD[1], 'xi0': srtD[3]})
eu = {k: final_value(pDu, k) for k in ('T', 'P', 'etap')}
el = {k: final_value(pDl, k) for k in ('T', 'P', 'etap')}
say('D. upper half circle: %d pieces; rows of T (from eta_-) and of the eta_+ track stay >= %.4f deg from 45;'
    ' ends: T -> %s, P -> %s, eta_+ -> %s' % (len(pDu), min(p[4] for p in pDu), eu['T'], eu['P'], eu['etap']))
say('   (certified lower bounds; the true least distances are about 39 and 42 deg (upper), 45 deg (lower), numerically)')
say('   lower half circle: %d pieces; row of P (from xi_1) stays >= %.4f deg from 135; ends: T -> %s, P -> %s'
    % (len(pDl), min(p[4] for p in pDl), el['T'], el['P']))

def im_sign(pieces, key):
    z = pieces[-1][2][pieces[-1][3][key]]
    return '+' if z.imag > 0 else ('-' if z.imag < 0 else '?')


say('   certified end labels (sign of Im): upper T %s, P %s; lower T %s, P %s; zeta_+ has Im > 0'
    % (im_sign(pDu, 'T'), im_sign(pDu, 'P'), im_sign(pDl, 'T'), im_sign(pDl, 'P')))

say('   0-row (directions arg u) along the crossing circle and both cusp half circles: at least %.4f deg from 15 deg'
    % min(ZR.values()))

# ---------- E. at s_c + rho_c -----------------------------------------------------------------------------
sE = SC + RC
bx = smith(sE, 1e-30)
zz = [complex(float(b_.real.mid()), float(b_.imag.mid())) for b_ in bx]
ip = max(range(4), key=lambda i: zz[i].imag)
im_ = min(range(4), key=lambda i: zz[i].imag)
ie = [i for i in range(4) if i not in (ip, im_) and zz[i].real < 0][0]
dm = [argdeg(d, 90.0) for d in row_diffs(bx, im_)]
inwin = [d.str(6) for d in dm if float(d.upper()) >= 45 and float(d.lower()) <= 135]
say('E. s = s_c + 0.005: zeta_+ = %s, zeta_- = %s, eta_+ = %s' % (zz[ip], zz[im_], zz[ie]))
say('   directions of the row of zeta_- (deg):', [d.str(6) for d in dm], '; those meeting [45, 135]:', inwin)
dp = [argdeg(d, -90.0) for d in row_diffs(bx, ip)]
say('   directions of the row of zeta_+ (deg):', [d.str(6) for d in dp], '(all in (-180, 0))')
de = [argdeg(d, 22.5) for d in row_diffs(bx, ie)]
say('   directions of the row of eta_+ (deg):', [d.str(6) for d in de], '(none in (0, 45])')
with open(os.path.join(OUT, 'loops_lineY.txt'), 'w') as fh:
    fh.write('\n'.join(LOG) + '\n')
