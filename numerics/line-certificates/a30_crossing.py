# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""The crossing point s_c of lem:bll-crossing.
(1) Encloses the six zeros of q6(s) = 131072 s^6 - 4679563 s^4 + 43744384 s^2 + 4096 and the four
    zeros of q4 (validated isolation, flint) and lists which points of
    Sigma_l = {s (s^2 - 16) q4 q6 = 0} lie in the closed disc |s - s_o| <= r_o,
    s_o = -0.0096765 i, r_o = 0.0020765 (expected: exactly s_c).
(2) At s = s_c (a ball of radius < 1e-150) encloses the roots of P_s by Smith's theorem: approximate
    roots z_i, discs D(z_i, 7|P(z_i)/prod_{j != i}(z_i - z_j)|); every connected component of the
    union made of m discs holds exactly m roots.  Expected: five isolated discs and one component of
    two discs near 1.82595 i, which then holds a double root of P_{s_c}.
The path certificate of parts (1)-(3) of the lemma is a30_crossing_path.py.
Usage: python -I a30_crossing.py"""
from flint import arb, acb, acb_poly, fmpq_poly, fmpq, ctx
import mpmath
ctx.prec = 300
q6 = fmpq_poly([4096, 0, 43744384, 0, -4679563, 0, 131072])
q4 = fmpq_poly([-256, 0, -256965, 0, 32768])
so = acb(0, arb(-96765) / 10**7); ro = arb(20765) / 10**7
pts = [(acb(0), 's=0'), (acb(4), 's=4'), (acb(-4), 's=-4')]
pts += [(r, 'q4') for r, m in q4.complex_roots()] + [(r, 'q6') for r, m in q6.complex_roots()]
inside = []
for z, nm in pts:
    d = abs(z - so)
    st = 'inside' if d < ro else ('outside' if d > ro else 'UNDECIDED')
    if st != 'outside' or nm == 'q6':
        print('  %-4s %-60s |s - s_o| - r_o = %s  %s' % (nm, z.str(20), (d - ro).str(8), st))
    if st == 'inside': inside.append((z, nm))
    assert st != 'UNDECIDED'
assert len(inside) == 1 and inside[0][1] == 'q6'
sc = inside[0][0]
print('exactly one point of Sigma_l in the closed disc: s_c =', sc.str(30), '(radius %s)' % sc.rad().str(3))
print('distance of Sigma_l from the circle >= 1e-3 r_o:',
      all(abs(abs(z - so) - ro) > ro / 1000 for z, nm in pts))
# (2) Smith discs at s_c
def coeffs(s):  # highest first
    return [acb(1), -16*s, 96*s**2 + 8, -(256*s**3 + 933*s), 256*s**4 - 4696*s**2 + 16, 432*s**3 - 6264*s,
            -972*s**2, 729*s**3 - 11664*s]
mpmath.mp.prec = 600
scm = mpmath.mpc(float(sc.real.mid()), 0) + mpmath.mpc(0, 1) * mpmath.mpf(sc.imag.mid().str(90, radius=False).strip('[]'))
# polish: approximate roots by mpmath at high precision
cs_m = [mpmath.mpc(1), -16*scm, 96*scm**2 + 8, -(256*scm**3 + 933*scm), 256*scm**4 - 4696*scm**2 + 16,
        432*scm**3 - 6264*scm, -972*scm**2, 729*scm**3 - 11664*scm]
zm = mpmath.polyroots(cs_m, maxsteps=500, extraprec=1200)
# the double root: two approximations agree; polish it as a simple root of P' (Newton, 600 bits)
# and split it into lam +- delta so that the Smith discs are defined
dc_m = [c * (7 - k) for k, c in enumerate(cs_m[:-1])]
d2c_m = [c * (6 - k) for k, c in enumerate(dc_m[:-1])]
pairs = [(i, j) for i in range(7) for j in range(i + 1, 7) if abs(zm[i] - zm[j]) < 1e-6]
assert len(pairs) == 1
i0, j0 = pairs[0]; lam = (zm[i0] + zm[j0]) / 2
for _ in range(60):
    lam = lam - mpmath.polyval(dc_m, lam) / mpmath.polyval(d2c_m, lam)
delta = mpmath.mpf(10) ** -60 * (1 + 1j)
zm = list(zm); zm[i0] = lam + delta; zm[j0] = lam - delta
def toacb(z):
    return acb(arb(mpmath.nstr(z.real, 170, strip_zeros=False)).mid(), arb(mpmath.nstr(z.imag, 170, strip_zeros=False)).mid())
zs = [toacb(z) for z in zm]
cs = coeffs(sc)
def horner(cs, z):
    v = acb(0)
    for c in cs: v = v * z + c
    return v
D = []
for i in range(7):
    den = acb(1)
    for j in range(7):
        if j != i: den *= zs[i] - zs[j]
    D.append((zs[i], (abs(horner(cs, zs[i]) / den) * 7).upper()))
# components
n = 7; parent = list(range(n))
def find(a):
    while parent[a] != a: a = parent[a]
    return a
for i in range(n):
    for j in range(i + 1, n):
        if not (abs(D[i][0] - D[j][0]) > D[i][1] + D[j][1]): parent[find(i)] = find(j)
comps = {}
for i in range(n): comps.setdefault(find(i), []).append(i)
for c in comps.values():
    cen = D[c[0]][0]; rad = max(abs(D[i][0] - cen) + D[i][1] for i in c)
    print('  component of %d disc(s): centre %s, contained in a disc of radius %s' % (len(c), cen.str(12), rad.str(3)))
two = [c for c in comps.values() if len(c) == 2]
assert len(two) == 1 and all(len(c) == 1 for c in comps.values() if c is not two[0])
cen = D[two[0][0]][0]
print('=> P_{s_c} has a double root in a disc of radius < 1e-28 about', cen.str(15), '(the meeting value of xi and eta)')
