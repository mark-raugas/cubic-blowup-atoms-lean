# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
# Independent check (not used in the text): different method from the certificates in ..
import mpmath as mp
mp.mp.dps = 50
def P(s): return [1, -16*s, 96*s**2+8, -(256*s**3+933*s), 256*s**4-4696*s**2+16, 432*s**3-6264*s, -972*s**2, 729*s**3-11664*s]
def F(l, s):
    c = P(s); dc = [cc*(7-i) for i, cc in enumerate(c[:-1])]; return [mp.polyval(c, l), mp.polyval(dc, l)]
sol = mp.findroot(F, (mp.mpc(0, '1.8259477'), mp.mpc(0, '-0.00967646313')), tol=mp.mpf(10)**-40, maxsteps=200)
print('double root lam =', mp.nstr(sol[0], 15), ' at s =', mp.nstr(sol[1], 20))
print('q6(s) =', mp.nstr(mp.polyval([131072, 0, -4679563, 0, 43744384, 0, 4096], sol[1]), 5))
