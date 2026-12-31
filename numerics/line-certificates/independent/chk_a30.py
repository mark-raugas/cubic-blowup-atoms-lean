# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
# Independent check (not used in the text): different method from the certificates in ..
# independent check of a30_crossing.py: numerical continuation along the lemma's path, winding of eta-xi, monodromy,
# argument-principle count of Sigma_l in the disc, and the double root at s_c by Newton on (lam, s).
import numpy as np, mpmath as mp
def P(s): return [1, -16*s, 96*s**2+8, -(256*s**3+933*s), 256*s**4-4696*s**2+16, 432*s**3-6264*s, -972*s**2, 729*s**3-11664*s]
def follow(prev, s):
    r = np.roots(P(s)); out = []
    for v in prev:
        d = np.abs(r - v); j = int(np.argmin(d)); out.append(r[j])
    assert len(set(np.round(out, 12))) == 7, 'ambiguous'
    return np.array(out)
# names at r0 by continuation from 1e-7 along real s
s = 1e-7; r = np.roots(P(s))
x0 = r[np.argmax(r.real)]; up = [v for v in r if v.imag > 1e-9]; xp = min(up, key=abs)
sat = sorted([v for v in up if v is not xp], key=lambda v: v.imag); ip, op = sat
cur = np.array([x0, xp, np.conj(xp), ip, np.conj(ip), op, np.conj(op)])
for sv in np.geomspace(1e-7, 1e-4, 20000): cur = follow(cur, sv)
r0, R1 = 1e-4, 0.0076
for sv in np.linspace(r0, R1, 20000): cur = follow(cur, sv)
for t in np.linspace(0, -np.pi/2, 20000): cur = follow(cur, R1*np.exp(1j*t))
so, ro = -0.0096765j, 0.0020765
start = cur.copy(); M = 200000
ang = []; 
for k in range(M + 1):
    phi = np.pi/2 + 2*np.pi*k/M
    cur = follow(cur, so + ro*np.exp(1j*phi))
    ang.append(np.angle((cur[3] - cur[1]) * np.exp(-1j*np.pi/36)))
ang = np.unwrap(np.array(ang))
print('winding of eta-xi around the circle:', (ang[-1]-ang[0])/(2*np.pi))
print('monodromy: max |track_end - track_start| =', np.max(np.abs(cur - start)))
# arcs: sequence of quadrant conditions
D = np.exp(1j*ang)
print('arg lift range start %.4f end %.4f' % (ang[0], ang[-1]))
# argument principle for Sigma_l polynomial s(s^2-16) q4 q6 on the circle
q4 = np.poly1d([32768, 0, -256965, 0, -256]); q6 = np.poly1d([131072, 0, -4679563, 0, 43744384, 0, 4096])
sig = np.poly1d([1, 0]) * np.poly1d([1, 0, -16]) * q4 * q6
phis = np.linspace(0, 2*np.pi, 400001); zz = so + ro*np.exp(1j*phis)
w = np.unwrap(np.angle(sig(zz))); print('zeros of s(s^2-16)q4q6 in the disc (argument principle):', round((w[-1]-w[0])/(2*np.pi), 6))
w = np.unwrap(np.angle(q6(zz))); print('zeros of q6 in the disc:', round((w[-1]-w[0])/(2*np.pi), 6))
# the double root at s_c: see chk_a30b.py
