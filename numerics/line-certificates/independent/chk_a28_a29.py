# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
# Independent check (not used in the text): different method from the certificates in ..
# independent: mpmath high precision, names by real-s continuation per lem:bll-spectrum
import mpmath as mp
mp.mp.dps = 40
def P(s):
    return [1, -16*s, 96*s**2+8, -(256*s**3+933*s), 256*s**4-4696*s**2+16, 432*s**3-6264*s, -972*s**2, 729*s**3-11664*s]
def roots(s, guess=None):
    r = mp.polyroots(P(s), maxsteps=400, extraprec=400)
    return list(r)
# names at small s
def name0(s):
    r = roots(s)
    x0 = max([z for z in r if abs(z.imag) < mp.mpf(10)**-40], key=lambda z: z.real)
    up = [z for z in r if z.imag > 0]
    xi = min(up, key=lambda z: abs(z))      # xi_+ near 0
    sat = sorted([z for z in up if z != xi], key=lambda z: z.imag)  # in: smaller Im
    return {'x0': x0, 'xp': xi, 'xm': mp.conj(xi), 'ip': sat[0], 'im': mp.conj(sat[0]), 'op': sat[1], 'om': mp.conj(sat[1])}
def follow(names, s_new):
    r = roots(s_new); out = {}
    js = []
    for k, v in names.items():
        j = min(range(len(r)), key=lambda i: abs(r[i]-v)); out[k] = r[j]; js.append(j)
    assert len(set(js)) == 7
    # check unambiguous
    return out
s = mp.mpf('1e-6'); N = name0(s)
grid = [mp.mpf('1e-6')*mp.mpf(1.02)**k for k in range(800)]
targets = [mp.mpf('1e-4'), mp.mpf('0.00827453609921'), mp.mpf('0.01'), mp.mpf('0.0123415690471'), mp.mpf('0.013058658321987917729'), mp.mpf('0.017'), mp.mpf('0.021705578124765506124'), mp.mpf(1)/30, mp.mpf('0.1'), mp.mpf('1.1580501031942265884'), mp.mpf(1), mp.mpf('1.3'), mp.mpf(2), mp.mpf('2.7'), mp.mpf('2.8')]
pts = sorted(set([g for g in grid if g < 2.8] + targets))
# refine grid steps
fine = []
for a, b in zip(pts, pts[1:]):
    n = 6
    fine += [a + (b-a)*k/n for k in range(n)]
fine.append(pts[-1])
named = {}
for sv in fine:
    N = follow(N, sv)
    for t in targets:
        if sv == t: named[t] = dict(N)
def ties(N, exclude_zero_tol=None):
    pts = [('0', mp.mpc(0))] + list(N.items()); T = []
    for i in range(len(pts)):
        for j in range(i+1, len(pts)):
            d = pts[j][1]-pts[i][1]
            a = mp.atan2(d.imag, d.real) % mp.pi
            T.append((a*180/mp.pi, pts[i][0], pts[j][0]))
    return sorted(T)
print('=== theta_1, the smallest angle between critical values (mpmath)')
for t in [mp.mpf('1e-4'), mp.mpf('0.01'), mp.mpf('0.017'), mp.mpf(1)/30, mp.mpf('0.1'), mp.mpf(1), mp.mpf('1.3'), mp.mpf(2)]:
    T = [x for x in ties(named[t]) if x[0] > mp.mpf(10)**-30 and x[0] < 180 - mp.mpf(10)**-30]
    print('  s=%s theta1=%s pair %s-%s ; next %s (%s-%s)' % (mp.nstr(t, 6), mp.nstr(T[0][0], 18), T[0][1], T[0][2], mp.nstr(T[1][0], 8), T[1][1], T[1][2]))
# thresholds independently: solve Im equalities by findroot
print('=== thresholds by findroot of Im equalities')
def imdiff(a, b, s0):
    def f(s):
        N = follow(named_near, s); return N[a].imag - N[b].imag
    return f
for (a, b, s0) in [('xp', 'ip', '0.013058658321987917729'), ('xp', 'op', '0.021705578124765506124'), ('ip', 'op', '1.1580501031942265884')]:
    s0 = mp.mpf(s0); named_near = named[s0]
    sr = mp.findroot(imdiff(a, b, s0), (s0 * (1 - mp.mpf('1e-8')), s0 * (1 + mp.mpf('1e-8'))), solver='anderson')
    Nt = follow(named_near, sr)
    T = [x for x in ties(Nt) if x[0] > mp.mpf(10)**-20 and x[0] < 180 - mp.mpf(10)**-20]
    Z = [x for x in ties(Nt) if not (x[0] > mp.mpf(10)**-20 and x[0] < 180 - mp.mpf(10)**-20)]
    print('  Im %s = Im %s at s=%s ; theta1=%s (%s-%s) next %s ; zero ties: %s' % (a, b, mp.nstr(sr, 22), mp.nstr(T[0][0], 12), T[0][1], T[0][2], mp.nstr(T[1][0], 8), [(z[1], z[2]) for z in Z]))
print('=== moduli comparison, r = xi0 - 2s')
def stat(N, s):
    r = N['x0'] - 2*s
    return {k: abs(v-2*s) - r.real for k, v in N.items() if k != 'x0'}, r
for t in targets:
    if t < 2.8:
        d, r = stat(named[t], t)
        print('  s=%-22s r=%s |ip-2s|-r=%s |op-2s|-r=%s |xp-2s|-r=%s 2s<r:%s' % (mp.nstr(t, 14), mp.nstr(r.real, 10), mp.nstr(d['ip'], 6), mp.nstr(d['op'], 6), mp.nstr(d['xp'], 6), 2*t < r.real))
# findroot for the two events
for key, s0 in [('ip', '0.00827453609921'), ('op', '0.0123415690471')]:
    s0 = mp.mpf(s0); named_near = named[s0]
    f = lambda s: (lambda N: abs(N[key]-2*s) - (N['x0']-2*s).real)(follow(named_near, s))
    sr = mp.findroot(f, (s0 * (1 - mp.mpf('1e-9')), s0 * (1 + mp.mpf('1e-9'))), solver='anderson')
    print('  |%s-2s| = r at s = %s ; f(s-1e-12)=%s f(s+1e-12)=%s' % (key, mp.nstr(sr, 20), mp.nstr(f(sr-mp.mpf('1e-12')), 3), mp.nstr(f(sr+mp.mpf('1e-12')), 3)))
# sign scan of all differences on the fine grid: count sign changes of |v-2s|-r per key
print('=== sign scan over (1e-6, 2.8): sign changes of |v-2s| - r')
N = name0(mp.mpf('1e-6')); prev = None; ch = []
for sv in fine:
    N = follow(N, sv); d, r = stat(N, sv)
    sg = {k: (v > 0) for k, v in d.items()}
    if prev:
        for k in sg:
            if sg[k] != prev[0][k]: ch.append((k, mp.nstr(prev[1], 10), mp.nstr(sv, 10)))
    prev = (sg, sv)
print('  changes:', ch, ' grid points', len(fine))
# bracket s_O exactly as stated
for sv in [mp.mpf('0.01234156904'), mp.mpf('0.01234156905')]:
    N2 = follow(named[mp.mpf('0.0123415690471')], sv); d, r = stat(N2, sv)
    print('  s=%s |op-2s|-r = %s' % (sv, mp.nstr(d['op'], 5)))
