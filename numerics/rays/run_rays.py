# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Sweep the natural decomposition over a full turn of theta in the six cases (class level).

For each case and parameter: start from the decomposition of the paper on its window, cross every
Stokes direction in (theta0, theta0 + 2 pi) by the rule of gc:lem:mutation, and check on every
interval (a) numerical semiorthogonality (exact), (b) strictly increasing slopes at the midpoint,
(c) the position of the atom; then (d) the decomposition at theta0 + 2 pi equals the starting one
twisted by the canonical bundle, and (e), where c_1 is divisible by r, the decomposition at
theta0 + 2 pi / r equals the starting one twisted by O(-c_1/r) with the eigenvalues rotated.
Run:  python -I run_rays.py CASE > output/rays_CASE.txt   (CASE in X, Y, BlpX, BlpY, line, plane)
"""
import sys, math, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
import rays_cases as C
from rays_engine import sweep

def run(name, case, params):
    allok = True
    for p in params:
        spec = case['spec'](p)
        dec0, th0 = case['start'](p)
        print('\n=== %s, parameter %s, theta0 = %.6f' % (name, p, th0))
        print('    spectrum: ' + ', '.join('%s=%.5f%+.5fi' % (k, complex(v).real, complex(v).imag) for k, v in spec.items()))
        if 'beta' in case:
            print('    beta = %.6f' % case['beta'](p))
        dec = dec0.copy()
        rows, ok = sweep(dec, spec, th0, th0 + 2 * math.pi, names=case['names'])
        tw = dec0.twisted(case['omega'])
        okc = dec.labels() == tw.labels() and dec.same_spaces(tw)
        print('  full turn = twist by the canonical bundle: %s' % okc)
        okr = True
        if case['rot']:
            r, D, rl = case['rot']
            d2 = dec0.copy()
            sweep(d2, spec, th0, th0 + 2 * math.pi / r, verbose=False)
            tw = dec0.twisted(D, rl)
            okr = d2.labels() == tw.labels() and d2.same_spaces(tw)
            print('  turn by 2pi/%d = twist by O(-c_1/%d): %s' % (r, r, okr))
        interior = all(row['interior'] for row in rows)
        print('  atom interior on all %d intervals: %s;  all semiorthogonality and slope checks: %s' % (len(rows), interior, ok))
        allok &= ok and okc and okr
    print('\n%s: %s' % (name, 'ALL CHECKS PASS' if allok else 'SOME CHECK FAILED'))
    return allok

if __name__ == '__main__':
    which = sys.argv[1]
    R = sp.Rational
    if which == 'X':
        run('cubic fourfold X', C.cubic(4), [None])
    elif which == 'Y':
        run('cubic threefold Y', C.cubic(3), [None])
    elif which == 'BlpX':
        run('Bl_p X', C.point_fourfold(), [R(1, 1000), R(1, 100), R(1, 30), R(1, 20), R(1, 8)])
    elif which == 'BlpY':
        run('Bl_p Y', C.point_threefold(), [R(1, 100), R(1, 20)])
    elif which == 'line':
        run('Bl_l X', C.line(), [R(1, 100), R(17, 1000), R(1, 30), R(13, 10)])
    elif which == 'plane':
        run('Bl_P X', C.plane(), [R(1, 100), R(1, 10), R(2, 5)])
