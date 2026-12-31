# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
"""Finds breakpoints b_0 < ... < b_k (units 1/D) for K3Atoms.PolyRootCert.segCheck on a polynomial
given by its integer coefficients (lowest first), emulating posCert / noCert / oneCert exactly
(Taylor shift S(y) = D^n p((A + H y)/D), then all coefficients of (1+y)^n S(1/(1+y)) positive).
Usage: python -I lean_segments.py COEFFS_FILE D LO HI [ROOT_LO ROOT_HI ...]
  LO, HI integers (units 1/D); optional prescribed breakpoints are inserted (e.g. tight brackets)."""
import sys
def shiftD(A, H, D, p):
    n = len(p) - 1
    # S(y) = sum_k c_k D^(n-k) (A + H y)^k, via Horner as in Lean
    out = []
    for idx in range(len(p) - 1, -1, -1):
        c = p[idx]; l = len(p) - 1 - idx   # number of higher coefficients already processed
        # out <- c*D^l + (A + H y) * out
        new = [0] * (len(out) + 1)
        for i, v in enumerate(out):
            new[i] += A * v; new[i + 1] += H * v
        if not new: new = [0]
        new[0] += c * D ** l
        out = new if out else [c * D ** l]
    return out
def taylor1(q):  # shiftD 1 1 1 q = q(1 + y)
    return shiftD(1, 1, 1, q)
def posCert(p, A, H, D):
    S = shiftD(A, H, D, p)
    if not (S[0] > 0): return False
    T = taylor1(list(reversed(S)))
    return len(T) > 0 and all(c > 0 for c in T)
def noCert(p, A, H, D): return posCert(p, A, H, D) or posCert([-c for c in p], A, H, D)
def deriv(p): return [k * p[k] for k in range(1, len(p))]
def oneCert(p, A, H, D):
    S = shiftD(A, H, D, p)
    return S[0] * sum(S) < 0 and noCert(deriv(p), A, H, D)
def segments(p, D, lo, hi, depth=0):
    if noCert(p, lo, hi - lo, D): return [(lo, hi, False)]
    if oneCert(p, lo, hi - lo, D): return [(lo, hi, True)]
    if hi - lo < 2: raise RuntimeError('cannot certify [%d, %d]' % (lo, hi))
    m = (lo + hi) // 2
    return segments(p, D, lo, m, depth + 1) + segments(p, D, m, hi, depth + 1)
def merge(segs, p, D):
    # greedy merge of consecutive no-root segments when still certified
    out = []
    for s in segs:
        if out and not out[-1][2] and not s[2] and noCert(p, out[-1][0], s[1] - out[-1][0], D):
            out[-1] = (out[-1][0], s[1], False)
        else: out.append(s)
    return out
if __name__ == '__main__':
    p = [int(x) for x in open(sys.argv[1]).read().split()]
    D = int(sys.argv[2]); lo = int(sys.argv[3]); hi = int(sys.argv[4])
    fixed = sorted(int(x) for x in sys.argv[5:])
    pts = [lo] + [f for f in fixed if lo < f < hi] + [hi]
    segs = []
    for a, b in zip(pts, pts[1:]): segs += segments(p, D, a, b)
    segs = merge(segs, p, D)
    print('breakpoints:', [segs[0][0]] + [s[1] for s in segs])
    print('tags:', [s[2] for s in segs])
    print('segments:', len(segs), ' roots:', sum(s[2] for s in segs))
