#!/usr/bin/env python3
"""
nt_uniform23.py -- finite checks for the proof of Theorem `thm:nottough`
(paper/sec_nottough.tex and paper/app_nottough.tex), in the division of the
range of kappa used there:

    kappa <= 12        by hand (Lemma lem:nt-small);
    13 <= kappa <= 22  criterion (N1) alone (Lemma lem:nt-finite);
    kappa >= 23        uniform argument (Proposition prop:nt-uniform), whose
                       only finite step is the certificate of Case B of
                       Lemma lem:nt-ineq4 at kappa0 = 23.

Written from the definitions in the paper, independently of nt_tuples.py
(whose results it is compared with at the end).  Standard library only;
exact integer / rational arithmetic throughout.

Run:  python3 nt_uniform23.py > nt_uniform23_run.log

Sections
  1. (ON THE PROOF PATH) Tuple space T_kappa and criterion (N1) for
     13 <= kappa <= 22: no tuple fails (N1).
  2. (ON THE PROOF PATH) Case B certificate: the 442 triples (Gamma, j', beta);
     for each, the quadratic Q(kappa) is recovered by exact interpolation of
     its defining expression, compared with the coefficient formulas printed
     in the appendix, and c2 > 0, Q'(23) > 0, Q(23) > 0 are checked.
  3. (CONFIRMATION) Case A at kappa >= 23: the bound F(0) > (3/4) kappa (kappa-22)
     and F(j') >= F(0) on a box; and inequality (4) itself, for every sigma,
     with the weakest admissible Omega', r', for 23 <= kappa <= 40.
  4. (FOR THE REMARK ON 23 <= kappa <= 31) criteria (N1), (N2), (N2+) on
     T_kappa for 23 <= kappa <= 31.
"""
import sys
from fractions import Fraction as Fr

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("  **FAILED**: " + msg)


# ---------------------------------------------------------------------------
# 1. Tuple space and (N1)
# ---------------------------------------------------------------------------
def T(k):
    """(r,q,p,D) in Z^4 with 3 <= p <= D <= k-3, r >= k+D, q >= 0,
    r+q <= 2k-2, q+D <= k-2, r+q+p >= 2k+1.  (Bounds for the loops:
    r <= 2k-2, q <= k-2.)"""
    out = []
    for r in range(0, 2 * k - 1):
        for q in range(0, k - 1):
            for p in range(3, k - 2):
                for D in range(p, k - 2):
                    if (r >= k + D and r + q <= 2 * k - 2 and q + D <= k - 2
                            and r + q + p >= 2 * k + 1):
                        out.append((r, q, p, D))
    return out


def g(k, r, q, p, D):
    w = r + q
    jp = r + q + p - 2 * k - 1
    return (k * w ** 2 - (2 * k ** 2 - 3 * k - 2 * D) * w - 2 * k * r
            + 2 * (k - p + 3 + jp) * (p * k - D))


def Omega(k, r, q, p, D):
    jp = r + q + p - 2 * k - 1
    return k * (2 + jp) + D + p + q


def N1(k, t):
    return g(k, *t) > 0


def N2plus(k, t):
    r, q, p, D = t
    return ((D - p) // 2) * (k - 2) < Omega(k, *t)


def N2(k, t):
    r, q, p, D = t
    return q <= D - p + 2 and N2plus(k, t)


def section1():
    print("=" * 78)
    print("1. (N1) on T_kappa, 13 <= kappa <= 22   [on the proof path]")
    tot = 0
    sizes = {}
    for k in range(12, 23):
        TT = T(k)
        bad = [t for t in TT if not N1(k, t)]
        mn = min(g(k, *t) for t in TT)
        arg = min(TT, key=lambda t: g(k, *t))
        sizes[k] = len(TT)
        tag = "" if k >= 13 else "   (kappa = 12 is covered by hand; informational)"
        print("   kappa=%2d  |T|=%5d  tuples failing (N1): %d   min g = %d at %s%s"
              % (k, len(TT), len(bad), mn, arg, tag))
        if k >= 13:
            tot += len(TT)
            check(not bad, "(N1) fails at kappa=%d: %s" % (k, bad[:3]))
    print("   total |T_kappa| for 13 <= kappa <= 22: %d; every tuple satisfies (N1)." % tot)
    return sizes


# ---------------------------------------------------------------------------
# 2. Case B certificate at kappa0 = 23
# ---------------------------------------------------------------------------
def triples():
    out = []
    for G in range(6, 18):
        for jp in range(0, G - 4):
            for B in range(max(6, 2 * jp + 5), G + jp + 1):
                out.append((G, jp, B))
    return out


def Qdef(G, jp, B, k):
    """2*Omega'*r' - beta (p+7+j')(kappa-2) with Omega' = (2+j')kappa+2p+beta,
    r' = kappa+p+beta and 2p = kappa+1-Gamma (sigma = 4)."""
    k = Fr(k)
    p = (k + 1 - G) / 2
    Om = (2 + jp) * k + 2 * p + B
    r = k + p + B
    return 2 * Om * r - B * (p + 7 + jp) * (k - 2)


def coeffs_paper(G, jp, B):
    c2 = Fr(3 * (3 + jp)) - Fr(B, 2)
    c1 = Fr((3 + jp) * (1 - G + 2 * B) + 3 * (1 - G + B)) - Fr(B, 2) * (13 - G + 2 * jp)
    c0 = Fr((1 - G + B) * (1 - G + 2 * B) + B * (15 - G + 2 * jp))
    return c2, c1, c0


def interp(G, jp, B):
    q0, q1, q2 = Qdef(G, jp, B, 0), Qdef(G, jp, B, 1), Qdef(G, jp, B, 2)
    c0 = q0
    c2 = (q2 - 2 * q1 + q0) / 2
    c1 = q1 - q0 - c2
    return c2, c1, c0


def section2(k0=23):
    print("=" * 78)
    print("2. Case B (sigma = 4) certificate at kappa0 = %d   [on the proof path]" % k0)
    TR = triples()
    print("   triples (Gamma, j', beta): 6 <= Gamma <= 17, 0 <= j' <= Gamma-5, "
          "max(6, 2j'+5) <= beta <= Gamma+j'.  Number: %d" % len(TR))
    check(len(TR) == 442, "number of triples")
    # Gamma = 5 would need beta in [6, 5]: empty
    check(len([B for B in range(6, 5 + 0 + 1)]) == 0, "Gamma = 5 contributes")
    minc2 = minQp = minQ = None
    for t in TR:
        c2, c1, c0 = interp(*t)
        # the defining expression is a polynomial of degree <= 2 in kappa:
        for k in (3, 7, 23, 32, 101, Fr(55, 7)):
            check(c2 * k * k + c1 * k + c0 == Qdef(*t, k), "degree of Q at %s" % (t,))
        check((c2, c1, c0) == coeffs_paper(*t), "coefficient formulas at %s" % (t,))
        Qp = 2 * c2 * k0 + c1
        Q = c2 * k0 * k0 + c1 * k0 + c0
        check(c2 > 0 and Qp > 0 and Q > 0, "certificate at %s" % (t,))
        if minc2 is None or c2 < minc2[0]:
            minc2 = (c2, t)
        if minQp is None or Qp < minQp[0]:
            minQp = (Qp, t)
        if minQ is None or Q < minQ[0]:
            minQ = (Q, t)
    print("   min c2 = %s at %s" % minc2)
    print("   min Q'(%d) = 2*%d*c2 + c1 = %s at %s" % (k0, k0, minQp[0], minQp[1]))
    print("   min Q(%d) = %s at %s" % (k0, minQ[0], minQ[1]))
    print("   => for all 442 triples: c2 > 0, Q'(%d) > 0, Q(%d) > 0, hence Q > 0 on [%d, oo)."
          % (k0, k0, k0))
    return minc2, minQp, minQ


# ---------------------------------------------------------------------------
# 3. Case A and inequality (4): confirmations
# ---------------------------------------------------------------------------
def section3(k_lo=23, k_hi=40):
    print("=" * 78)
    print("3. Confirmations for kappa >= 23 (not on the proof path)")
    # F(0) > (3/4) kappa (kappa - 22) and F(j') >= F(0) on a box
    n = 0
    for k in range(k_lo, k_hi + 1):
        for p in range(0, k // 2 + 1):
            for B in range(6, k + 2):
                for jp in range(0, 12):
                    if 2 * jp + 5 > B:
                        continue
                    n += 1
                    def F(j):
                        return (((2 + j) * k + 2 * p + B) * (k + p + B) - 2 * B * (k - 3)
                                - (Fr(15, 2) + Fr(j, 3)) * (p + 3 + j) * (k - 3))
                    check(F(0) > Fr(3, 4) * k * (k - 22), "F(0) bound at %s" % ((k, p, B),))
                    check(F(jp) >= F(0), "F(j') >= F(0) at %s" % ((k, p, B, jp),))
    print("   Case A: F(0) > (3/4)kappa(kappa-22) and F(j') >= F(0) for kappa=%d..%d, "
          "0 <= p <= kappa/2, 6 <= beta <= kappa+1, 0 <= j' <= 11, 2j'+5 <= beta: %d cases, no violation"
          % (k_lo, k_hi, n))
    # inequality (4) directly, all sigma, weakest Omega', r'
    cnt = 0
    for k in range(k_lo, k_hi + 1):
        for p in range(0, k + 1):
            G = k - 2 * p + 1
            if G < 6:
                break
            for jp in range(0, G):
                for B in range(max(6, 2 * jp + 5), G + jp + 1):
                    Om = (2 + jp) * k + 2 * p + B
                    r = k + p + B
                    for sig in range(4, k + 3):
                        if 9 * sig <= 2 * G:
                            continue
                        cnt += 1
                        check(B * (p + 2 * sig + jp - 1) * (k + 2 - sig) < Om * (sig - 2) * r,
                              "(4) at %s" % ((k, p, jp, B, sig),))
    print("   inequality (4), all integers p >= 0, j' >= 0, beta >= 6, 2j'+5 <= beta <= Gamma+j', "
          "4 <= sigma <= kappa+2, 9 sigma > 2 Gamma, kappa=%d..%d: %d cases, no violation" % (k_lo, k_hi, cnt))


# ---------------------------------------------------------------------------
# 4. The overlapping range 23 <= kappa <= 31 by the finite criteria
# ---------------------------------------------------------------------------
def section4():
    print("=" * 78)
    print("4. Independent check of 23 <= kappa <= 31 by (N1) and (N2) (for the remark)")
    allfail = []
    tot = 0
    for k in range(23, 32):
        TT = T(k)
        tot += len(TT)
        f1 = [t for t in TT if not N1(k, t)]
        f12 = [t for t in f1 if not N2(k, t)]
        f12p = [t for t in f1 if not N2plus(k, t)]
        allfail += [(k,) + t for t in f1]
        print("   kappa=%2d  |T|=%5d  fail (N1): %2d   fail (N1) and (N2): %d   fail (N1) and (N2+): %d"
              % (k, len(TT), len(f1), len(f12), len(f12p)))
        check(not f12, "survivor of (N1),(N2) at kappa=%d" % k)
        check(not f12p, "survivor of (N1),(N2+) at kappa=%d" % k)
    print("   total |T_kappa| for 23 <= kappa <= 31: %d; %d tuples fail (N1), all satisfy (N2)."
          % (tot, len(allfail)))
    jmax = max(r + q + p - 2 * k - 1 for (k, r, q, p, D) in allfail)
    qmax = max(q for (k, r, q, p, D) in allfail)
    dmax = max(D - p for (k, r, q, p, D) in allfail)
    print("   among them: max j' = %d, max q = %d, max Delta-p = %d" % (jmax, qmax, dmax))
    check(jmax == 0 and qmax <= 2 and dmax <= 3, "shape of the (N1)-failures")
    return allfail


# ---------------------------------------------------------------------------
# 5. Comparison with nt_tuples.py (independently written)
# ---------------------------------------------------------------------------
REF_SIZES = {12: 192, 13: 286, 14: 410, 15: 570, 16: 772, 17: 1023, 18: 1330,
             19: 1701, 20: 2144, 21: 2668, 22: 3282, 23: 3996, 24: 4820, 25: 5765,
             26: 6842, 27: 8063, 28: 9440, 29: 10986, 30: 12714, 31: 14638}
REF_N1FAIL = {25: 1, 26: 1, 27: 1, 28: 3, 29: 7, 30: 12, 31: 8}


def section5(sizes, allfail, minQp, minQ):
    print("=" * 78)
    print("5. Comparison with nt_tuples_run.log (program nt_tuples.py)")
    ok = all(sizes[k] == REF_SIZES[k] for k in sizes)
    cnt = {}
    for t in allfail:
        cnt[t[0]] = cnt.get(t[0], 0) + 1
    ok = ok and all(cnt.get(k, 0) == REF_N1FAIL.get(k, 0) for k in range(23, 32))
    ok = ok and minQ[0] == 2324 and minQp[0] == 114
    print("   |T_kappa| (12..22), (N1)-failures (23..31), min Q(23) = 2324, min Q'(23) = 114: %s"
          % ("AGREE" if ok else "DISAGREE"))
    check(ok, "comparison with nt_tuples_run.log")


if __name__ == "__main__":
    print("nt_uniform23.py  (python %s)" % sys.version.split()[0])
    sizes = section1()
    c2, Qp, Q = section2(23)
    section3()
    allfail = section4()
    section5(sizes, allfail, Qp, Q)
    print("=" * 78)
    if FAIL:
        print("FAILURES: %d" % len(FAIL))
        for m in FAIL[:20]:
            print("  " + m)
        sys.exit(1)
    print("ALL CHECKS PASSED.")
