#!/usr/bin/env python3
"""
nt_tuples.py -- checks for Part B of the proof of Theorem `thm:nottough`
(paper/sec_nottough_b.tex).  Written from the definitions of that section,
independently of verify_note63.py.  Standard library only; exact integer /
rational arithmetic throughout.  Run:  python3 nt_tuples.py > nt_tuples_run.log

Sections
  A. (ON THE PROOF PATH) Tuple space T_kappa and criteria (N1), (N2) for
     12 <= kappa <= 31  [Proposition "finite exclusion"].
  B. (ON THE PROOF PATH) Subcase B of the uniform argument: the 442 triples
     (G, j, B) and the quadratic certificate.
  C. Exact verification of the polynomial identities used in the text.
  D. Arithmetic sweep of the counting step of Lemma L3 (with negative control).
  E. Sweep of inequality (4) and of the sufficient inequality of Subcase A.
  F. Set-level brute force of the "pinning" statements used in Lemma L3.
Sections C-F are confirmations only; nothing in the paper depends on them.
"""
import itertools
import sys
from fractions import Fraction as Fr

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("  **FAILED**: " + msg)


# ----------------------------------------------------------------------------
# A. Tuple space and the two criteria
# ----------------------------------------------------------------------------
def tuple_space(k):
    """All integer (r, q, p, D) with
       p >= 3, p <= D <= k-3, r >= k+D, q >= 0, r+q <= 2k-2, q+D <= k-2,
       r+q+p >= 2k+1."""
    for p in range(3, k - 2):                 # p <= D <= k-3
        for D in range(p, k - 2):
            for r in range(k + D, 2 * k - 1):  # r <= 2k-2
                for q in range(0, 2 * k - 2 - r + 1):
                    if q + D <= k - 2 and r + q + p >= 2 * k + 1:
                        yield (r, q, p, D)


def g_poly(k, r, q, p, D):
    w = r + q
    j = r + q + p - 2 * k - 1
    return (k * w * w - (2 * k * k - 3 * k - 2 * D) * w - 2 * r * k
            + 2 * (k - p + 3 + j) * (p * k - D))


def Omega(k, r, q, p, D):
    j = r + q + p - 2 * k - 1
    return k * (2 + j) + D + p + q


def N1(k, t):
    return g_poly(k, *t) > 0


def N2_weight(k, t):
    """floor((D-p)/2) * (k-2) < Omega"""
    r, q, p, D = t
    return ((D - p) // 2) * (k - 2) < Omega(k, *t)


def N2(k, t):
    """criterion (N2) of the paper: the q-restricted form"""
    r, q, p, D = t
    return q <= D - p + 2 and N2_weight(k, t)


def section_A(k_lo=12, k_hi=31, extra_lo=5):
    print("=" * 78)
    print("A. Tuple space T_kappa; criteria (N1) [g > 0] and (N2) "
          "[q <= D-p+2 and floor((D-p)/2)(kappa-2) < Omega]")
    print("   columns: kappa, |T_kappa|, #not(N1), #not(N1 or N2), "
          "#not(N1 or N2 without the restriction on q)")
    total = 0
    n1_survivors = []
    for k in range(extra_lo, k_hi + 1):
        n = s1 = s2 = s2u = 0
        for t in tuple_space(k):
            n += 1
            if N1(k, t):
                continue
            s1 += 1
            if k >= k_lo:
                n1_survivors.append((k,) + t)
            if not N2(k, t):
                s2 += 1
                print("   SURVIVOR of (N1),(N2): kappa=%d (r,q,p,Delta)=%s" % (k, t))
            if not N2_weight(k, t):
                s2u += 1
        tag = "" if k >= k_lo else "   (informational: kappa < 12 is not used)"
        print("   kappa=%2d  tuples=%6d  not(N1)=%3d  not(N1|N2)=%d  "
              "not(N1|N2 unrestricted)=%d%s" % (k, n, s1, s2, s2u, tag))
        if k >= k_lo:
            total += n
            check(s2 == 0, "survivor at kappa=%d" % k)
            check(s2u == 0, "survivor (unrestricted) at kappa=%d" % k)
    print("   total number of tuples for %d <= kappa <= %d: %d" % (k_lo, k_hi, total))
    print("   tuples with 12 <= kappa <= 31 that fail (N1) [all satisfy (N2)]:")
    print("     (kappa, r, q, p, Delta)   j'   Delta-p   g   floor((Delta-p)/2)(kappa-2)   Omega")
    for (k, r, q, p, D) in n1_survivors:
        j = r + q + p - 2 * k - 1
        print("     %s  j'=%d  Delta-p=%d  g=%d  %d < %d" % (
            (k, r, q, p, D), j, D - p, g_poly(k, r, q, p, D),
            ((D - p) // 2) * (k - 2), Omega(k, r, q, p, D)))
        check(q <= D - p + 2, "N1-survivor with q > Delta-p+2: %s" % ((k, r, q, p, D),))
    print("   number of such tuples: %d; max q among them: %d" % (
        len(n1_survivors), max(t[2] for t in n1_survivors) if n1_survivors else -1))
    # comparison data: counts recorded by the earlier independent audit (audit_n63/h1h2.log)
    ref_counts = {12: 192, 13: 286, 14: 410, 15: 570, 16: 772, 17: 1023, 18: 1330,
                  19: 1701, 20: 2144, 21: 2668, 22: 3282, 23: 3996, 24: 4820, 25: 5765,
                  26: 6842, 27: 8063, 28: 9440, 29: 10986, 30: 12714, 31: 14638}
    ref_h1 = {25: 1, 26: 1, 27: 1, 28: 3, 29: 7, 30: 12, 31: 8}
    ok = True
    for k in range(12, 32):
        n = sum(1 for _ in tuple_space(k))
        s1 = sum(1 for t in tuple_space(k) if not N1(k, t))
        if n != ref_counts[k] or s1 != ref_h1.get(k, 0):
            ok = False
            print("   MISMATCH with audit_n63/h1h2.log at kappa=%d: %d/%d vs %d/%d" % (
                k, n, s1, ref_counts[k], ref_h1.get(k, 0)))
    check(ok, "comparison with h1h2.log")
    print("   comparison with archive_scratch_2026-11-30/audit_n63/h1h2.log "
          "(tuple counts and (N1)-survivor counts, kappa=12..31): %s" % ("AGREE" if ok else "DISAGREE"))


# ----------------------------------------------------------------------------
# B. Subcase B: sigma = 4
# ----------------------------------------------------------------------------
def Q_direct(G, j, B, k):
    """Q(k) = ((3+j)k + 1 - G + B)(3k + 1 - G + 2B) - (B/2)(k + 15 - G + 2j)(k - 2)"""
    k = Fr(k)
    return ((3 + j) * k + 1 - G + B) * (3 * k + 1 - G + 2 * B) - Fr(B, 2) * (k + 15 - G + 2 * j) * (k - 2)


def Q_coeffs(G, j, B):
    c2 = Fr(3 * (3 + j)) - Fr(B, 2)
    c1 = Fr((3 + j) * (1 - G + 2 * B) + 3 * (1 - G + B)) - Fr(B, 2) * (13 - G + 2 * j)
    c0 = Fr((1 - G + B) * (1 - G + 2 * B) + B * (15 - G + 2 * j))
    return c2, c1, c0


def triples_B():
    for G in range(6, 18):
        for j in range(0, G - 5 + 1):
            for B in range(max(6, 2 * j + 5), G + j + 1):
                yield (G, j, B)


def section_B():
    print("=" * 78)
    print("B. Subcase B (sigma = 4): triples (G, j', B) with 6 <= G <= 17, 0 <= j' <= G-5, "
          "max(6, 2j'+5) <= B <= G+j'")
    T = list(triples_B())
    print("   number of triples: %d" % len(T))
    check(len(T) == 442, "number of triples is not 442")
    # G = 5 contributes nothing:
    check(not [B for B in range(max(6, 5), 5 + 0 + 1)], "G=5 would contribute")
    for (G, j, B) in T:
        c2, c1, c0 = Q_coeffs(G, j, B)
        for k in (0, 1, 2, 32, Fr(77, 3)):
            check(c2 * k * k + c1 * k + c0 == Q_direct(G, j, B, k), "coefficients of Q at %s" % ((G, j, B),))
    for k0 in (32, 23):
        mins = [None, None, None]
        arg = [None, None, None]
        for t in T:
            c2, c1, c0 = Q_coeffs(*t)
            vals = (c2, 2 * c2 * k0 + c1, c2 * k0 * k0 + c1 * k0 + c0)
            for i in range(3):
                if mins[i] is None or vals[i] < mins[i]:
                    mins[i], arg[i] = vals[i], t
        print("   kappa0=%d: min c2 = %s at %s; min Q'(kappa0) = %s at %s; min Q(kappa0) = %s at %s" % (
            k0, mins[0], arg[0], mins[1], arg[1], mins[2], arg[2]))
        check(mins[0] > 0 and mins[1] > 0 and mins[2] > 0, "certificate at kappa0=%d" % k0)
    print("   => for every triple, c2 > 0, Q'(32) > 0, Q(32) > 0; hence Q > 0 on [32, oo).")
    # comparison with the durable log of verify_note63.py (verify_note63_run_2026-11-30.log):
    # "442 triples", "min 2*(RHS-LHS) at kap=32 is 6816"
    m32 = min(Q_direct(G, j, B, 32) for (G, j, B) in T)
    check(len(T) == 442 and 2 * m32 == 6816, "comparison with verify_note63 log")
    print("   comparison with verify_note63_run_2026-11-30.log (442 triples; min 2Q(32) = 6816): %s"
          % ("AGREE" if (len(T) == 442 and 2 * m32 == 6816) else "DISAGREE"))
    print("      (The same holds with 23 in place of 32.)")
    # direct integer instances of (4) at sigma = 4 with the weakest Omega and r
    cnt = 0
    for k in range(23, 301):
        for (G, j, B) in T:
            if (k + 1 - G) % 2:
                continue
            p = (k + 1 - G) // 2
            if p < 3:
                continue
            Om = (2 + j) * k + 2 * p + B
            r = k + p + B
            cnt += 1
            check(B * (p + 7 + j) * (k - 2) < 2 * Om * r, "(4) at sigma=4, %s" % ((k, G, j, B),))
            check(2 * Om * r - B * (p + 7 + j) * (k - 2) == Q_direct(G, j, B, k), "Q is 2*Omega*r - ... %s" % ((k, G, j, B),))
    print("   direct integer instances of (4) with sigma=4, 23 <= kappa <= 300: %d checked" % cnt)


# ----------------------------------------------------------------------------
# C. Polynomial identities (exact evaluation on product grids)
# ----------------------------------------------------------------------------
def grid_identity(name, f, nvars, pts=(0, 1, 2, 3, Fr(5, 2))):
    """f(*args) must return 0 at every point of pts^nvars.  Every identity below
    has degree <= 4 in each variable separately, so vanishing on a product grid
    with 5 points per variable proves that it is a polynomial identity."""
    n = 0
    for args in itertools.product(pts, repeat=nvars):
        n += 1
        if f(*args) != 0:
            check(False, "identity %s at %s" % (name, args))
            return
    print("   identity %-34s verified on %d grid points" % (name, n))


def section_C():
    print("=" * 78)
    print("C. Polynomial identities (exact rational evaluation on product grids)")
    # (W2): 2[(w k + r)(w - k) - w E + X] - k w (w - 1), E = r - k - D
    grid_identity("(W2)", lambda k, w, r, D, X:
                  2 * ((w * k + r) * (w - k) - w * (r - k - D) + X) - k * w * (w - 1)
                  - (k * w * w - (2 * k * k - 3 * k - 2 * D) * w - 2 * r * k + 2 * X), 5)
    # (star)
    grid_identity("(star)", lambda k, r, q, D, T:
                  2 * ((k + 1) + (r - 1) * (k + 2) / Fr(2) + q * (k + 1) / Fr(2))
                  - 2 * (k * (k + 1) + r - k - D - T)
                  - (k * r + (k + 1) * q + 2 * D + 2 * T - (2 * k * k - k)), 5)
    # Delta <= kappa - 3: kr + 2D - (2k^2 - k) with r = k + E + D
    grid_identity("kE+(k+2)Delta", lambda k, E, D:
                  k * (k + E + D) + 2 * D - (2 * k * k - k) - (k * E + (k + 2) * D - k * (k - 1)), 3)
    # L1: with r = 2k+1+j-q-p
    grid_identity("L1 (Omega)", lambda k, q, p, D, j, Wt:
                  (k * (2 * k + 1 + j - q - p) + (k + 1) * q + 2 * D + (p * k - D + p - Wt) - (2 * k * k - k))
                  - ((k * (2 + j) + D + p + q) - Wt), 6)
    # non-toucher (b): expansion of sum (x - mu)(1 - y/v)
    # L3, slack(B) := kB + E - vB - n(h+1) - q(B-h), n = r - v, E = r - k - D
    def slack(k, h, r, q, D, v, B):
        return k * B + (r - k - D) - v * B - (r - v) * (h + 1) - q * (B - h)
    grid_identity("L3 slack at B=k+1", lambda k, h, r, q, D, v:
                  slack(k, h, r, q, D, v, k + 1) - (k * k - D - r * h - v * (k - h) - q * (k + 1 - h)), 6)
    grid_identity("L3 slack at B=k+1, v=2k-r-q", lambda k, h, r, q, D:
                  slack(k, h, r, q, D, 2 * k - r - q, k + 1) + ((k - 2 * h) * (k - r) + q + D), 5)
    grid_identity("L3 slack at B=h+1", lambda k, h, r, q, D, v:
                  slack(k, h, r, q, D, v, h + 1) + ((r - k) * h + q + D), 6)
    # saturated-rows count: kB + E - vB - n*iota at B = k+1, iota = k+1-D1/2
    grid_identity("L3 sat-rows at B=k+1", lambda k, D1, r, D, v:
                  (k * (k + 1) + (r - k - D) - v * (k + 1) - (r - v) * (k + 1 - D1 / Fr(2)))
                  - ((r - v) * D1 / Fr(2) - k * (r - k) - D), 5)
    # Cauchy--Schwarz step
    grid_identity("(L-ybar)(v-ybar)", lambda k, L, v, Y:
                  ((k + 1) * L * v - (L + v) * Y + Y * Y / Fr(k + 1))
                  - (k + 1) * (L - Y / Fr(k + 1)) * (v - Y / Fr(k + 1)), 4)
    # Step 3(a), 3(b), n_W = 2k+1+j-p-vW
    grid_identity("Step 3(a)", lambda k, j, p, vW, E:
                  2 * k * (k + 1) + 2 * E - (2 * k + 1 + j - p - vW) * (k + 1)
                  - ((p + vW - 1 - j) * (k + 1) + 2 * E), 5)
    grid_identity("Step 3(b)", lambda k, j, p, vW, E, D, Wt:
                  2 * k * (k + 1) + 2 * E - (p * k - D + p) + Wt - (2 * k + 1 + j - p - vW) * (k + 1)
                  - ((vW - 1 - j) * (k + 1) + 2 * E + D + Wt), 7, pts=(0, 1, 2))
    # Step 1: (2k+1+j-p) - 2(k+1-sig-p) = p + 2 sig + j - 1
    grid_identity("Step 1", lambda k, j, p, sig:
                  (2 * k + 1 + j - p) - 2 * (k + 1 - sig - p) - (p + 2 * sig + j - 1), 4)
    # Subcase A, j' = 0
    grid_identity("Subcase A, j'=0 (135/2)", lambda k, p, B:
                  (2 * k + 2 * p + B) * (k + p + B) - 2 * B * (k - 3) - Fr(15, 2) * (p + 3) * (k - 3)
                  - (2 * k * k - Fr(7, 2) * k * p + 2 * p * p + k * B + (3 * p + 6) * B + B * B
                     - Fr(45, 2) * k + Fr(45, 2) * p + Fr(135, 2)), 3)
    # Subcase A increments
    grid_identity("Subcase A, increment RHS", lambda k, p, B, j:
                  ((2 + j) * k + 2 * p + B) * (k + p + B) - (2 * k + 2 * p + B) * (k + p + B)
                  - j * k * (k + p + B), 4)
    grid_identity("Subcase A, increment LHS", lambda k, p, j:
                  (Fr(15, 2) + j / Fr(3)) * (p + 3 + j) * (k - 3) - Fr(15, 2) * (p + 3) * (k - 3)
                  - j * (k - 3) * (Fr(17, 2) + (p + j) / Fr(3)), 3)
    # f(p) = 2k^2 - (7/2)kp + 2p^2 at p = k/2
    grid_identity("f(k/2) = 3k^2/4", lambda k:
                  2 * k * k - Fr(7, 2) * k * (k / Fr(2)) + 2 * (k / Fr(2)) ** 2 - Fr(3, 4) * k * k, 1)
    # Subcase B: 2*Omega*r - B(p+7+j)(k-2) with 2p = k+1-G, Omega = (2+j)k+2p+B, r = k+p+B
    def subB(k, G, j, B):
        p = (k + 1 - G) / Fr(2)
        return 2 * ((2 + j) * k + 2 * p + B) * (k + p + B) - B * (p + 7 + j) * (k - 2) - Q_direct(G, j, B, k)
    grid_identity("Subcase B, Q", subB, 4)
    def subBc(k, G, j, B):
        c2, c1, c0 = Q_coeffs(G, j, B)
        return c2 * k * k + c1 * k + c0 - Q_direct(G, j, B, k)
    grid_identity("Subcase B, coefficients", subBc, 4)


# ----------------------------------------------------------------------------
# D. Lemma L3: arithmetic sweep of the counting step
# ----------------------------------------------------------------------------
def section_D(k_hi_all=20, k_hi_ends=34):
    print("=" * 78)
    print("D. Lemma L3, counting step.  For every tuple of T_kappa, every v with "
          "max(1, kappa+2-p-q) <= v <= r-1")
    print("   and every |B| in [h+1, kappa+1] (h = ceil(kappa/2)); for kappa > %d only |B| in {h+1, kappa+1}" % k_hi_all)
    print("   (each count is affine in |B|):")
    print("   (U)  v|B| + n(h+1) + q(|B|-h) <= kappa|B| + E          must be FALSE always")
    print("   (S)  v|B| + n(h+1)            <= kappa|B| + E          must be FALSE whenever q <= Delta-p+2")
    print("   (notes) the three per-case counts of MSTAR_PROOF.md, every q_t in [0,q]: must be FALSE always")
    tot = 0
    holesU = holesN = 0
    holesS_ok = holesS_bad = 0
    tuplesS_hole = set()
    for k in range(5, k_hi_ends + 1):
        h = (k + 1) // 2
        iota = h + 1
        Bs_all = range(h + 1, k + 2) if k <= k_hi_all else (h + 1, k + 1)
        for (r, q, p, D) in tuple_space(k):
            E = r - k - D
            for v in range(max(1, k + 2 - p - q), r):
                n = r - v
                for B in Bs_all:
                    tot += 1
                    if v * B + n * (h + 1) + q * (B - h) <= k * B + E:
                        holesU += 1
                    if v * B + n * (h + 1) <= k * B + E:
                        if q <= D - p + 2:
                            holesS_bad += 1
                        else:
                            holesS_ok += 1
                            tuplesS_hole.add((k, r, q, p, D))
                    # the notes' sharper counts
                    if k % 2 == 0:
                        # sigma = 2: all q degree-kappa vertices contain B_z
                        if (v + q) * B + n * iota <= k * B + E:
                            holesN += 1
                        # sigma = 3
                        for qt in range(q + 1):
                            if 2 * ((v + q - qt) * B + n * iota) + qt * (2 * B - k) <= 2 * (k * B + E):
                                holesN += 1
                    else:
                        for qt in range(q + 1):
                            if 2 * (v * B + n * iota + (q - qt) * (iota - 1)) + qt * (2 * B - (k + 1)) <= 2 * (k * B + E):
                                holesN += 1
    print("   kappa = 5..%d: %d (tuple, v, |B|) combinations" % (k_hi_ends, tot))
    print("   (U) satisfiable cases: %d" % holesU)
    print("   (notes) satisfiable cases: %d" % holesN)
    print("   (S) satisfiable cases with q <= Delta-p+2: %d" % holesS_bad)
    print("   (S) satisfiable cases with q >= Delta-p+3 (negative control; must be > 0): %d, on %d tuples, e.g. %s" % (
        holesS_ok, len(tuplesS_hole), sorted(tuplesS_hole)[:3]))
    check(holesU == 0, "L3 count (U) satisfiable")
    check(holesN == 0, "L3 notes' counts satisfiable")
    check(holesS_bad == 0, "L3 count (S) satisfiable with q <= Delta-p+2")
    check(holesS_ok > 0, "negative control for (S) did not fire")
    # The algebraic core, outside the tuple space: for all integers in a box,
    # count (U) with h+1 <= |B| <= kappa+1 implies v <= 2kappa - r - q - 1.
    bad = 0
    cnt = 0
    for k in range(2, 13):
        h = (k + 1) // 2
        for D in range(1, k + 1):
            for r in range(k + D, 3 * k + 1):
                E = r - k - D
                for q in range(0, k + 1):
                    for v in range(1, r):
                        n = r - v
                        for B in (h + 1, k + 1):
                            cnt += 1
                            if v * B + n * (h + 1) + q * (B - h) <= k * B + E and not (v <= 2 * k - r - q - 1):
                                bad += 1
    print("   algebraic core on a box (2 <= kappa <= 12, 1 <= Delta <= kappa, kappa+Delta <= r <= 3kappa, "
          "0 <= q <= kappa, 1 <= v < r): %d cases, violations of '(U) => v <= 2kappa-r-q-1': %d" % (cnt, bad))
    check(bad == 0, "algebraic core of L3")


# ----------------------------------------------------------------------------
# E. Inequality (4) and the sufficient inequality of Subcase A
# ----------------------------------------------------------------------------
def section_E(k_lo=23, k_hi=40):
    print("=" * 78)
    print("E. Inequality (4):  B(p+2sig+j-1)(kappa+2-sig) < Omega (sig-2) r  with the weakest admissible")
    print("   Omega = (2+j)kappa+2p+B, r = kappa+p+B, over all integers p >= 3, G = kappa-2p+1 >= 6, j >= 0,")
    print("   B >= max(6, 2j+5), B <= G+j, 4 <= sig <= kappa-2 with 9 sig > 2G;  kappa = %d..%d" % (k_lo, k_hi))
    cnt = cntA = 0
    minmargin = None
    for k in range(k_lo, k_hi + 1):
        for p in range(3, k):
            G = k - 2 * p + 1
            if G < 6:
                break
            for j in range(0, G - 5 + 1):
                for B in range(max(6, 2 * j + 5), G + j + 1):
                    Om = (2 + j) * k + 2 * p + B
                    r = k + p + B
                    # sufficient inequality of Subcase A (times 6 to clear denominators)
                    lhsA = 12 * B * (k - 3) + (45 + 2 * j) * (p + 3 + j) * (k - 3)
                    rhsA = 6 * Om * r
                    cntA += 1
                    check(lhsA < rhsA, "Subcase A inequality at %s" % ((k, p, j, B),))
                    for sig in range(4, k - 1):
                        if 9 * sig <= 2 * G:
                            continue
                        cnt += 1
                        lhs = B * (p + 2 * sig + j - 1) * (k + 2 - sig)
                        rhs = Om * (sig - 2) * r
                        if not lhs < rhs:
                            check(False, "(4) at %s" % ((k, p, j, B, sig),))
                        m = Fr(rhs - lhs, rhs)
                        if minmargin is None or m < minmargin[0]:
                            minmargin = (m, k, p, j, B, sig)
    print("   (4): %d cases, no violation; smallest relative margin %.4f at (kappa,p,j,B,sig)=%s" % (
        cnt, float(minmargin[0]), minmargin[1:]))
    print("   sufficient inequality of Subcase A: %d cases (kappa,p,j,B), no violation" % cntA)
    # negative control: without the restriction 9 sig > 2G the inequality (4) fails somewhere
    viol = 0
    for k in range(60, 71):
        for p in range(3, k):
            G = k - 2 * p + 1
            if G < 6:
                break
            for j in range(0, G - 5 + 1):
                for B in range(max(6, 2 * j + 5), G + j + 1):
                    Om = (2 + j) * k + 2 * p + B
                    r = k + p + B
                    for sig in range(4, k - 1):
                        if B * (p + 2 * sig + j - 1) * (k + 2 - sig) >= Om * (sig - 2) * r:
                            viol += 1
    print("   negative control (all sig >= 4, no restriction 9 sig > 2G, kappa = 60..70): %d violations of (4)" % viol)
    check(viol > 0, "negative control for (4) did not fire")


# ----------------------------------------------------------------------------
# F. Set-level brute force of the pinning statements
# ----------------------------------------------------------------------------
def popcount(x):
    return bin(x).count("1")


def section_F():
    print("=" * 78)
    print("F. Set-level brute force.  Universe = M (d sets) + C(v0) (kappa+1 sets) + 2 further components.")
    print("   U ranges over all (kappa+1)-sets with U&M != 0, |U^M| <= kappa, |U^C(v0)| <= kappa;")
    print("   X over all kappa-sets with |X^C(v0)| <= kappa (and |X^M| <= kappa if X&M != 0).")
    for k in (4, 5, 6, 7):
        h = (k + 1) // 2
        D1 = k if k % 2 == 0 else k - 1
        iota = k + 1 - D1 // 2
        check(iota == h + 1, "iota = h+1")
        for sig in (2, 3):
            d = k + 1 - sig
            N = d + (k + 1) + 2
            M = (1 << d) - 1
            V0 = ((1 << (k + 1)) - 1) << d
            Us = []
            for c in itertools.combinations(range(N), k + 1):
                U = sum(1 << i for i in c)
                if U & M and popcount(U ^ M) <= k and popcount(U ^ V0) <= k:
                    Us.append(U)
            if k % 2 == 1 and sig == 2:
                print("   kappa=%d sigma=%d: admissible touchers U: %d (must be 0)" % (k, sig, len(Us)))
                check(len(Us) == 0, "odd kappa, sigma=2: a toucher exists")
                continue
            for U in Us:
                check(popcount(U & M) == D1 // 2, "pinning size")
                check((U & ~M) & ~V0 == 0, "outside part not in C(v0)")
                check(popcount(U & ~M) == iota, "outside part size")
            nX = 0
            npairs = 0
            for c in itertools.combinations(range(N), k):
                X = sum(1 << i for i in c)
                if popcount(X ^ V0) > k:
                    continue
                touch = bool(X & M)
                if touch and popcount(X ^ M) > k:
                    continue
                nX += 1
                check(popcount(V0 & ~X) <= h, "X misses more than h components of C(v0)")
                # statements of the notes (not used in the paper's proof)
                if k % 2 == 0 and sig == 2:
                    check(not touch, "even kappa, sigma=2: degree-kappa toucher exists")
                if touch and not (k % 2 == 0 and sig == 2):
                    check(popcount(X & M) == (k // 2 - 1 if k % 2 == 0 else (k - 1) // 2), "deg-kappa toucher pinning")
                    check((X & ~M) & ~V0 == 0, "deg-kappa toucher outside part")
                if not touch:
                    for U in Us:
                        if popcount(X ^ U) > k:
                            continue
                        npairs += 1
                        out = U & ~M
                        if k % 2 == 0:
                            check(out & ~X == 0, "even: deg-kappa non-toucher contains outside part")
                        else:
                            check(popcount(out & X) >= iota - 1, "odd: deg-kappa non-toucher")
            print("   kappa=%d sigma=%d (d=%d, %d components): %d touchers U, all with |U&M| = D1/2 = %d and "
                  "U-M inside C(v0); %d sets X, each missing <= h = %d components of C(v0); "
                  "%d pairs (X non-toucher, U) checked against the notes' statements" % (
                      k, sig, d, N, len(Us), D1 // 2, nX, h, npairs))


if __name__ == "__main__":
    print("nt_tuples.py  (python %s)" % sys.version.split()[0])
    section_A()
    section_B()
    section_C()
    section_D()
    section_E()
    section_F()
    print("=" * 78)
    if FAIL:
        print("FAILURES: %d" % len(FAIL))
        for m in FAIL[:20]:
            print("  " + m)
        sys.exit(1)
    print("ALL CHECKS PASSED.")
