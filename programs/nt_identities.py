#!/usr/bin/env python3
"""
nt_identities.py -- exact verification of the polynomial identities (E1)-(E22)
listed in Appendix "The finite checks in the proof of Theorem thm:nottough",
subsection "Polynomial identities" (paper/app_nottough.tex).  The numbering is
that of the appendix.

Method: each identity is written as  lhs - rhs  (a polynomial, or a rational
function whose only denominator is a fixed nonzero factor such as kappa+1) and
evaluated in exact rational arithmetic on a product grid with 5 points per
variable.  Every identity below has degree at most 4 in each variable
separately (after clearing the fixed denominators), so vanishing on such a grid
proves that it holds identically.  Variables h and l (= ceil/floor of kappa/2)
are treated as free indeterminates subject only to the substitution stated
with the identity.  Standard library only.

Run:  python3 nt_identities.py > nt_identities_run.log
"""
import itertools
import sys
from fractions import Fraction as Fr

PTS = (Fr(0), Fr(1), Fr(2), Fr(3), Fr(-5, 2))
FAIL = []


def verify(num, name, nvars, fn, pts=PTS):
    n = 0
    for args in itertools.product(pts, repeat=nvars):
        n += 1
        try:
            v = fn(*args)
        except ZeroDivisionError:
            continue
        if v != 0:
            FAIL.append(num)
            print("  (E%d) %-40s FAILED at %s" % (num, name, args))
            return
    print("  (E%d) %-40s holds on %d grid points" % (num, name, n))


def f(k, x, p, D):
    return k * x * x - (2 * k * k - k - 2 * D) * x + 2 * (k - p) * (p * k - D)


def g(k, y):
    return -k ** 3 + k * k + 2 * k * k * y + k * y - (k - 4) * y * y


def F(k, p, B, j):
    return (((2 + j) * k + 2 * p + B) * (k + p + B) - 2 * B * (k - 3)
            - (Fr(15, 2) + j / Fr(3)) * (p + 3 + j) * (k - 3))


def main():
    print("nt_identities.py  (python %s)" % sys.version.split()[0])
    print("grid points per variable:", [str(x) for x in PTS])
    verify(1, "W2", 5, lambda k, w, r, D, X:
           2 * ((w - k) * (w * k + r) - w * (r - k - D) + X) - k * w * (w - 1)
           - (k * w * w - (2 * k * k - 3 * k - 2 * D) * w - 2 * k * r + 2 * X))
    verify(2, "UU step 2, termwise", 5, lambda k, r, a, qq, e:
           a * (r - a) - (a * (r - k + qq) - r * e) - (a * (k - qq - a) + r * e))
    verify(3, "UU step 2, sum", 4, lambda k, r, q, D:
           (k + 1) * (2 * r - 2 * k + q) - 2 * (r - k - D) - (k - 1) * (r - 1)
           - ((k + 1) * (r + q) + 2 * D - (2 * k * k - k + 1)))
    verify(4, "UU step 6, termwise", 4, lambda r, a, L, Lam:
           a * (r - a) - (r - L - Lam) * a - L * Lam - (a - L) * (Lam - a))
    verify(5, "UU step 6, sum", 4, lambda k, r, p, D:
           -(2 + p) * r * (k + 1) + k * (r + 1) * (r + 1 + p) - (r - 1) * (r - k - D)
           - (k - 1) * r * (r - 1) - ((k - 1) * (2 * r + p) + (r - 1) * (D - p)))
    verify(6, "k(k-1) = (k+2)(k-3)+6", 1, lambda k:
           k * (k - 1) - ((k + 2) * (k - 3) + 6))
    verify(7, "Claim X factorisation", 2, lambda k, i:
           i * (k - 1 - i) - (2 * k - 6) + (i - 2) * (i - k + 3))
    verify(8, "f(2k+1-p)", 3, lambda k, p, D:
           f(k, 2 * k + 1 - p, p, D)
           - (4 * k * k + 2 * k * D - 3 * k * p - k * p * p + 2 * k + 2 * D))
    verify(9, "f(k+p) = g(p) + 4p(D-p)", 3, lambda k, p, D:
           f(k, k + p, p, D) - (g(k, p) + 4 * p * (D - p)))
    verify(10, "4 g((k+1)/2)", 1, lambda k:
           4 * g(k, (k + 1) / Fr(2)) - (k * k * (12 - k) + 9 * k + 4))
    verify(11, "row inequality (star)", 5, lambda k, r, q, D, T:
           2 * ((k + 1) + (r - 1) * (k + 2) / Fr(2) + q * (k + 1) / Fr(2))
           - 2 * (k * (k + 1) + r - k - D - T)
           - (k * r + (k + 1) * q + 2 * D + 2 * T - (2 * k * k - k)))

    def e12(k, q, p, D, j, X):
        r = 2 * k + 1 + j - q - p
        Om = k * (2 + j) + D + p + q
        return (k * r + (k + 1) * q + 2 * D + (p * k - D + p - X) - (2 * k * k - k)) - (Om - X)
    verify(12, "L1 (Omega)", 6, e12)
    verify(13, "L3, |B| = h+1", 6, lambda k, h, r, q, D, v:
           (r - v) * (h + 1) - q * h - (k - v - q) * (h + 1) - (r - k - D)
           - ((r - k) * h + q + D))
    verify(14, "L3, |B| = k+1", 6, lambda k, h, r, q, D, v:
           (r - v) * (h + 1) - q * h - (k - v - q) * (k + 1) - (r - k - D)
           - (r * h + v * (k - h) + q * (k - h + 1) - k * k + D))
    verify(15, "L3, v = 2k-r-q", 5, lambda k, h, r, q, D:
           r * h + (2 * k - r - q) * (k - h) + q * (k - h + 1) - k * k + D
           - ((h - (k - h)) * (r - k) + q + D))
    verify(16, "Cauchy-Schwarz step", 4, lambda k, L, v, Y:
           (k + 1) * L * v - (L + v) * Y + Y * Y / (k + 1)
           - (k + 1) * (L - Y / (k + 1)) * (v - Y / (k + 1)))
    verify(17, "Step 3(a)", 5, lambda k, E, j, p, v:
           2 * k * (k + 1) + 2 * E - (2 * k + 1 + j - p - v) * (k + 1)
           - ((p + v - 1 - j) * (k + 1) + 2 * E))
    verify(18, "Step 3(b)", 7, lambda k, E, j, p, v, D, X:
           2 * k * (k + 1) + 2 * E - (p * k - D + p) + X - (2 * k + 1 + j - p - v) * (k + 1)
           - ((v - 1 - j) * (k + 1) + 2 * E + D + X))
    verify(19, "Step 1", 4, lambda k, j, p, s:
           (2 * k + 1 + j - p) - 2 * (k + 1 - s - p) - (p + 2 * s + j - 1))
    verify(20, "Case A, F(0)", 3, lambda k, p, B:
           F(k, p, B, 0)
           - (2 * k * k - Fr(7, 2) * k * p + 2 * p * p + k * B + (3 * p + 6) * B + B * B
              - Fr(45, 2) * k + Fr(45, 2) * p + Fr(135, 2)))
    verify(20, "Case A, value at p = k/2", 1, lambda k:
           2 * k * k - Fr(7, 2) * k * (k / 2) + 2 * (k / 2) ** 2 - Fr(3, 4) * k * k)
    verify(21, "Case A, F(j') - F(0)", 4, lambda k, p, B, j:
           F(k, p, B, j) - F(k, p, B, 0)
           - (j * k * (k + p + B) - j * (k - 3) * (Fr(17, 2) + (p + j) / 3)))

    def e22a(k, G, j, B):
        p = (k + 1 - G) / 2
        Om = (2 + j) * k + 2 * p + B
        r = k + p + B
        return (2 * Om * r - B * (p + 7 + j) * (k - 2)) - (
            ((3 + j) * k + 1 - G + B) * (3 * k + 1 - G + 2 * B)
            - B / Fr(2) * (k + 15 - G + 2 * j) * (k - 2))

    def e22b(k, G, j, B):
        c2 = 3 * (3 + j) - B / Fr(2)
        c1 = (3 + j) * (1 - G + 2 * B) + 3 * (1 - G + B) - B / Fr(2) * (13 - G + 2 * j)
        c0 = (1 - G + B) * (1 - G + 2 * B) + B * (15 - G + 2 * j)
        return (((3 + j) * k + 1 - G + B) * (3 * k + 1 - G + 2 * B)
                - B / Fr(2) * (k + 15 - G + 2 * j) * (k - 2)) - (c2 * k * k + c1 * k + c0)
    verify(22, "Case B, Q (first form)", 4, e22a)
    verify(22, "Case B, Q (coefficients)", 4, e22b)
    # negative control: a wrong constant must be detected
    bad = []
    for args in itertools.product(PTS, repeat=3):
        k, p, B = args
        if F(k, p, B, 0) - (2 * k * k - Fr(7, 2) * k * p + 2 * p * p + k * B + (3 * p + 6) * B
                            + B * B - Fr(45, 2) * k + Fr(45, 2) * p + Fr(45, 2)) != 0:
            bad.append(args)
    print("  negative control (E20 with constant 45/2 instead of 135/2): detected = %s" % bool(bad))
    if not bad:
        FAIL.append("control")
    if FAIL:
        print("FAILURES:", FAIL)
        sys.exit(1)
    print("ALL IDENTITIES (E1)-(E22) HOLD.")


if __name__ == "__main__":
    main()
