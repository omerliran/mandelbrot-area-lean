"""Exact checks of the moment recovery weights. Python 3.10+ and SymPy.

Test finite algebra, not the analytic convergence or any area approximation.
"""

from fractions import Fraction as F

import sympy as sp

x = sp.Symbol("x")


def poly(p):
    return sp.Poly(p, x, domain=sp.QQ)


def truncate(p, n):
    return p.rem(poly(x**n))


def coefficients(n):
    # t_j = d_j / lambda^(j+1), t_(j+1) = t_j + lambda^j t_j^2.
    t = poly(-sp.Rational(1, 2))
    for j in range(n):
        t = truncate(t + poly(x**j) * t * t, n)
    a = truncate(poly(x - 1) * t, n)
    b = poly(sp.invert(a, poly(x**n)).as_expr())
    assert truncate(a * b, n) == poly(1)
    return a, b


def power_sums(k):
    # S_j is a polynomial in y = 1/c. Keep y in the common variable x.
    s = [poly(2), poly(x / 2)]
    for _ in range(2, k + 1):
        s.append(poly(x / 2) * s[-1] - poly(x / 4) * s[-2])
    # Check the two reciprocal roots symbolically at generic lambda.
    inv_c = 4 / (x * (2 - x))
    for j, q in enumerate(s):
        result = q.as_expr().subs(x, inv_c)
        assert sp.cancel(result - x ** (-j) - (2 - x) ** (-j)) == 0
    return s


def order(p):
    assert not p.is_zero
    return min(exp for (exp,), _ in p.terms())


def test_small(m):
    # Work with the full, untruncated critical polynomial.
    p = poly(x)
    for _ in range(m):
        previous = p
        p = p * p + poly(x)
    delta = p - previous
    assert order(delta) == m + 1 and delta.degree() == 2**m
    c = poly(x * (2 - x) / 4)
    a, b = coefficients(m)
    check = delta.compose(c).exquo(poly(x ** (m + 1)))
    assert truncate(check, m) == a
    sums = power_sums(m + 1)
    for k in range(1, m + 1):
        # Arbitrary small parameters satisfying K<=m and 2 L h<K.
        sub = poly(0)
        for j in range(k):
            sub += sums[m + 1 - j].mul_ground(b.nth(j))
        numerator = poly(sum(t * x ** (m + 1 - i) for (i,), t in sub.terms()))
        r = poly(1) - delta.exquo(poly(x ** (m + 1))) * numerator
        assert order(r) >= k
        for length in range(2, k // 2 + 1, 2):
            s = poly(sum(t * x ** (length - i) for (i,), t in sums[length].terms()))
            q = poly(x**length)
            factor = (q - s) * (q - s.mul_ground(sp.Rational(1, 2)))
            for h in range(1, (k - 1) // (2 * length) + 1):
                full = r.exquo(poly(x ** (2 * length * h))) * factor**h
                assert order(full) >= k - 2 * length * h
                assert full.eval(sp.Rational(1, 4)) == 0
                assert (
                    full.eval(-sp.Rational(3, 4))
                    == r.eval(-sp.Rational(3, 4))
                    * (
                        (-(sp.Rational(1, 3) ** length))
                        * (1 - sp.Rational(1, 3) ** length)
                        / 2
                    )
                    ** h
                )


def test_constants():
    assert F(9, 64) * F(22, 7) ** 4 < 14
    assert F(3, 8) * F(31, 10) ** 2 * F(3, 4) ** 2 > 2
    upper = 14 * (F(1, 256) + F(1, 65536) + F(3, 4) ** 5 * F(1, 448))
    assert upper == F(1, 16) - F(3, 16384)
    assert F(7, 16) * (1 - upper) - F(3, 8) > F(9, 256)
    assert F(16 * 6) * F(64, 9) * F(15, 16) / 90 == F(64, 9)


if __name__ == "__main__":
    for m in range(1, 11):
        test_small(m)
    coefficients(48)
    test_constants()
    print(
        "Critical differences, reciprocal fixed-point sums, jet cancellation, cusp factors and rational constants passed."
    )
