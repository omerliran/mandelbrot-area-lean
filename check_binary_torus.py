"""Exact algebraic checks for BinaryTorus.md. Requires Python 3.10+ and SymPy."""

from itertools import pairwise
from math import comb

import sympy as sp

x, y = sp.symbols("x y")


def poly(f):
    return sp.Poly(f, x, domain=sp.QQ)


def powers(d, sign):
    # Power sums of the two roots of y^2-2xy+sign.
    out = [poly(2), poly(2 * x)]
    for _ in range(2, d + 1):
        out.append(out[1] * out[-1] - sign * out[-2])
    return out


def step(a, b, sign, d):
    assert a.degree() <= d and b.degree() <= d
    f = powers(d, sign)

    def pair(u, v):
        terms = [sp.S.Zero] * (d + 1)
        for (j,), c in u.terms():
            for (k,), e in v.terms():
                terms[abs(j - k)] += c * e * (sign ** min(j, k)) / 2
        return sum((p * t for p, t in zip(f, terms)), poly(0))

    return pair(a, b), pair(b, b)


def resultant_pair(a, b, sign):
    s = sp.Symbol("s")
    g = sp.resultant(
        y**2 - 2 * x * y + sign, (b.as_expr() + s * a.as_expr()).subs(x, y), y
    )
    return poly(g.diff(s).subs(s, 0) / 2), poly(g.subs(s, 0))


def inner(a, b, d):
    return sum(a.nth(j) * b.nth(j) / comb(d, j) for j in range(d + 1))


def paired_ratio(a, b, d):
    return inner(a, b, d) / inner(b, b, d)


def check_coordinate():
    # Multiplication by 1+i followed by 1-i is ordinary doubling.
    u = (x - 1 / x) / 2
    v = (u + 1 / u) / 2
    assert sp.cancel(v - (x * x + 1) ** 2 / (4 * (x**3 - x))) == 0
    f = 4 * (x**3 - x)
    assert (
        sp.cancel((-sp.I * u).diff(x) ** 2 * f - (1 + sp.I) ** 2 * f.subs(x, -sp.I * u))
        == 0
    )


def check_fiber(a, b, original_a, original_b, m):
    # A different calculation using the entire composed inverse fiber.
    d = 2**m
    n, s = poly(x), poly(1)
    for j in range(1, m + 1):
        n, s = n * n + (-1) ** j * s * s, 2 * n * s
    for v in (2, -3, sp.Rational(1, 3)):
        fiber = n - v * s
        assert fiber.degree() == d and fiber.is_monic
        assert b.eval(v) == fiber.resultant(original_b)
        if b.eval(v):
            ratio = (original_a * sp.invert(original_b, fiber)).rem(fiber)
            trace = (ratio * fiber.diff()).rem(fiber).nth(d - 1)
            assert d * a.eval(v) == trace * b.eval(v)


def repeated_norm(a, b, m, d):
    for j in range(1, m + 1):
        a, b = step(a, b, (-1) ** j, d)
    return a, b


def height_difference(n):
    """The integer J_n from (14), without logarithms."""
    m = 4 * n
    d = 16**n
    target = 2 ** (8**n)
    z = poly(2**n * (x + sp.Rational(1, 2)))
    p = z
    for _ in range(m):
        p = p * p + z

    def height(r):
        v = repeated_norm(poly(0), poly(target) - r, m, r.degree())[1]
        return coefficient_bits(v)

    assert d == p.degree()
    return 2 * height(p) - height(p * p + z)


def independent_polynomial(r, m):
    """Compose all forward maps, then reconstruct the resultant by Newton interpolation."""
    u, v = poly(x), poly(1)
    for j in range(1, m + 1):
        u, v = u * u + (-1) ** j * v * v, 2 * u * v
    values = [(u - k * v).resultant(r) for k in range(r.degree() + 1)]
    p, basis = poly(0), poly(1)
    for j in range(len(values)):
        p += values[0] * basis
        values = [b - a for a, b in pairwise(values)]
        basis = (basis * (poly(x) - j)).mul_ground(sp.Rational(1, j + 1))
    return p


def coefficient_bits(p):
    assert all(c.is_Integer for c in p.all_coeffs())
    return max(abs(int(c)).bit_length() for c in p.all_coeffs())


def adjacent_difference(n):
    """The integer I_n from (18)."""
    m = 3 * n
    target = 2 ** (7**n)
    z = poly(2**n * (x + sp.Rational(1, 2)))
    p = z
    for _ in range(m):
        p = p * p + z

    def bits(h):
        return coefficient_bits(repeated_norm(poly(0), poly(h) - p, m, p.degree())[1])

    return bits(2 * target) - bits(target)


def check_bits():
    z = poly(2 * x + 1)
    p = z
    for _ in range(3):
        p = p * p + z

    def bits(r, m):
        b = independent_polynomial(r, m)
        assert b == repeated_norm(poly(0), r, m, r.degree())[1]
        return coefficient_bits(b)

    assert adjacent_difference(1) == bits(poly(256) - p, 3) - bits(poly(128) - p, 3)
    p = p * p + z
    assert height_difference(1) == 2 * bits(poly(256) - p, 4) - bits(
        poly(256) - p * p - z, 4
    )


def check_derivative():
    m = 3
    d = 2**m
    z = poly(2 * x + 1)
    p = z
    for _ in range(m):
        p = p * p + z
    t = sp.Symbol("t")
    # Interpolate the exact squared norm, then differentiate as a polynomial in t.
    points = []
    for h in range(2 * d + 1):
        v = repeated_norm(poly(0), poly(h) - p, m, d)[1]
        points.append((h, inner(v, v, d)))
    norm = sp.interpolate(points, t)
    for h in (21, 33):
        a, b = repeated_norm(poly(6 * h), poly(h) - p, m, d)
        assert (
            sp.cancel(
                paired_ratio(a, b, d)
                - 3 * h * norm.diff(t).subs(t, h) / (d * norm.subs(t, h))
            )
            == 0
        )


def main():
    check_coordinate()
    check_derivative()
    check_bits()
    # Include repeated and missing roots, common factors and rank-one cases.
    for b in (poly(1), poly(x**3), poly(x**3 + 1), poly(x**2 - 2 * x + 1)):
        for sign in (1, -1):
            for a in (poly(x**4 + 3 * x**2), b):
                assert step(a, b, sign, 4) == resultant_pair(a, b, sign)
    for m in range(3, 6):
        d = 2**m
        target = 2 ** (d // m)
        scale = 2 ** (m // 4)
        z = poly(scale * (x + sp.Rational(1, 2)))
        p = z
        for _ in range(m):
            p = p * p + z
        a = a0 = poly(4 * target * scale**2 * (x**3 - x))
        b = b0 = poly(target) - p
        for j in range(1, m + 1):
            prev_a, prev_b = a, b
            a, b = step(a, b, (-1) ** j, d)
            if d <= 16:
                assert (a, b) == resultant_pair(prev_a, prev_b, (-1) ** j)
        check_fiber(a, b, a0, b0, m)
        assert b.degree() <= d and not b.is_zero
        assert paired_ratio(a, b, d).is_Rational
    print(
        "Binary maps, resultants and full composed fibers passed through degree 32. Both bit-length differences passed independent interpolation at n=1."
    )


if __name__ == "__main__":
    main()
