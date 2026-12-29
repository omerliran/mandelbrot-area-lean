"""Exact finite checks for Displacement.md. Run with python3 and sympy."""

from fractions import Fraction
from math import gcd

import sympy as sp

w, z = sp.symbols("w z")


def check_crossing(period, order, repetitions):
    """A computation over each cyclotomic factor, on either of two charts."""
    modulus = sp.Poly(sp.cyclotomic_poly(order, w), w, domain=sp.QQ)

    def reduce_w(a):
        return sp.Poly(a, w, domain=sp.QQ).rem(modulus).as_expr()

    def reduced(a):
        if period == 1:
            return reduce_w(a)
        poly = sp.Poly(a, z, domain="QQ[w]")
        poly = poly.rem(sp.Poly(z**2 + z + w / 4, z, domain="QQ[w]"))
        return reduce_w(poly.nth(0)) + z * reduce_w(poly.nth(1))

    parameter = w / 2 - w**2 / 4 if period == 1 else w / 4 - 1
    start = w / 2 if period == 1 else z
    gprime = sp.diff(parameter, w)
    # (point, spatial derivative, parameter derivative, mixed, spatial second)
    y, a, b, d, e = start, 1, 0, 0, 0
    for j in range(1, period * repetitions + 1):
        step = y**2 + parameter, 2*y*a, 2*y*b + 1, 2*a*b + 2*y*d, 2*a**2 + 2*y*e
        y, a, b, d, e = map(reduced, step)
        if j == period:
            assert reduced(a - w) == reduced(y - start) == 0
    assert reduced(y - start) == reduced(a - 1) == b == e == 0
    assert reduced(d * w * gprime - repetitions) == 0


def trace_at_roots(expr, q):
    """Sum a rational Laurent polynomial over qth roots of unity."""
    total = 0
    for term in sp.expand(expr).as_ordered_terms():
        coeff, power = term.as_coeff_exponent(w)
        assert coeff.is_Rational and power.is_Integer
        if power % q == 0:
            total += q * coeff
    return total


def small_coefficients(n, shorter=None):
    # For n <= 4 no other parent periods can occur at a crossing.
    assert 2 <= n <= 4
    length, signed = 0, 0
    for p, g in [(1, w / 2 - w**2 / 4), (2, w / 4 - 1)]:
        if n % p or (shorter and shorter % p):
            continue
        q = n // p
        r = shorter // p if shorter else 1
        assert q % r == 0
        gp = sp.diff(g, w)
        norm = gp * gp.subs(w, 1 / w)
        mixed = w * gp * g.subs(w, 1 / w)
        length += p * (trace_at_roots(norm, q) - trace_at_roots(norm, r)) / q**2
        signed += p * (trace_at_roots(mixed, q) - trace_at_roots(mixed, r)) / q
    return length, signed


def check_orders():
    # Verify the divisor rearrangement using a formal Fourier mode m.
    for m in range(-2, 12):
        for q in range(2, 51):
            primitive = {}
            for d in sp.divisors(q):
                value = sum(v * sp.mobius(d // v) for v in sp.divisors(gcd(d, m)))
                primitive[d] = int(value)
                if m == 0:
                    assert value == sp.totient(d)
            assert sum(primitive.values()) == (q if m % q == 0 else 0)
            value = sum(Fraction(primitive[d], d**2 * (q // d)**2)
                        for d in primitive if d > 1)
            assert value == Fraction((q if m % q == 0 else 0) - 1, q**2)


if __name__ == "__main__":
    for p in (1, 2):
        for d in range(2, 9):
            check_crossing(p, d, d)
            check_crossing(p, d, 2*d)
    assert small_coefficients(2) == (Fraction(1, 4), Fraction(3, 8))
    assert small_coefficients(3) == (Fraction(1, 6), Fraction(3, 8))
    assert small_coefficients(4) == (Fraction(5, 32), Fraction(11, 16))
    assert small_coefficients(4, 2)[1] == Fraction(1, 2)
    check_orders()
    print("Crossings, low-period coefficients, annulus and order sums passed.")
