"""Finite algebra checks for FiveValues. Run with python3 and sympy.

These checks cover the transformations and coefficient identities. The proof
of algebraic independence in FiveValues.md uses infinite orbits.
"""

from fractions import Fraction
from math import comb, isqrt

import sympy as sp


def discriminants(nodes):
    """Check the fixed-point discriminants have independent square classes."""
    products = [1]
    for x in nodes:
        new = [t * (1 + 4 * x) for t in products]
        assert all(isqrt(t) ** 2 != t for t in new)
        products += new


def transformations():
    y, u, g, j, a, b, x, d = sp.symbols("y u g j a b x d")
    # Here d is q^p. The symbols a,b denote the two limiting constants.
    f = y**2 - x
    g_next = x / y**3 * (g + y / x)
    j_next = j * f / y**2
    h = g - 1 / y
    h_next = g_next - 1 / f
    assert sp.cancel(h - x / (y * f) - y**3 * h_next / x) == 0
    additive = u**3 * d * g - a
    new_additive = (u * y) ** 3 * d / x * g_next - a
    assert sp.cancel(new_additive - additive - u**3 * d * y / x) == 0
    assert sp.cancel(u * j / y - (u * y) * j_next / f) == 0
    z = 1 / y
    v = u / y
    t = additive - u**3 * d / y
    assert sp.cancel(t - (v**3 * d * h / z**3 - a)) == 0
    assert sp.cancel(t + v**3 * d / z**2 - additive) == 0
    assert sp.cancel((b / j).subs(b, u * j / y) - v) == 0


def orbit_checks(nodes):
    for p, x in enumerate(nodes, start=3):
        y, u, b = x, 1, 0
        for n in range(9):
            q = Fraction(1, 2**n)
            s = u**3 * q**p
            assert s.denominator == 1
            assert b.denominator == 1
            den = y * 2**n
            for v in [q, Fraction(1, y), Fraction(u, y), b - s / y]:
                assert den % v.denominator == 0
            assert y % x == 0
            assert 2 * (x // 2) ** (2**n) <= y <= x ** (2**n)
            b += s * y / x
            y, u = y**2 - x, u * y


def moment_check(nodes, order):
    z = sp.Symbol("z")
    v = [sp.Poly(0, z), sp.Poly(1, z)]
    for n in range(2, order + 1):
        w = sp.Poly(1 - z, z)
        for j in range(1, (n + 1) // 2 + 1):
            w += v[j] * sp.Poly(comb(n + 1, 2 * j) * z**j, z)
        assert min(w.all_coeffs()) >= 0
        v.append(w)

    # Compare the lower-moment recurrence with direct products for F_j.
    mod = sp.Poly(z ** (order + 1), z)
    one = sp.Poly(1, z)
    factor = sp.Poly(-1, z)
    f = one
    direct = sp.Poly(0, z)
    moments = sp.Poly(0, z)
    for n in range(1, order + 1):
        u = (sp.Poly(z, z) * factor**2) % mod
        factor = ((one - u).invert(mod) - one) % mod
        old = f
        f = f * (one + factor) % mod
        direct += sp.Poly(z**n, z) * f * old**2 % mod
        moments += sp.Poly(z**n, z) * v[n] % mod
    assert (direct * sp.Poly(1 - z, z) - moments) % mod == 0

    offset = sp.Rational(-99727387, 967557120)
    weights = [sp.Rational(n, k) for n, k in
               [(2, 3), (-40, 21), (4, 3), (40, 93), (-32, 63)]]
    for x, weight in zip(nodes, weights):
        first = sum(
            v[n].eval(sp.Rational(1, x)) / (x**n * (1 - sp.Rational(1, x)))
            for n in range(1, 4)
        )
        correction = -x - 2 - sp.Rational(5, x) + sp.Rational(2, x * (x - 1))
        offset += weight * (x**2 * first + correction)
    assert offset == sp.Rational(-1506425399, 40637399040)
    for s in range(2, order + 1):
        assert sum(w / x**s for w, x in zip(weights, nodes)) > 0


if __name__ == "__main__":
    nodes = [8, 16, 32, 64, 128]
    discriminants(nodes)
    transformations()
    orbit_checks(nodes)
    moment_check(nodes, 24)
    print("Discriminants, substitutions, orbit denominators and moments passed.")
