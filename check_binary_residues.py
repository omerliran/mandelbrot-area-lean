"""Exact checks for BinaryResidues, ThreeFactors and the repeated-level formula.

Run with Python 3, python-flint and sympy. No floating-point evaluations.
"""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb

import sympy as sp
from flint import fmpz_poly

c = fmpz_poly([0, 1])
one = fmpz_poly([1])


def iterates(count):
    orbit = [c]
    products = [one]
    for _ in range(count):
        products.append(products[-1] * orbit[-1])
        orbit.append(orbit[-1] ** 2 + c)
    return orbit, products


def residue(numerator, denominator):
    """Coefficient of c^-1 at infinity with monic denominator."""
    degree = denominator.degree()
    assert degree > 0 and denominator[degree] == 1
    return int((numerator % denominator)[degree - 1])


def direct_rows():
    # Evaluate C_h without reducing the denominator by periodicity.
    orbit, products = iterates(9)
    for h in range(3, 10):
        for m in [2, 3]:
            total = Fraction(0)
            predicted = Fraction(0)
            for selection in combinations_with_replacement(range(3, h + 1), m):
                denominator = one
                weight = Fraction(1, 2**h)
                for position, p in enumerate(selection):
                    denominator *= orbit[p - 1]
                    previous = selection[:position].count(p)
                    weight *= 1 - Fraction(4, (previous + 1) * 2**p)
                actual = residue(c ** (m - 1) * products[h], denominator)
                expected = pattern(h, selection)
                assert actual == expected, (h, selection, actual, expected)
                total += actual * weight
                predicted += expected * weight
            assert predicted == total
    return orbit, products


def pattern(h, selection):
    repeated = [p for p in set(selection) if selection.count(p) > 1]
    if not repeated:
        return 0
    p, = repeated
    block, s = divmod(h, p)
    if len(selection) == 2:
        return (-1 if s == 0 else min(2, s)) if block == 1 else 0
    q = next((a for a in selection if a != p), p)
    if block == 1:
        if q == p:
            return -2 * (s == p - 1)
        r = q % p
        if s == 0:
            return 0
        if s == 1:
            return int(r == 1)
        return (
            2 * (r == 1)
            - (r == 2)
            - (1 + 2 * (s >= 3)) * (r == s)
            - 2 * (r == s + 1)
        )
    if block == 2 and q in (p, 2 * p):
        return t_value(s) - 6 * (s == p - 1) - ((p, s) == (3, 1))
    return 0


def t_value(s):
    return (-3, 6)[s] if s < 2 else d_coefficients[s + 2] + 2


def test_large_blocks(orbit):
    # After removing the selected factors once, compute every remaining
    # product in the finite ring modulo G or G^2. This avoids large degrees.
    for p in range(3, 9):
        g = orbit[p - 1]
        for copies in [2, 3]:
            denominator = g ** (copies - 1)
            f = c ** (copies - 1)
            u = c
            for h in range(1, copies * p + 1):
                if h != p:
                    f = (f * u) % denominator
                u = (u * u + c) % denominator
                if h >= p:
                    assert residue(f, denominator) == pattern(h, (p,) * copies)


def make_coefficients(degree):
    # c = -1/z. Here q = -c/P_j, so q_next = z q^2/(1-z q^2).
    z = c
    modulus = z ** (degree + 1)
    q = -one
    f = one
    series = fmpz_poly([])
    for j in range(1, degree + 1):
        u = z * q**2 % modulus
        q = u
        term = u
        while not term.is_zero():
            term = term * u % modulus
            q += term
        prev = f
        f = f * (one + q) % modulus
        series += z**j * f * prev**2 % modulus
    return [int(series[j]) for j in range(degree + 1)]


def test_telescope(orbit, products):
    assert d_coefficients[:4] == [0, 1, 2, 5]
    for s in range(2, 10):
        assert t_value(s) == -residue(c**3 * products[s] ** 3, orbit[s] ** 2)


def test_sums():
    y = sp.Symbol("y")

    def discounted(poly):
        return sum(
            v / (4**j * (2**j - 1))
            for (j,), v in sp.Poly(poly, y).terms()
        )

    pair = (1 - 2 * y) * (1 - 4 * y)
    triple = pair * (1 - 4 * y / 3)
    both = triple + pair * (1 - 4 * y**2)
    assert discounted(y * pair * (sp.Rational(1, 2) - 4 * y)) == sp.Rational(1, 30)
    early = -sp.Rational(7, 6) + 16 * y - 94 * y**2 / 3 - 16 * y**3
    for p in range(3, 16):
        summed = sum(
            (1 - sp.Rational(4, 2**q)) * pattern(h, (p, p, q)) / 2 ** (h - p)
            for h in range(p, 2 * p)
            for q in range(3, h + 1)
            if q != p
        )
        assert early.subs(y, sp.Rational(1, 2**p)) == summed
    offset = discounted(y * pair * early - 4 * y**2 * triple - 12 * y**3 * both)
    assert offset - both.subs(y, sp.Rational(1, 8)) / 128 == sp.Rational(
        -99727387, 967557120
    )
    nodes = [(2, 3), (-40, 21), (4, 3), (40, 93), (-32, 63)]
    assert sp.Poly(both, y).degree() == len(nodes) - 1
    for i, (n, d) in enumerate(nodes):
        assert both.expand().coeff(y, i) / (2 ** (i + 2) - 1) == sp.Rational(n, d)


def test_period_three(orbit):
    cubic = c**3 + 2 * c**2 + c + one
    g = orbit[2]
    assert g == c * cubic
    rho8 = c**2 + one
    v4 = 3 * one + c - c**2
    inverse = -(c + one) ** 2
    assert (inverse * c) % cubic == one
    assert (c**2 * orbit[1]) % cubic == rho8
    assert (4 * one + 2 * c + c * orbit[1]) % cubic == v4
    x = sp.Symbol("x")
    poly = x**3 + 2 * x**2 + x + 1
    assert sp.discriminant(poly, x) == -23
    assert sp.resultant(poly, 7 - x**2, x) == 223
    assert (223 * pow(64 * 6, -1, 5)) % 5 == 2
    for k in range(1, 11):
        den = g ** (k + 1)
        product = c**k
        term = c
        total = 0
        for h in range(3 * k + 3):
            if h >= 3 * k:
                total += 2 ** (3 * k + 2 - h) * residue(product, den)
            product = product * term % den
            term = (term**2 + c) % den
        assert total == residue(v4 * rho8**k * inverse, cubic)
        weight = Fraction(1)
        for j in range(1, k + 2):
            weight *= 1 - Fraction(1, 2 * j)
        assert weight == Fraction(comb(2 * k + 2, k + 1), 4 ** (k + 1))


def test_binary(orbit, products):
    depth = 6
    basis = [one]
    for u in orbit[:depth]:
        basis += [v * u for v in basis]
    for m, divisor in enumerate(basis):
        for n, b in enumerate(basis):
            exception = any(
                m % 2**j == 0 and n == m + 2**j - 1 for j in range(1, depth + 1)
            )
            r = residue(b * products[depth], orbit[depth] * divisor)
            assert r == int(n == m) - int(exception)


def series_power(unit, exponent, size):
    # Differentiate Y = U^a and use U Y' = a U' Y.
    assert unit[0] == 1
    y = [Fraction(1)]
    for n in range(1, size):
        y.append(sum(
            (j * (exponent + 1) - n) * unit[j] * y[n - j]
            for j in range(1, n + 1)
        ) / n)
    return y


def test_groups(orbit):
    for h in range(2, 8):
        size = 2**h
        normed = [
            [int(p[2**i - j]) if j <= 2**i else 0 for j in range(size)]
            for i, p in enumerate(orbit[:h + 1])
        ]
        target = series_power(normed[h], 1 - Fraction(2, size), size)[-1]
        groups = [[
            sum((-1)**k * normed[h][j - k] for k in range(j + 1))
            for j in range(size)
        ]]
        assert groups[0][-1] == (h % 2 == 0)
        for i in range(2, h + 1):
            # Z_i = 1 - c/P_i.
            start = 2**i - 1
            inv = series_power(normed[i], Fraction(-1), size - start)
            unit = [1] + [0] * (start - 1) + [-v for v in inv]
            factor = series_power(unit, Fraction(2, 2**i), size)
            factor[0] = 0
            groups += [
                [sum(row[j - k] * factor[k] for k in range(start, j + 1))
                 for j in range(size)]
                for row in groups
            ]
        assert sum(row[-1] for row in groups) == target


if __name__ == "__main__":
    d_coefficients = make_coefficients(12)
    orbit, products = direct_rows()
    test_binary(orbit, products)
    test_groups(orbit)
    test_telescope(orbit, products)
    test_large_blocks(orbit)
    test_sums()
    test_period_three(orbit)
    print("Exact residue, geometric sum and repetition checks passed.")
