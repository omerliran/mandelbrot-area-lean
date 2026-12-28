"""Check the five reciprocal powers in PeriodBands.md against the binary pencil.

The calculations with the first-return polynomials and truncated critical
orbits are integral. The pencil polynomials are recovered by exact finite
differences, using the bound 2^p in their argument. Requires python-flint
and check_pencil.py in the same directory.
"""
from math import factorial
from flint import fmpz_poly as Z
from check_pencil import pencil


C = Z([0, 1])
ONE = Z([1])


def quotient(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def pencil_terms(p, order):
    """Coefficients of t^j in det(c I - C_p(t)), j from 0 to order."""
    rows = [pencil(p, t).charpoly() for t in range(2**p + 1)]
    basis, out = ONE, [Z([]) for _ in range(order + 1)]
    for r in range(len(rows)):
        # The determinant has coefficients in Z[c], so the r-th
        # forward difference is divisible coefficientwise by r!.
        term = quotient(rows[0], Z([factorial(r)]))
        for j in range(order + 1):
            out[j] += basis[j] * term
        rows = [b - a for a, b in zip(rows, rows[1:])]
        basis = (basis * (C - r)).truncate(order + 1)
    return out


def remove_smaller_periods(p, factors):
    """Divide the pencil by all previous primitive factors, each at t^d."""
    out = pencil_terms(p, 2**p)
    for d, poly in factors.items():
        if p % d:
            continue
        for j in range(len(out)):
            for k in range(1, min(j // d, len(poly) - 1) + 1):
                out[j] -= poly[k] * out[j - k*d]
            out[j] = quotient(out[j], poly[0])
    assert all(v == 0 for j, v in enumerate(out) if j % p)
    return out[::p]


def orbit_unit(p, first, order):
    """Recover the cycle product divided by F_p modulo F_p^order."""
    mod = first ** (order + 1)
    z = Z([])
    for _ in range(order*p):
        z = (z*z + C) % mod
    product = ONE
    for _ in range(p):
        product = (product*z) % mod
        z = (z*z + C) % mod
    return quotient(product, first)


def check(max_period=7, order=5):
    x, factors = Z([]), {}
    for p in range(1, max_period + 1):
        x = x*x + C
        first = x
        for d, poly in factors.items():
            if p % d == 0:
                first = quotient(first, poly[0])
        for poly in factors.values():
            assert abs(first.resultant(poly[0])) == 1

        coeff = remove_smaller_periods(p, factors)
        assert coeff[0] == first
        factors[p] = coeff
        unit = orbit_unit(p, first, order)
        assert abs(unit.resultant(first)) == 1
        # Power sums scaled by F_p^k, from the logarithmic derivative.
        powers = [Z([])]
        for k in range(1, order + 1):
            value = -k * (coeff[k] if k < len(coeff) else 0) * first**(k-1)
            for j in range(1, min(k, len(coeff))):
                value -= coeff[j] * first**(j-1) * powers[k-j]
            assert value.degree() < k * first.degree()
            assert (unit**k * value) % (first**k) == ONE
            powers.append(value)
        print("Verified period", p, "through power", order)


if __name__ == "__main__":
    check()
