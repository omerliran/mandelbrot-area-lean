"""Rational checks for PoleSelector.md. Python 3.10+ and python-flint 0.9.0."""

from math import gcd

from flint import fmpq
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("Please enable assertions.")


def inverse(value, modulus):
    common, coefficient, _ = value.xgcd(modulus)
    assert common == 1
    return coefficient % modulus


def trace(value, modulus):
    """Sum of values at the roots of a monic squarefree polynomial."""
    assert modulus[modulus.degree()] == 1
    return ((value * modulus.derivative()) % modulus)[modulus.degree() - 1]


def selector(n):
    """Compute the proper fraction in (1) by arithmetic modulo x_n^n."""
    c = Poly([0, 1])
    x = [Poly([])]
    for _ in range(n):
        x.append(x[-1] ** 2 + c)
    modulus = x[n] ** n
    while len(x) <= 3 * n - 2:
        x.append((x[-1] ** 2 + c) % modulus)
    numerator = Poly([1])
    for j in range(n + 1, 2 * n):
        product = Poly([1])
        for i in range(n):
            product = (product * (x[j + i] + x[i])) % modulus
        numerator = (numerator * (1 - product)) % modulus
    denominator = (2**n) * modulus
    # Each exact-period factor of period d dividing n occurs n/d times.
    factors = {}
    reduced = Poly([1])
    for d in range(1, n + 1):
        if n % d:
            continue
        factor = x[d]
        for e, old in factors.items():
            if d % e == 0:
                factor, remainder = divmod(factor, old)
                assert not remainder
        factors[d] = factor
        reduced *= factor ** (n // d)
    assert modulus == numerator.gcd(modulus) * reduced
    return numerator, denominator


def periodic_trace(n, c):
    """Compute (3) in the dynamical variable at a fixed integer parameter."""
    z = Poly([0, 1])
    iterate = z
    total = fmpq(0)
    for d in range(1, n + 1):
        iterate = iterate**2 + c
        if n % d:
            continue
        modulus = iterate - z
        assert modulus.gcd(modulus.derivative()) == 1
        repeat = n // d
        multiplier = (iterate.derivative() ** repeat) % modulus
        # Each period-p orbit is counted p times for each d divisible by p.
        weight = sum(gcd(i, repeat) == 1 for i in range(1, repeat + 1))
        total += fmpq(weight, n) * trace(inverse(multiplier, modulus), modulus)
    return total


def sign_test():
    c = Poly([0, 1])
    x2 = c * c + c
    x3 = x2 * x2 + c
    exact = Poly([1, 1, 2, 1])
    assert c * exact == x3
    residue = inverse(8 * c * x2 * x3.derivative(), exact)
    assert residue == -fmpq(1, 184) * (11 * c * c + 26 * c + 10)
    assert trace(residue**2, exact) == fmpq(-13, 736)
    # Direct residue of (1) at every root of the exact-period polynomial.
    numerator, denominator = selector(3)
    common = numerator.gcd(denominator)
    num, den = numerator // common, denominator // common
    assert (num * inverse(den.derivative(), exact)) % exact == residue


def main():
    sign_test()
    for n in range(1, 7):
        num, den = selector(n)
        for c in (-3, 1, 2):
            assert num(c) / den(c) == periodic_trace(n, c)
    print(
        "Pole orders and rational cycle traces through n=6, and the period-three sign, passed."
    )


if __name__ == "__main__":
    main()
