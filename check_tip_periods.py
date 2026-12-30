"""Exact checks of the signed traces in TipPeriods.md. Requires python-flint.

Compute all moving periodic points at the Chebyshev parameter in the
polynomial quotient ring. No cycle enumeration or floating point is used.
"""

from fractions import Fraction
from functools import cache

from flint import fmpz_poly as Poly

Z = Poly([0, 1])


def divisors(n):
    return (d for d in range(1, n + 1) if n % d == 0)


@cache
def mu(n):
    if n == 1:
        return 1
    return -sum(mu(d) for d in divisors(n) if d < n)


def trace(h, q):
    """Sum h over the roots of the monic squarefree polynomial q."""
    return (h * q.derivative() % q)[q.degree() - 1]


def predicted(n):
    a = Fraction(sum(mu(n // d) * 4 ** (d - 1) for d in divisors(n)), 3)
    s = Fraction(
        sum(mu(e) * 2 ** (n // e - 1) for e in divisors(n) if e % 2), 3 if n % 2 else 2
    )
    return a, s


def check(last):
    p = Z
    v = Poly([0])
    exact = {}
    for n in range(1, last + 1):
        v = 2 * p * v + 1
        p = p * p - 2
        q = p - Z
        for d in divisors(n):
            if d < n:
                q, rem = divmod(q, exact[d])
                assert not rem
        exact[n] = q
        if n == 1:
            continue
        u = 2**n
        lam = p.derivative() % q
        assert (lam * lam - u * u) % q == 0
        assert q.gcd(q.derivative()) == 1
        # H = (1-U^2) times the derivative of the multiplier on a moving point.
        h = (
            (1 - u * u) * v.derivative()
            + p.derivative().derivative() * (v % q) * (1 + lam)
        ) % q
        a, s = predicted(n)
        assert a.denominator == s.denominator == 1
        assert trace(h, q) == n * (1 - u * u) * u * s.numerator
        assert trace(lam * h % q, q) == -n * (1 - u * u) * u * u * a.numerator
        print(f"n={n} points={q.degree()} A={a} S={s}")


if __name__ == "__main__":
    check(9)
