"""Small exact checks for TwoSheets, EdgeMotion and EdgeAverage.

Run with Python 3 and sympy. These are polynomial checks, not limit tests.
"""

from sympy import Rational, diff, expand, prod, resultant, symbols

s, t = symbols("s t")
c = (1 - s**2) / 4
alpha, beta = (1 - s) / 2, (1 + s) / 2


def orbit(layers):
    p = c
    top = bottom = 1
    for _ in range(layers):
        top = expand(top * (p + beta))
        bottom = expand(bottom * (p + alpha))
        p = expand(p**2 + c)
        assert expand(top * (p - alpha) * beta**2 - bottom * (p - beta) * alpha**2) == 0
    q = alpha + s * t
    assert expand(q**2 + c - q - s**2 * t * (t - 1)) == 0


def edge(size):
    # The first and last continuant steps are kept symbolic.
    rho, delta = symbols("rho delta")
    x = symbols(f"x1:{size}")  # squared initial edges
    a, b = 1, s - rho
    for value in x[:-1]:
        a, b = b, expand(s * b + value * a)
    y = s * b + (x[-1] + t * delta) * a
    reflected = y.subs(s, -s)
    determinant = (2 * rho) ** size * prod(
        v ** (size - j) for j, v in enumerate(x[:-1], 1)
    ) * (x[-1] + t * delta)
    assert expand(resultant(y, reflected, s) - determinant) == 0
    wronskian = expand(diff(y, t) * reflected - y * diff(reflected, t))
    assert expand(wronskian - 2 * s * rho * delta * prod(x[:-1])) == 0


if __name__ == "__main__":
    orbit(5)
    for size in (2, 4, 6):
        edge(size)
    assert (Rational(1, 2) + Rational(1, 8)) / 2 == Rational(5, 16)
    print("Orbit identities through depth 5 and exact edge tests at sizes 2, 4, 6 pass.")
