"""Exact algebraic checks for MultiplierProduct.md. Requires SymPy."""

from math import gcd

import sympy as s


def assert_zero(expr):
    assert s.cancel(expr) == 0, s.factor(expr)


def maps():
    z, lam, t, rho, w, T, Z = s.symbols("z l t r w T Z")
    f = lam * z * (1 - z) / (1 - t * z)
    df = s.diff(f, z)
    nu = t / lam
    X = 2 - lam - nu
    finite = (1 - lam) / (t - lam)
    assert_zero(f.subs(z, finite) - finite)
    assert_zero(df.subs(z, finite) - X / (1 - t))
    assert_zero(df - lam * ((1 - z) ** 2 - (1 - t) * z**2) / (1 - t * z) ** 2)
    assert_zero(s.diff(X * (2 - X) / 4, lam) - (1 - X) * (t / lam**2 - 1) / 2)
    for sign in [1, -1]:
        params = {t: 1 - rho**2, z: 1 / (1 + sign * rho)}
        assert_zero(df.subs(params))
        assert_zero(f.subs(params) - lam / (1 + sign * rho) ** 2)
    local = s.cancel((1 - f.subs({t: 1 - rho**2, z: 1 - rho * Z}) / lam) / rho)
    assert_zero(local.subs(rho, 0) - (Z + 1 / Z))
    selector = ((2 + 2 * Z - t * w) / (1 + Z) ** 2) ** 2
    assert_zero(selector.subs({Z: 1, t: 0}) - 1)
    assert_zero(selector.subs({Z: T, t: 1, w: 1 - T**2}) - 1)
    print("Fixed and critical points, return map and selector checked")


def multipliers():
    # Cubic of fixed multipliers. Traces by logarithmic differentiation.
    z, a, b = s.symbols("z a b")
    cubic = z**3 - a * z**2 + b * z - a + 2
    # Sum P'(r)/P(r)*r over all cube roots via inverse modulo z^3-1.
    field = s.QQ.frac_field(a, b)

    def fixed_index(n):
        poly = s.Poly(cubic, z, domain=field)
        cyc = s.Poly(z**n - 1, z, domain=field)
        expr = s.Poly(z, z, domain=field) * poly.diff() * poly.invert(cyc)
        return expr.rem(cyc).nth(0)

    R = a + b
    D = R**2 - 3 * R + 9
    assert_zero(1 - fixed_index(3) + 3 * a / D)
    assert_zero(1 - fixed_index(2) - 2 / (1 - (b + 2 * a)))
    # Product in a second normalization whose two critical points are ±1.
    l, v = s.symbols("l v")
    sig = ((2 - l) ** 2 - v**2) / l**2
    a0 = 2 + l * sig
    b0 = sig + l * (a0 - l)
    D0 = (a0 + b0) ** 2 - 3 * (a0 + b0) + 9
    N0 = 3 + 2 * a0 + b0

    def orbit_eval(start):
        p, q = start, 1
        for k in range(3):
            p, q = p * p + v * p * q + q * q, l * p * q
            if k == 0:
                den = p - start * q
        return s.cancel((p - start * q) / den)

    assert_zero(orbit_eval(1) * orbit_eval(-1) - l**6 * (1 + (a0 + D0) * N0))
    print("Period-two index and period-three product and index checked")


def low_periods():
    X, t, w, rho, v = s.symbols("X t w r v")
    mu = X / (1 - t)
    s1 = 2 + t * mu
    s2 = t + (2 - X) * mu
    period2 = (1 - t) * (s2 + 2 * s1 - w)
    disc = 5 - t - (1 - t) * w
    assert_zero(period2 - disc + (X - 1 - t) ** 2)
    R = s1 + s2
    N = 3 + 2 * s1 + s2
    period3 = s.cancel(
        (1 - t) ** 3 * ((w - 1) ** 2 + N * (R**2 - 3 * R + 9 - s1 * (w - 1)))
    )
    y = X * (2 - X)
    assert_zero(
        period3.subs(t, 0) - (y**3 + 8 * y**2 + (16 - 2 * w) * y + (w - 8) ** 2)
    )
    assert_zero(period3.subs(t, 1) - X**3 * (4 - X) * (3 - X) ** 2)
    scaled = s.expand(period3.subs({t: 1 - rho**2, X: 3 + rho * v}))
    assert scaled.coeff(rho, 0) == scaled.coeff(rho, 1) == 0
    assert_zero(scaled.coeff(rho, 2) - 9 * (3 * v**2 + 1 - w))
    print("Period two and three specializations checked")


def angular():
    z = s.Symbol("z")
    lval = 2 - z - 1 / z
    weight = s.expand(-((1 - lval) ** 2) * (z - 1 / z) ** 2 / 4)
    coeff = {i: weight.coeff(z, i) for i in range(-4, 5)}
    assert coeff[0] == 1
    assert_zero(weight - sum(c * z**i for i, c in coeff.items()))
    for n in range(1, 97):
        # Orthogonality on the full cyclic group and divisor subtraction.
        primitive = sum(
            s.mobius(n // d) * d * sum(c for j, c in coeff.items() if j % d == 0)
            for d in s.divisors(n)
        )
        # Independent computation modulo the cyclotomic polynomial.
        cyclo = s.cyclotomic_poly(n, z)
        numerator = sum(c * z ** (j % n) for j, c in coeff.items())
        remainder = s.Poly(numerator, z, domain=s.QQ).rem(s.Poly(cyclo, z, domain=s.QQ))
        # Power sums of the primitive roots via Newton's recurrence.
        poly = s.Poly(cyclo, z)
        degree = sum(gcd(i, n) == 1 for i in range(1, n + 1))
        assert degree == poly.degree()
        sums = [degree]
        for k in range(1, degree):
            sums.append(
                -k * poly.nth(degree - k)
                - sum(poly.nth(degree - i) * sums[k - i] for i in range(1, k))
            )
        assert primitive == sum(remainder.nth(k) * sums[k] for k in range(degree))
        if n == 3:
            assert primitive / (8 * n**2) == s.Rational(1, 12)
    print("Angular mean and primitive angular sums through order 96 checked")


if __name__ == "__main__":
    maps()
    multipliers()
    low_periods()
    angular()
