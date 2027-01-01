"""Exact algebra for ComponentProjection, CardioidPeriod and ProjectedOrbit.

No numerical area calculation. Normalized even zeta values are obtained
by formal division of sine and cosine. Only Python's standard library is used.
"""

from fractions import Fraction as Q
from math import comb, factorial

from check_chordal_heat import square


def inverse(a):
    out = [1 / a[0]]
    for k in range(1, len(a)):
        out.append(-sum(x * y for x, y in zip(a[1:k + 1], reversed(out))) / a[0])
    return out


def product(a, b, n):
    out = [Q(0)] * (n + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(b), n + 1 - i)):
                out[i + j] += x * b[j]
    return out


def zeta_table(n):
    # [x^(2k)] x cot(x) = -2 zeta(2k)/pi^(2k) for k>0.
    sine = [Q((-1)**k, factorial(2*k + 1)) for k in range(n + 1)]
    cosine = [Q((-1)**k, factorial(2*k)) for k in range(n + 1)]
    inv = inverse(sine)
    cot = product(cosine, inv, n)
    csc = square(inv, n)
    for k in range(n + 1):
        assert csc[k] == (1 - 2*k) * cot[k]
    table = [Q(0)] + [-x / 2 for x in cot[1:]]
    assert table[1:4] == [Q(1, 6), Q(1, 90), Q(1, 945)]
    return table, csc


def polys_at_cusp(p):
    # Coefficients of P(b - 1/(4u^2)) in u^(-2).
    return [sum(x * comb(i, k) * (-1)**k / 4**i
                for i, x in enumerate(p) if i >= k) for k in range(len(p))]


def check_periodization(max_power, terms, zeta, csc):
    # Set x = pi*u. Cancel the nonpositive part of x^(-2m) by
    # a polynomial in csc(x)^2, which is affine in X.
    size = max_power + terms
    powers = [[Q(1)] + [Q(0)] * size]
    for i in range(max_power):
        powers.append(product(powers[-1], csc, size))
    for m in range(1, max_power + 1):
        coeff = [Q(1)] + [Q(0)] * (m + terms)
        for k in range(m, -1, -1):
            v = coeff[m - k]
            for j in range(terms + k + 1):
                coeff[m - k + j] -= v * powers[k][j]
        assert not any(coeff[:m + 1])
        for j in range(1, terms + 1):
            shift = -2 * comb(2*m + 2*j - 1, 2*j) * zeta[m+j]
            laplace = (-2 * factorial(2*m + 2*j - 1)
                       * zeta[m+j] / (factorial(2*j) * factorial(2*m - 1)))
            assert coeff[m + j] == shift == laplace


def convolution(h):
    n = len(h)
    out = [Q(0)] * (2*n)
    for i, x in enumerate(h):
        for j, y in enumerate(h):
            if x and y:
                out[i + j + 1] += (x * y * factorial(i) * factorial(j)
                                   / factorial(i + j + 1))
    return out


def value(p, z):
    v = Q(0)
    for a in reversed(p):
        v = v*z + a
    return v


def check_orbits(depth):
    p = [Q(0), Q(1)]
    b = Q(1, 4)
    h = [Q(0), Q(1, 4)]
    # Coefficients of lambda/2 - P_n(c_1(lambda)).
    error = [Q(0), Q(0), Q(1, 4)]
    for n in range(depth + 1):
        d = len(p) - 1
        orig = polys_at_cusp(p)
        assert orig[0] == b and d == 2**n and len(h) == 2*d
        for i in range(1, d + 1):
            assert h[2*i-2] == 0
            assert h[2*i-1] * factorial(2*i - 1) == -orig[i]
        derivative = [i*p[i] for i in range(1, d + 1)]
        assert value(derivative, Q(-1)) == (-1)**n
        assert not any(error[:n+2])
        assert error[n+2] == Q(1, 4)
        cross = sum(x * factorial(j+2) for j, x in enumerate(h)) / 4
        assert cross == (Q(1, 4) if n else Q(3, 8))
        physical = sum(x*y*factorial(i+j+1) for i, x in enumerate(h)
                       for j, y in enumerate(h) if x and y)
        assert physical == Q(1, 4) + sum(i*x*x for i, x in enumerate(error))
        assert physical >= Q(1, 4) + Q(n + 2, 16)

        p = square(p, 2*d)
        p[1] += 1
        new_h = [-x for x in convolution(h)]
        new_h[1] += Q(1, 4)
        for i, x in enumerate(h):
            new_h[i] += 2*b*x
        b = b*b + Q(1, 4)
        h = new_h
        q = [-x for x in square(error, 4*d)]
        for i, x in enumerate(error):
            q[i+1] += x
        error = q


def check_projection():
    for l in range(25):
        # Constant and linear coefficients of D^l applied to (1-z)/2.
        x = Q(1, 2 * (1+l)**3)
        y = x * (Q(3*l, 1+l) - 1)
        assert x / 2 - y / 4 == Q(3, 8*(l+1)**4)
    # sin^2(m x) in v=sin^2(x), using twice the cosine recurrence.
    prev = [Q(0)]
    cur = [Q(0), Q(1)]
    for m in range(1, 25):
        assert len(cur) == m+1 and cur[-1] == (-4)**(m-1)
        assert cur[0] == 0 and cur[1] == m*m
        new = [Q(0)] * (m+2)
        new[1] = 2
        for i, x in enumerate(cur):
            new[i] += 2*x
            new[i+1] -= 4*x
        for i, x in enumerate(prev):
            new[i] -= x
        prev, cur = cur, new


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_periodization(16, 6, *zeta_table(22))
    check_orbits(5)
    check_projection()
    print("Exact main-chart products, periodization and harmonic factors passed.")
