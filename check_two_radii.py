"""Exact checks for CuspEscape and PositiveRecovery, Python 3.10+."""

from fractions import Fraction as Q
from math import comb


def cycle():
    # Both polynomial identities have degree below 17 in each variable
    # after replacing c by -T^2-T-2. The grid proves the identities.
    for t in range(-8, 9):
        c = -t*t - t - 2
        for x in range(-8, 9):
            y = x*x + c
            z = y*y + c
            w = z*z + c

            def cubic(v):
                return x**3 - v*x*x + (c-1-v)*x - 1 - c - c*v

            assert (x+t)*cubic(t) == x+y+z-t
            assert cubic(t)*cubic(-1-t)*(y-x) == w-x


def jacobi(n):
    h = comb(n+4, 4)
    c = [Q((-1)**j * comb(n, j) * comb(n+4+j, n), h)
         for j in range(n+1)]
    assert c[0] == 1 and sum(c) == Q((-1)**n, h)
    for j in range(n+1):
        nxt = c[j+1] if j < n else 0
        assert (j+1)*(j+5)*nxt == (j*(j+5) - n*(n+5))*c[j]
        moment = sum(v/(4+i+j) for i, v in enumerate(c))
        assert moment == (Q(1, 4*h*h) if j == 0 else 0)


def times(a, b):
    c = [Q(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def plus(a, b):
    c = list(a) + [0]*max(0, len(b)-len(a))
    for i, v in enumerate(b):
        c[i] += v
    return c


def scaled(s, a):
    return [s*x for x in a]


def fejer(m):
    # Coefficients of F_m(1-v), from the two Chebyshev expressions.
    last, now = [1], [-1, 2]
    f = [Q(1, m)]
    for j in range(1, m):
        f = plus(f, scaled(Q(2*(m-j), m*m), now))
        last, now = now, plus(times([-2, 4], now), scaled(-1, last))
    assert scaled(2*m*m, times(f, [1, -1])) == plus([1], scaled(-1, now))
    assert sum(f) == 1 and sum(map(abs, f)) <= 7**(m-1)
    return f


def recovery(m, power, k, shift):
    f = fejer(m)
    p = [Q(1)]
    for _ in range(power):
        p = times(p, f)
    coeff = [Q(0)] * (shift + k*(len(p)-1) + 1)
    for j, x in enumerate(p):
        coeff[shift+k*j] = x
    assert sum(coeff) == 1
    weights = [sum(coeff[i+1:]) for i in range(len(coeff)-1)]
    assert max(map(abs, weights), default=0) <= 7**(power*(m-1))
    if weights:
        assert plus(coeff, times([1, -1], weights)) == [1]+[0]*len(weights)
    # Check the recovery against density u^3 by exact integration.
    def mass(j):
        return Q(1, 4*comb(j+4, 4))

    residual = sum(x*mass(i) for i, x in enumerate(coeff))
    total = residual + sum(w*(mass(i)-mass(i+1)) for i, w in enumerate(weights))
    assert total == Q(1, 4) and 0 < residual <= total


if __name__ == "__main__":
    cycle()
    for n in range(1, 31):
        jacobi(n)
    for m in range(1, 14):
        recovery(m, 5, 1, 0)
        recovery(m, 6, 1, 0)
        recovery(m, 5, 3, 15*m)
    print("Cubic identities, Jacobi moments and rational recovery weights verified")
