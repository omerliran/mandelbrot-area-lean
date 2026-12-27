"""Exact algebra checks for CardioidScreen.md. Requires sympy."""
from fractions import Fraction as Q
from itertools import product

from sympy import symbols, diff, cancel


def strips():
    z, v = symbols("z v")
    c = v/2-v**2/4
    p = (1-1/z**2)/4
    point = 1/(1-v)
    d2 = (1-v)*(1-1/v)
    assert cancel(p.subs(z, point)-c) == 0
    assert cancel(v*diff(c, v)/diff(p, z).subs(z, point)+1/d2) == 0
    assert cancel(point+point.subs(v, 1/v)-1) == 0
    print("Cardioid cover, normal displacement and reflected sides OK")


def denominators():
    for digits in product(range(1, 6), repeat=6):
        a, b, c, d = 1, 0, 0, 1
        lower = 1
        for v in digits:
            a, b, c, d = b, a+v*b, d, c+v*d
            lower *= v
        assert abs(a*d-b*c) == 1 and d >= lower
        assert abs(Q(b,d)-Q(a+b,c+d)) == Q(1, d*(c+d)) <= Q(1,d*d)
    # zeta(3/2) <= 3 by the integral test. If I <= log_2(Q)/32,
    # the moment factor is <= Q^(1/16).
    assert 3**1 < 2**2
    print("Continued fraction lengths and denominator products OK")


def product_series(a, b):
    res = [Q(0)] * min(len(a), len(b))
    for j, u in enumerate(a):
        for k in range(len(res)-j):
            res[j+k] += u*b[k]
    return res


def orbit_series(x, m):
    # Coefficients of s^D P_m(X(s)/s), X[0]=1.
    p = list(x)
    for j in range(m):
        p = product_series(p, p)
        shift = 2**(j+1)-1
        for k in range(shift, len(p)):
            p[k] += x[k-shift]
    return p


def faber(x, D):
    powers = [[Q(1)] + [Q(0)] * D]
    for j in range(D):
        powers.append(product_series(powers[-1], x))
    residual = [Q(0)] * (D+1)
    poly = [Q(0)] * (D+1)
    for j in range(D, -1, -1):
        poly[j] = Q(1) if j == D else -residual[D-j]
        for k in range(j+1):
            residual[D-j+k] += poly[j] * powers[j][k]
    assert residual == powers[0]
    return poly


def polynomials():
    m = 5
    D = 2**m
    x = [Q(1)] + [Q(0)] * D
    for j in range(1, D+1):
        x[j] = -orbit_series(x, m)[j]/D
    assert all(u.denominator & (u.denominator-1) == 0 for u in x)
    altered = list(x)
    altered[10] += Q(1, 2**19)
    originals, comparisons = [], []
    for i in range(1, m+1):
        degree = 2**i
        orbit = orbit_series([Q(1)] + [Q(0)]*degree, i)[::-1]
        assert faber(x, degree) == orbit
        changed = faber(altered, degree)
        assert (orbit == changed) == (degree < 10)
        for seq, poly in [(originals, orbit), (comparisons, changed)]:
            if seq:
                square = product_series(seq[-1]+[Q(0)]*(degree//2),
                                        seq[-1]+[Q(0)]*(degree//2))
                err = [a-b for a, b in zip(poly, square)]
                err[1] -= 1
                assert not any(err[degree//2:])
                if seq is originals:
                    assert not any(err)
            seq.append(poly)
    print("Dyadic Faber construction and degree cancellations through D=32 OK")


if __name__ == "__main__":
    strips()
    denominators()
    polynomials()
