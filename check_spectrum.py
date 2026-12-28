"""Exact finite tests of Phase, Twist and Spectrum. Run beside check_cuts.py."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from check_cuts import critical_orbit, radical, signs, subtract_shift


def phase():
    # All angles are in turns. Check the real inverse derivative kernel.
    for i, a, b in product(range(9), range(17), range(19)):
        t, u, v = Q(i, 9), Q(2*a+1, 71), Q(2*b+1, 83)
        s, r = signs(u, t, 8), signs(v, t, 8)
        if s == r:
            continue
        total = 0
        for j, (left, right) in enumerate(zip(s, r)):
            total += left * right * (
                (2**j*u-t) % Q(1, 2) - (2**j*v-t) % Q(1, 2)
            )
            if left != right:
                break
        assert total == Q(1, 2) - (u-v) % 1


# Truncated time series at x=i/w.
N = 6
zero = [Q(0)] * (N+1)
one = [Q(1)] + zero[1:]


def times(a, b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(N+1)]


def add_to(a, b, c=1):
    return [x+c*y for x, y in zip(a, b)]


def power(a, r):
    # a times (a^r)' = r a' a^r.
    assert a[0] == 1
    b = [Q(1)]
    for k in range(1, N+1):
        b.append(sum(((r+1)*j-k)*a[j]*b[k-j] for j in range(1, k+1))/k)
    return b


def spatial_power(a, r):
    # Same identity in a spatial variable, with time series as coefficients.
    assert a[0] == one
    b = [one]
    for k in range(1, len(a)):
        c = zero
        for j in range(1, k+1):
            c = add_to(c, times(a[j], b[k-j]), ((r+1)*j-k)/k)
        b.append(c)
    return b


def shift(a, j):
    return ([Q(0)]*j + a)[:N+1]


def data(size):
    # H(v) = C + v P(1/v^2), where P(s)^2=P(x^4 s^2)+x^2 C s.
    orbit = critical_orbit(N//2)
    c = [Q(0) if j % 2 else (-1)**(j//2)*orbit[j//2] for j in range(N+1)]
    p = [one, [v/2 for v in shift(c, 2)]]
    for j in range(2, size+1):
        b = zero if j % 2 else shift(p[j//2], 2*j)
        for k in range(1, j):
            b = add_to(b, times(p[k], p[j-k]), -1)
        p.append([v/2 for v in b])
    a = [one, c]
    for pj in p[1:]:
        a.extend([pj, zero])

    # The scaled differences q=(c-X)/w^2 satisfy q=C-x sigma sqrt(q_tail).
    values = [one]
    for _ in range(N):
        values = [subtract_shift(c, radical(q, sign), 1)
                  for q in values for sign in (-1, 1)]
    return a, values


def choose(r, n):
    return prod(((r-j)/(j+1) for j in range(n)), start=Q(1))


def faber(alpha, a, values, size):
    # P_p(y)=p sum_k y^(k+alpha) [s^(n-k)](sH(1/s))^(-k-alpha)/(k+alpha).
    exponents = [k+alpha for k in range(size)]
    inverse = [spatial_power(a, -r) for r in exponents]
    forward = [spatial_power(a, r) for r in exponents]
    powers = [[power(q, r) for q in values] for r in exponents]
    rows, kernel = [], []
    for n, p in enumerate(exponents):
        row = [zero]*len(values)
        line = [zero]*size
        for k in range(n+1):
            r = exponents[k]
            coef = [v/r for v in inverse[k][n-k]]
            for j, qpower in enumerate(powers[k]):
                row[j] = add_to(row[j], times(coef, qpower), p)
            for m in range(size):
                line[m] = add_to(line[m], times(coef, forward[k][k+m+1]))
        assert all(q[0] == (-1)**n * choose(p-1, n) for q in row)
        rows.append(row)
        kernel.append(line)
    return rows, kernel


def twist():
    size = 4
    a, values = data(size)
    for alpha in [Q(1, 2), Q(1, 3), Q(2, 7)]:
        beta = 1-alpha
        u, h = faber(alpha, a, values, size)
        v, g = faber(beta, a, values, size)
        assert h[0][0] == a[1]
        for n, m in product(range(size), repeat=2):
            assert h[n][m] == g[m][n]
            gram = zero
            for x, y in zip(u[n], v[m]):
                gram = add_to(gram, times(x, y))
            assert gram == [len(values)*(n+m+1)*t for t in h[n][m]]


def residues():
    for n in range(1, 1025):
        h, q = 0, n
        while q % 2 == 0:
            h, q = h+1, q//2
        # The initial word is the subset encoded by the set bits of k.
        total = 0
        for k in range(2**h):
            j = k.bit_length()-1
            b = n//2**j if k else 2*n
            assert b % 2 == 0
            m = b-q
            assert m > 0
            total += m
        assert total == n*(h+1)
        for alpha in (Q(1, 2), Q(1, 3), Q(2, 7)):
            beta = 1-alpha
            if n <= 16:
                weight = n*alpha*choose(beta+n-1, n)**2/(n-alpha)**2
                assert weight == alpha/n * choose(beta+n-2, n-1)**2


if __name__ == "__main__":
    phase()
    twist()
    residues()
    print("Passed inverse derivative, Faber, mixed product and spectral tests.")
