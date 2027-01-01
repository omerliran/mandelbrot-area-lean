"""Finite tests for TraceProjection, TraceSpectrum and MultiplierPlateau.

Pure Python 3.9+. Samples of the fixed algebras are computed exactly
modulo a prime. The inequalities, period weights and quadrature checks
use integers and rational numbers. No area estimate or limit test.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd

MOD = 1000003


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def minus(f, g):
    return trim([((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % MOD
                 for i in range(max(len(f), len(g)))])


def times(f, g):
    h = [0] * max(0, len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                h[i+j] += x*y
    return trim([x % MOD for x in h])


def divide(f, g):
    a = f.copy()
    q = [0] * max(0, 1 + len(f) - len(g))
    u = pow(g[-1], -1, MOD)
    while len(a) >= len(g):
        i = len(a) - len(g)
        q[i] = t = a[-1]*u % MOD
        for j, y in enumerate(g):
            a[i+j] = (a[i+j] - y*t) % MOD
        trim(a)
    return trim(q), a


def inv(f, modulus):
    a, b, u, v = modulus, f, [], [1]
    while b:
        q, r = divide(a, b)
        a, b, u, v = b, r, v, minus(u, times(q, v))
    assert len(a) == 1
    return times(u, [pow(a[0], -1, MOD)])


def deriv(f):
    return trim([i*f[i] % MOD for i in range(1, len(f))])


def coeff(f, i):
    return f[i] if i < len(f) else 0


def orbit(c, n):
    fs = [[0, 1]]
    for _ in range(n):
        fs.append(minus(times(fs[-1], fs[-1]), [-c]))
    return fs


def point_trace(c, r, k):
    f = orbit(c, r)
    modulus = minus(f[-1], f[0])
    d = len(modulus) - 1
    derivative = deriv(f[-1])

    def mul(x, y):
        return divide(times(x, y), modulus)[1]

    def trace(x):
        return coeff(mul(deriv(modulus), x), d - 1)

    v = [1]
    for _ in range(k):
        v = mul(v, derivative)
    answer = trace(inv(minus([1], v), modulus))
    if c != 0:
        w, power, sums, es = inv(v, modulus), [1], [0], [1]
        for i in range(1, d+1):
            power = mul(power, w)
            sums.append(trace(power))
            e = -sum(es[i-j]*sums[j] for j in range(1, i+1))
            es.append(e * pow(i, -1, MOD) % MOD)
        assert answer == sum(j*e for j, e in enumerate(es)) * pow(sum(es), -1, MOD) % MOD
    return answer


def divisors(n):
    return [k for k in range(1, n+1) if n % k == 0]


def phi(n):
    return sum(gcd(n, k) == 1 for k in range(1, n+1))


def check_projection(n, c):
    f = orbit(c, n)
    modulus = minus(f[-1], f[0])
    a = inv(minus([1], deriv(f[-1])), modulus)
    s = 0
    for i in range(n):
        v, diagonal = a, 0
        for j in range(2**n):
            diagonal += coeff(v, j)
            v = divide(times(v, f[i]), modulus)[1]
        r = gcd(i, n)
        assert diagonal % MOD == point_trace(c, r, n//r)
        if i == 0:
            assert diagonal % MOD == 0
        s += diagonal
    direct = sum(phi(k) * point_trace(c, n//k, k) for k in divisors(n) if k > 1)
    assert (direct - s) % MOD == 0
    if c == 0:
        d = 2**n
        N = sum(phi(k) * 2**(n//k) for k in divisors(n)) // n
        assert (direct*(d - 1) - n*(d - N)) % MOD == 0
    if n % 2 == 0:
        direct += point_trace(c, n//2, 4) - point_trace(c, n//2, 2)
        assert direct % MOD == sum(phi(k)*point_trace(c, n//k, 4 if k == 2 else k)
                                   for k in divisors(n) if k > 1) % MOD


def check_infinity(n):
    leading = 0
    for k in divisors(n)[1:]:
        r = n//k
        signed = linear = 0
        for signs in product((-1, 1), repeat=r):
            sign = 1
            for x in signs:
                sign *= x**k
            signed += sign
            linear += sign*sum(signs)
        if n % 2:
            assert signed == 0
            leading += phi(k)*k*Q(linear, 2)
        else:
            leading -= phi(k)*signed
    expect = n*phi(n) if n % 2 else -sum(phi(k)*2**(n//k)
                                         for k in divisors(n) if k % 2 == 0)
    assert leading == expect


def check_bounds():
    T = Q(151, 4)
    assert Q(41, 2)**6 < T**5
    assert T**3 < (15**3) * (2**4)
    assert T/40 + (T/40)**2/19/(1 - T/(2*(380**2 - 20))) < Q(199, 200)
    assert T**2 * 4 < (4*15)**3
    cubic = [0, -6, 18, -12]
    assert sum(Q(x, i+1) for i, x in enumerate(cubic)) == 0
    assert sum(Q(cubic[i], i) for i in range(1, 4)) == -1
    for k in range(1, 401):
        raw = sum(phi(t) for t in divisors(k) if t > 1)
        assert raw == k-1
        powers = [k if t != 2 else 2*k for t in divisors(k) if t > 1]
        assert all(t >= 3 for t in powers)
        for q in range(1, 9):
            r = k//gcd(k, q)
            assert Q(k, q*r) == Q(gcd(k, q), q)


if __name__ == "__main__":
    check_bounds()
    for n in range(2, 29):
        check_infinity(n)
    for n in range(1, 7):
        for c in [-2, 0, 2, 3, 5]:
            check_projection(n, c)
    print("OK: cyclic and pointed traces, Newton recurrence, correction, moments and bounds")
