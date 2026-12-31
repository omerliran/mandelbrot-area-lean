"""Check the transfer traces and polynomial eigenvectors by rational arithmetic."""

from fractions import Fraction as F
from math import comb


def add(a, b):
    result = [F(0)] * max(len(a), len(b))
    for i, x in enumerate(a):
        result[i] += x
    for i, x in enumerate(b):
        result[i] += x
    return result


def product(a, b, count):
    result = [F(0)] * count
    for i, x in enumerate(a[:count]):
        for j, y in enumerate(b[:count-i]):
            result[i+j] += x*y
    return result


def power(a, n, count):
    result = [F(1)] + [F(0)] * (count-1)
    if n < 0:
        b = [F(1)/a[0]]
        for k in range(1, count):
            b.append(-sum(x*b[k-i] for i, x in enumerate(a[1:k+1], 1))/a[0])
        a, n = b, -n
    while n:
        if n % 2:
            result = product(result, a, count)
        n //= 2
        a = product(a, a, count)
    return result


def velocity(c, count):
    # V(z) = z + c/z + c/(z f(z)) + ... , in terms of u=1/z store u V.
    one = [F(1)] + [F(0)] * (count-1)
    orbit = one.copy()
    value = one.copy()
    denominator = one.copy()
    d = 1
    while 2*d < count:
        denominator = product(denominator, orbit, count)
        inverse = power(denominator, -1, count)
        for j in range(2*d, count):
            value[j] += c*inverse[j-2*d]
        orbit = product(orbit, orbit, count)
        orbit[2*d] += c
        d *= 2
    return value


def eigencheck(c, m):
    p = power(velocity(c, m+1), m, m+1)[::-1]
    assert p[-1] == 1
    for i in range(m+1):
        k = m+i
        value = F(0)
        if k % 2 == 0:
            value = sum(p[j]*comb(j, k//2)*c**(j-k//2)
                        for j in range(k//2, m+1))
        assert value == p[i], (c, m, i, value, p[i])


def compose(a, c):
    result = [F(0)] * (2*len(a)-1)
    for j, x in enumerate(a):
        for i in range(j+1):
            result[2*i] += x*comb(j, i)*c**(j-i)
    return result


def seriescheck(c, count):
    # Test (7) as a formal series. Multiply through by (1-x) f - c.
    f = [c, F(0), F(1)]
    for j in range(9):
        h = compose([F(0)]*(j+1)+[F(1)], c)
        prev = [F(0)]
        for m in range(count):
            a = h[2*m+1:] or [F(0)]
            n = len(a)+len(f)+len(prev)
            left = add([F(0), F(0)]+a, [-x for x in product(f, prev, n)])
            expected = [F(0)]*(n+1)
            if m == 0:
                expected = add(expected, [F(0)] + h)
            expected[1] -= comb(j+m, j)*c**(j+1)
            assert not any(add(left, [-x for x in expected])), (j, m)
            prev = a
            h = product(h, f, len(h)+2)


def tracecheck(alpha, count):
    beta = 1-alpha
    c = alpha*beta
    # Diagonal kernel residues, keeping the moving pole separate.
    marked = [c*q for q in power(product([1, -1], [-c, 1, -1], count),
                                 -1, count)]
    val = marked
    if abs(2*alpha) < 1:
        val = add(marked, [alpha**(-m)/(1-2*alpha) for m in range(count)])
    assert abs(2*beta) > 1
    for m in range(count):
        rep = sum(z**(-m)/(2*z-1) for z in [alpha, beta] if abs(2*z) > 1)
        assert val[m]+1 == rep


def main():
    for alpha in [F(-1,3), F(1,4), F(2,5), F(-2,3), F(-3,4), F(-2), F(-3)]:
        c = alpha*(1-alpha)
        tracecheck(alpha, 28)
        for m in range(1, 19):
            eigencheck(c, m)
        seriescheck(c, 11)
    print("Polynomial eigenvectors, moving evaluation and fixed-point traces passed.")


if __name__ == "__main__":
    main()
