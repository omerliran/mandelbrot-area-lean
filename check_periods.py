"""Exact symbolic checks for Periods.md. Requires sympy."""
from sympy import Poly, ZZ, Rational, cyclotomic_poly, divisors, symbols, totient

c, y, z = symbols("c y z")
R = ZZ[c]
Y = Poly(y, y, domain=R)
C = Poly(c, y, domain=R)
one = Y**0


def res(p, q):
    return Poly(p.resultant(q), c, domain=ZZ)


def substitute(poly, v, modulus):
    out = 0 * Y
    for a in poly.all_coeffs():
        out = (out * v + a).rem(modulus)
    return out


def check_degree(result, exponent):
    assert result.degree() == exponent
    assert abs(result.LC()) == 4**exponent


def check_periods():
    f, b = [Y], {}
    for n in range(1, 7):
        f.append(f[-1]**2 + C)
        b[n] = f[n] - Y
        for k in divisors(n)[:-1]:
            b[n] = b[n].exquo(b[k])
    for n in range(1, 6):
        for m in range(n + 1, 7):
            r = res(b[n], b[m])
            assert res(b[n], b[m].compose(-Y)) == 1
            if m % n:
                assert r == 1
                continue
            d = m // n
            phi = Poly(cyclotomic_poly(d, z), z, domain=ZZ)
            assert r == res(b[n], substitute(phi, f[n].diff(), b[n]))
            check_degree(r, n * b[n].degree() * int(totient(d)) // 2)
    assert res(b[1], b[2]) == Poly(4 * c + 3, c)
    print("Primitive periods, signed products and cyclotomic resultants through 6 passed")

    for n in range(1, 5):
        p = f[n] - Y
        v = f[n].diff().rem(p)
        w = one
        for j in range(2, 8):
            w = (v * w + one).rem(p)
            q = res(p, w)
            check_degree(q, n * 2**(n-1) * (j-1))
            if n*j <= 6:
                assert (f[n*j] - Y).exquo(p).rem(p) == w
    print("Fixed-point quotients through iterate 6 and degrees through n=4, j=7 passed")


def check_weights():
    for h in range(5, 65):
        beta = {j: -totient(j) / j for j in range(1, h+1)}
        a = -sum(beta.values())
        b = -sum(j*x for j, x in beta.items())
        u = ((5*h+1)*a - 2*b) / (2*h*h)
        v = (2*b - (3*h+1)*a) / (2*h*h)
        for j in range(h+1, 3*h+1):
            beta[j] = u if j <= 2*h else v
        assert max(abs(x) for x in beta.values()) <= 3
        if h == 5:
            seven = {j: beta[j] for j in range(1, 6)}
            seven.update({6: Rational(214, 15), 7: -Rational(54, 5)})
            check(seven, h)
        check(beta, h)
    print("Both zero sums and matching the pole through the specified order passed")


def check(beta, h):
    assert sum(beta.values()) == sum(j*x for j, x in beta.items()) == 0
    for k in range(1, h+1):
        assert -sum(j*beta[j] for j in divisors(k)) == k


def check_phases():
    # In ZZ[z]/(z^L+1), the normalized sum over phases is the constant coefficient.
    # After canceling the two differences, the summand defining d_k is
    # (1+z+...+z^(k-1))(1+z^(-1)+...+z^(-(k-1))).
    for length in range(5, 71):
        for k in range(1, 5*length+1):
            value = k + 2*sum((-1)**j * (k-j*length) for j in range(1, k//length+1))
            a = k % (2*length)
            assert value == min(a, 2*length-a)
    print("Phase quadrature through length 70 and five times each length passed")


if __name__ == "__main__":
    check_periods()
    check_weights()
    check_phases()
