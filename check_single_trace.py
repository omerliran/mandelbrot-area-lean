"""Check the distinct-cycle trace and the common pole period in SingleTrace.md.
Also check the ordinary discriminant identities in Discriminants.md.

Only exact arithmetic is used. Requires SymPy.
"""
from math import gcd
from sympy import (
    Matrix, Poly, QQ, Rational, ZZ, cyclotomic_poly, divisors, mobius,
    symbols, totient,
)

y, x, c, w = symbols("y x c w")
Zc = ZZ[c]


def multiplier_poly(n):
    """One factor of (w - multiplier) per cycle of exact period n."""
    Y = Poly(y, y, domain=Zc)
    C = Poly(c, y, domain=Zc)
    exact = {}
    f = Y
    for j in range(1, n+1):
        f = f**2 + C
        exact[j] = f - Y
        for i in divisors(j)[:-1]:
            exact[j] = exact[j].exquo(exact[i])
    B = Poly(exact[n].as_expr(), y, domain=ZZ[c, w])
    V = Poly(w - f.diff().as_expr(), y, domain=ZZ[c, w])
    Q = Poly(B.resultant(V), w, c, domain=ZZ)
    out = Poly(1, w, c, domain=ZZ)
    for factor, k in Q.factor_list()[1]:
        assert k % n == 0
        out *= factor**(k // n)
    assert out**n == Q
    return out


def point_trace(n, c0, m):
    """Use the quotient action and the projection directly."""
    Y = Poly(y, y, domain=QQ)
    C = Poly(c0, y, domain=QQ)
    f = Y
    for _ in range(n):
        f = f**2 + C
    mod = f - Y
    d = 2**n
    alphas = [Y**i for i in range(d)]

    def columns(sequence):
        return Matrix([[u.nth(k) for k in range(d)] for u in sequence]).T

    U = columns([((Y**2 + C)**i).rem(mod) for i in range(d)])
    P = sum((U**j for j in range(n)), Matrix.zeros(d)) / n
    assert P*P == P and U*P == P
    D = columns([(u*f.diff()).rem(mod) for u in alphas])
    assert U*D == D*U

    def mat_poly(g):
        I = Matrix.eye(d)
        out = Matrix.zeros(d)
        for a in g.all_coeffs():
            out = out*D + a*I
        return out

    phi = Poly(cyclotomic_poly(m, x), x)
    value = P.trace() - (P*D*mat_poly(phi.diff())*mat_poly(phi).inv()).trace()/phi.degree()
    return value, P.trace()


def check(n, h, rad, factors):
    assert gcd(n*h, rad**(n*h)) == n*h
    m = h*rad
    K = n*m
    den = Poly(1, c, domain=ZZ)
    N = 0
    t = symbols("t")
    data = []
    for p in divisors(n):
        d = K//p
        phi = Poly(cyclotomic_poly(d, x), x, domain=ZZ)
        assert cyclotomic_poly(m, x**(n//p)) == phi.as_expr()
        mult = factors[p].as_expr()
        N += factors[p].degree(w)
        # Resultant at t^p, keeping the derivative using integer polynomials.
        a = Poly(phi.as_expr(), x, domain=ZZ[c, t])
        b = Poly(mult.subs(w, t**p*x), x, domain=ZZ[c, t])
        H = a.resultant(b)
        H0 = Poly(H.subs(t, 1), c, domain=ZZ)
        den *= H0
        data.append((H0, H.diff(t).subs(t, 1)))

    assert den.degree() == N*totient(K)//2
    assert abs(den.LC()) == 4**den.degree()
    assert den.gcd(den.diff()).degree() == 0
    for c0 in (0, -1, 1):
        value, rank = point_trace(n, c0, m)
        assert N == rank
        expected = sum(g.subs(c, c0)/f.eval(c0) for f, g in data)/totient(K)
        assert value == expected
        if c0 == 0:
            assert value == 1 + (N-1)*sum(
                Rational(mobius(rad//e)*e, 1 - 2**(h*n*e))
                for e in divisors(rad))/totient(rad)
    print("n", n, "rank", N, "child period", K, "simple poles", den.degree(), "passed")


def check_discriminants():
    """Raw resultants and the cancellation in Discriminants.md."""
    Y = Poly(y, y, domain=Zc)
    C = Poly(c, y, domain=Zc)
    f = Y
    x_n = Poly(0, c, domain=ZZ)
    degrees = {n: n*2**(n-1) for n in range(1, 77)}
    for n in range(1, 7):
        f = f**2 + C
        x_n = x_n**2 + Poly(c, c, domain=ZZ)
        p = f - Y
        v = f.diff()
        D = 2**n
        delta = Poly(p.discriminant(), c, domain=ZZ)
        assert delta.degree() == degrees[n]
        assert abs(delta.LC()) == 4**degrees[n]
        assert abs(delta.eval(0)) == (D-1)**(D-1)
        assert delta == (-1)**(D*(D-1)//2)*Poly(p.resultant(v-1), c, domain=ZZ)
        assert Poly(p.resultant(v), c, domain=ZZ) == 2**(n*D)*x_n**n
        lead = delta.LC()
        ref = x_n**n
        for j in range(n):
            k = degrees[n]-j
            assert delta.nth(k) == lead*ref.nth(k)
        if n >= 2:
            assert 2*delta.nth(degrees[n]-1) == degrees[n]*delta.LC()
    for n in range(4, 76):
        for start in range(1, n-1):
            assert 3*degrees[n] == (4*degrees[start] + degrees[n+1]
                                    + sum(degrees[j] for j in range(start+2, n)))
    print("discriminants through n=6 and equal degrees through n=75 passed")


if __name__ == "__main__":
    check_discriminants()
    polys = {p: multiplier_poly(p) for p in range(1, 5)}
    for args in [(1, 6, 6), (2, 8, 2), (3, 6, 6), (4, 8, 2)]:
        check(*args, polys)
