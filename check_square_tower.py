"""Exact ring checks for SquareTower.md. Requires SymPy."""
from collections import Counter
import sympy as sp

x, y, z, c = sp.symbols("x y z c")
I = sp.I
primes = tuple(sp.primerange(3, 1024))


def poly(expr):
    return sp.Poly(expr, c, domain=sp.ZZ)


def check_identities():
    A, B = x**2-y**2, 2*I*x*y
    assert sp.expand(A**2-B**2-(x**2+y**2)**2) == 0
    assert sp.expand(2*I*A*B+4*x*y*(x**2-y**2)) == 0
    assert sp.cancel((I-1)**2*(x**3-x)/(4*x**2)-(x**2-1)/(2*I*x)) == 0
    assert sp.expand(A-z*B - (x-y*(I*z+sp.sqrt(1-z**2))) *
                     (x-y*(I*z-sp.sqrt(1-z**2)))) == 0
    assert sp.cancel(sp.diff(x**-2, x)**2 /
                     (4*(x**-6-x**-2)) - 1/(1-x**4)) == 0


def check_row(m, h, r, j, hits):
    D = 2**m
    t, T = D**6+1, 2**h*D**5
    F = poly(c)
    for _ in range(m):
        F = F**2+poly(c)
    F += poly(r)
    X, Y = poly(T**2), poly((t*c+2*j)**2)
    for _ in range(h-1):
        A, B = (X*X).rem(F), (Y*Y).rem(F)
        X, Y = ((A+B)**2).rem(F), (-4*X*Y*(A-B)).rem(F)
    g = sp.resultant(F.as_expr(), X.as_expr()+I*Y.as_expr(), c)
    a, b = g.as_real_imag()
    assert a.is_Integer and b.is_Integer
    H = ((X*X+Y*Y)**2).rem(F)
    n = int(F.resultant(H))
    assert n == (a*a+b*b)**2 and n % 2 == 1
    modulus = 2**(h+2-m)
    for p in primes:
        if n % p == 0:
            assert p % modulus in (1, modulus-1)
            e, rem = 0, n
            while rem % p == 0:
                e += 1
                rem //= p
            assert e % 2 == 0 and pow(p, e//2, 2**(h+2)) == 1
            hits[p, modulus] += 1
            d = sp.gcd(F.set_modulus(p), H.set_modulus(p))
            assert d.degree() > 0
            for f, _ in d.factor_list()[1]:
                assert pow(p, int(sp.ilcm(f.degree(), 2)), 2**(h+2)) == 1
    return n


def v2(n):
    assert n
    return (n & -n).bit_length()-1


def test_basic():
    hits = Counter()
    rows = 0
    for m, heights in [(1, [1, 2, 3, 4, 5, 6]), (2, [2, 3, 4]), (3, [3, 4])]:
        for h in heights:
            choices = []
            for j in range(2*2**m+1):
                pair = [check_row(m, h, r, j, hits)
                        for r in (4**m+1, 2*4**m+1)]
                assert v2(pair[1]-pair[0]) == 2*m+2*h+1
                choices.append(pair[0]*pair[1])
                rows += 2
            assert max(choices) > 0
    assert hits
    print(rows, "squared norms,", rows//2, "exact valuations,",
          sum(hits.values()), "prime incidences,",
          len(hits), "distinct (prime, modulus) pairs.")


def grouped_one(r, h, K, T, t, g):
    """Product over all Kth roots of unity, m=1 so c^2=-c-r."""
    # Each pair represents A(z)+c B(z), with z^K=1.
    cycl = sp.Poly(z**K-1, z, domain=sp.ZZ)

    def lift(a, b=0):
        return tuple(sp.Poly(u, z, domain=sp.ZZ).rem(cycl) for u in (a, b))

    def add(P, Q, n=1):
        return tuple(p+q.mul_ground(n) for p, q in zip(P, Q))

    def mul(P, Q):
        a, b = P
        d, e = Q
        return ((a*d-r*b*e).rem(cycl), (a*e+b*d-b*e).rem(cycl))

    X = lift(T**2)
    G = lift(*[int(poly(g).rem(poly(c**2+c+r)).nth(i)) for i in (0, 1)])
    Y = mul(lift(t**2*z**2), mul(G, G))
    for _ in range(h):
        u, v = mul(X, X), mul(Y, Y)
        s = add(u, v)
        X, Y = mul(s, s), mul(lift(-4), mul(mul(X, Y), add(u, v, -1)))
    a, b = X
    R = (a*a-a*b+r*b*b).rem(cycl)
    n = int(cycl.resultant(R))
    assert n > 0 and n % 2 == 1
    for p in primes:
        if n % p == 0:
            assert p % 2**(h+1) in (1, 2**(h+1)-1)
    return n


def test_grouped():
    tests = 0
    for K, h, indices in [(1, 3, range(25)), (3, 3, range(73)),
                          (7, 3, [0, 1, 168]), (9, 4, [0, 1, 216])]:
        B = 2**(5+(K-1).bit_length())
        T = 2**h*B
        for j in indices:
            t = 2*B+1+2*j
            for r in (5, 9):
                a, b, d = [grouped_one(r, h, K, T, t, g)
                           for g in (c**2, c*(c+1), (c+1)**2)]
                assert (a*d-b*b) % T**(4*K) == 0
                step = 2**(4*K*v2(T)+2*h)
                assert (a*d-b*b) % step == 0
                assert ((a*d-b*b)//step) % 2 == int(K % 3 != 0)
                tests += 1
    print(tests, "grouped dyadic congruences.")


def test_matched():
    x, y = sp.symbols("x y")
    A = (x*(x-7), (x+1)*(x-1), (x+1)*(x-7), x*(x-1))
    assert sp.expand(A[0]*A[1]-A[2]*A[3]) == 0
    H = sum(s*f*f.subs(x, y) for s, f in zip((1, 1, -1, -1), A))
    assert sp.expand(H-6*(x+y)**2+42*(x+y)+48) == 0
    tests = 0
    for K, h, indices in [(1, 3, range(33)), (3, 3, range(97)),
                          (7, 3, [0, 224]), (9, 4, [0, 288])]:
        B = 2**(5+(K-1).bit_length())
        T = 2**h*B
        for j in indices:
            t = 2*B+1+2*j
            for r in (5, 9):
                a, b, d, e = [grouped_one(r, h, K, T, t, g.subs(x, c)) for g in A]
                assert (a*b-d*e) % T**(4*K) == 0
                tests += 1
    print(tests, "matched input congruences.")


if __name__ == "__main__":
    check_identities()
    test_basic()
    test_grouped()
    test_matched()
