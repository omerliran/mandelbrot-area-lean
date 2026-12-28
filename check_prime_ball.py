"""Exact algebra checks for PrimeBall.md. Requires SymPy."""
import sympy as sp

x = sp.Symbol("x")
checked_primes = []


def data(m):
    orbit = [x]
    B = [sp.Integer(1)]
    for j in range(m):
        B += [sp.expand(u*orbit[j]) for u in B]
        orbit.append(sp.expand(orbit[j]**2+x))
    return orbit[-1], B


def product_matrix(F, B, u):
    D = len(B)
    cols = []
    for v in B:
        a = sp.Poly(u*v, x, domain=sp.QQ_I).rem(F)
        col = [0]*D
        for j in reversed(range(D)):
            col[j] = a.nth(j)
            a -= sp.Poly(B[j]*col[j], x, domain=sp.QQ_I)
        assert a.is_zero
        cols.append(col)
    return sp.Matrix(cols).T


def ring(m, r):
    P, B = data(m)
    D = 2**m
    F = sp.Poly(P+r/sp.Integer(3), x, domain=sp.QQ_I)
    # In the scaled basis, all 3D B_j multiplications are integral.
    scale = sp.diag(*[D if j % 2 == 0 else 1 for j in range(D)])
    inv = scale.inv()
    for j in range(D):
        M = product_matrix(F, B, 3*D*B[j])
        assert all(t.is_Integer for t in (inv*M*scale))

    def norm(z):
        A = sum(B[j]*z[j]*(D if j % 2 == 0 else 1) for j in range(D))
        n = product_matrix(F, B, 3*A).det()
        Q = sp.Poly(A, x, domain=sp.QQ_I)
        R = sp.resultant(F.mul_ground(3), Q)*3**(D-Q.degree())
        assert sp.expand(R-n) == 0
        N = sp.expand(n*sp.conjugate(n))
        assert N.is_Integer and N > 0
        if D <= 4:
            for p in sp.factorint(int(N)):
                p = int(p)
                if p*p <= N:
                    continue
                assert p % 4 == 1
                degrees = []
                for root in sp.sqrt_mod(-1, p, all_roots=True):
                    a = sp.Poly(A.subs(sp.I, root), x, modulus=p)
                    f = sp.Poly(3*P+r, x, modulus=p)
                    degree = f.gcd(a).degree()
                    if degree:
                        degrees.append(degree)
                assert degrees == [1]
                checked_primes.append(p)

    z = [j-2+sp.I*(j+1) for j in range(D)]
    norm(z)
    norm(z[:-1]+[0])
    for a, b in [(sp.I, 0), (0, D**2)]:
        g = []
        for j in range(0, D, 2):
            v, w = z[j:j+2]
            g += [v+a*w, w+b*v]
        norm(g)


def sphere(D):
    t = sp.Symbol("t")
    # Integrate (D t - 1)(1-t)^(D-2) log(t) on [0,1].
    p = sp.Poly((D*t-1)*(1-t)**(D-2), t)
    value = -sum(c/sp.Integer(1+j)**2 for (j,), c in p.terms())
    assert D*value == 1
    assert value*sp.Rational(D, D+1) == sp.Rational(1, D+1)


def shear():
    a, b, t = sp.symbols("a b t", real=True)
    q = a**2+b**2
    f = ((2+t**2*q)**2-4*t**2*b**2)/(1+t**2*q)**2
    coefficient = sp.log(f).series(t, 0, 4).removeO().expand()/2
    expect = sp.log(2)+(a**2-b**2-3*q)*t**2/4
    assert sp.simplify(coefficient-expect) == 0


if __name__ == "__main__":
    for m in [1, 2, 3]:
        for r in [4**m, 2*4**m]:
            ring(m, r)
    for D in range(2, 65):
        sphere(D)
    shear()
    assert checked_primes
    print(len(checked_primes), 'large prime witnesses checked')
    print("Integral multiplication, norm, angular and shear identities verified")
