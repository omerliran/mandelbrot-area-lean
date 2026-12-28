"""Exact finite checks for the two Vandermonde sums. Requires SymPy."""
import sympy as sp
from itertools import combinations, product

I, x = sp.I, sp.Symbol('x')


def simp(a):
    return sp.cancel(sp.expand(a))


def inverse_test(Q, h, E):
    """Check (12) both from the nodes and by polynomial division."""
    n = len(E)
    U = [z if sp.im(z)>0 else z.conjugate() for z in E]
    V = sp.Matrix(n,n,lambda j,k:U[j]**k)
    T = sp.diag(*[1/Q.diff().eval(u) for u in U])
    form = (V.T*T*V).applyfunc(lambda a:sp.re(simp(a)))
    J = sp.Matrix(n,n,lambda j,k:
                  sp.rem(x**(j+k), Q.as_expr(), x).expand().coeff(x,n-1))
    assert form == J
    B = sp.Matrix(n,n,lambda j,k:Q.nth(j+k+1))
    assert J*B == sp.eye(n)
    G = Q**2 + sp.Poly(h**2,x)
    A2 = [simp(I/G.diff().eval(u)) for u in U]
    gram = (V.T*sp.diag(*A2)*V).applyfunc(simp)
    assert gram == gram.conjugate()
    assert all(gram[:k,:k].det() > 0 for k in range(1,n+1))


def square(z):
    return simp(z*z.conjugate())


def vandermonde(T):
    return simp(sp.prod(v-u for u, v in combinations(T, 2)))


def signed(E):
    n = len(E)
    h = -sp.im(sp.prod(-e for e in E))
    assert h > 0
    Q = sp.Poly(sp.expand(sp.prod(x-e for e in E)+I*h), x)
    assert all(t.is_real for t in Q.all_coeffs())
    nodes = [t for e in E for t in [e,e.conjugate()]]
    total, moment, mixed, hol = 0, 0, 0, 0
    for J in combinations(range(2*n),n):
        left = [nodes[k] for k in J]
        right = [v for k,v in enumerate(nodes) if k not in J]
        W = vandermonde(left)*vandermonde(right)
        L = sum(left)
        total += W
        moment += W*L
        mixed += W*square(L)
        hol += W*L**2
    total = simp(total)
    assert total == 2**n*square(vandermonde(E))
    assert simp(moment/total-sum(E)) == 0
    assert simp(hol/total-sum(E)**2) == 0
    V = simp(mixed/total-square(sum(E)))
    b = sum(simp(I*h*e.conjugate()/Q.diff().eval(e)) for e in E)
    assert V == sp.re(b)
    inverse_test(Q,h,E)
    return sp.binomial(2*n,n)


def positive(U):
    D = len(U)
    assert all(sp.im(u)>0 for u in U)
    F = sp.Poly(sp.expand(sp.prod(x-u for u in U)),x)
    Fc = sp.Poly(sp.expand(sp.prod(x-u.conjugate() for u in U)),x)
    G = F*Fc
    Y = [sp.im(u) for u in U]
    r = [sp.sqrt(square(simp(Fc.eval(u)/F.diff().eval(u)))) for u in U]
    # Solve the complex linear system for the real phase polynomial H.
    # Cauchy is the unscaled Cauchy matrix, not the skew matrix of §3.
    Cauchy = sp.Matrix(D,D,lambda i,j:simp(I/(U[i]-U[j].conjugate())))
    w = ((Cauchy+sp.diag(*[1/t for t in r])).inv()*sp.ones(D,1)).applyfunc(simp)
    d = [simp(2*square(w[i])/r[i]) for i in range(D)]
    H = Fc.as_expr()-I*sum(w[j]*sp.div(Fc.as_expr(), x-u.conjugate(),x)[0]
                            for j,u in enumerate(U))
    H = sp.Poly(simp(H),x)
    assert all(a.is_real for a in H.all_coeffs())
    for i,u in enumerate(U):
        assert simp(2*H.eval(u)**2/G.diff().eval(u)-I*d[i]) == 0
    Z, mean, var = 0,0,0
    for s in product([-1,1],repeat=D):
        T = [u if t==1 else u.conjugate() for t,u in zip(s,U)]
        W = sp.sqrt(square(vandermonde(T)))
        L = sum(t*y for t,y in zip(s,Y))
        Z += W
        mean += W*L
        var += W*L**2
    assert simp(mean) == 0
    assert simp(var/Z-sum(t*y for t,y in zip(d,Y))) == 0
    return 2**D


if __name__ == "__main__":
    E1 = [(1+3*I)/8, (-9-3*I)/8]
    E2 = [1+I,-1+I,-2*I]
    E3 = [1-2*I,-1+2*I,2+I,-2-I]
    print(sum(signed(E) for E in (E1,E2,E3)), "terms of signed sums.")
    upper = [[z if sp.im(z)>0 else z.conjugate() for z in E1]]
    for D in range(1,7):
        upper.append([j*I for j in range(1,D+1)])
        upper.append([simp((1+j*I)/(1-j*I)) for j in range(1,D+1)])
    print(sum(positive(U) for U in upper), "terms of positive sums.")
