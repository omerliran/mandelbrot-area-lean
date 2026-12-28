"""Exact finite checks of Directional, AllPowers, TargetJet, Layers and ShiftZero. Requires SymPy."""

from math import factorial, comb
from itertools import product

import sympy as sp

x, u, v = sp.symbols("x u v")


def check_current():
    a, b, s = sp.symbols("a b s", positive=True)
    # g_ij=1, f_ij=a/b when sqrt(lambda_i)=a, sqrt(lambda_j)=b.
    # For the reverse entry normalize f_ji=1, g_ji=a/b.
    flow = (b - a*a/b)**2/(b*b - a*a)
    assert sp.cancel(flow - (1 - a*a/(b*b))) == 0
    ci, cj = s/(s+a*a), s/(s+b*b)
    assert sp.cancel((ci-cj) * flow - s*(b-a*a/b)**2/((s+a*a)*(s+b*b))) == 0
    assert sp.cancel((ci**2-cj**2-(ci-cj)**2)/2 - (ci-cj)*cj) == 0
    assert sp.cancel((ci**2-cj**2+(ci-cj)**2)/2 - (ci-cj)*ci) == 0
    for d, j in product(range(2, 9), range(1, 6)):
        # Monomial, jth singular input x^(j-1), its derivative crosses one step.
        lam = sp.Rational(factorial(j+d-1), factorial(j-1))
        prev = 0 if j == 1 else sp.Rational(factorial(j+d-2), factorial(j-2))
        assert d**2*lam/(j+d-1) == d*(lam-prev)


def partitions(size):
    for spec in sp.utilities.iterables.partitions(size):
        yield tuple(sorted((item for item, count in spec.items() for _ in range(count)),
                           reverse=True))


def check_schur():
    z = sp.symbols("z")
    orbit = x
    for n in range(1, 4):
        orbit = sp.expand(orbit**2 + x)
        if n < 2:
            continue
        d = 2**n
        centered = sp.Poly(orbit.subs(x, x-sp.Rational(1, 2)) - u, x)
        assert centered.nth(d-1) == 0
        assert -2*centered.nth(d-2)/d == sp.Rational(1, 4)
        assert -3*centered.nth(d-3)/d == -sp.Rational(3, 4)
        reciprocal = sum(centered.nth(d-i)*z**i for i in range(d+1))
        for k in (1, 2, 3):
            N = k*d
            h = sp.series(reciprocal**(-k), z, 0, d+1).removeO().expand()

            def schur(part):
                r = len(part)
                return sp.Matrix(r, r, lambda i, j: h.coeff(z, part[i]-i+j)
                                 if part[i]-i+j >= 0 else 0).det().expand()

            def denom(part):
                return sp.prod(N+j-i for i, row in enumerate(part) for j in range(row))

            square = sum(schur(part)**2 / denom(part) for part in partitions(2))
            assert 2*square == sp.Rational(N*N, 16*(N*N-1))
            mixed = sum(schur(part).coeff(u, 1)**2 / denom(part)
                        for part in partitions(d))
            expected = k*k*sum(sp.Rational(factorial(N-l-1), factorial(N+d-l-1))
                               for l in range(d))
            assert mixed == expected


def check_remainders(p, target, t, k):
    """Finite Gaussian polynomial space, with both simple and confluent roots."""
    d = sp.degree(p, x)
    n = k*d
    size = n + 2*d + 1
    M = p - target
    metric = sp.diag(*(sp.Rational(factorial(j), t**j) for j in range(size)))
    dual = metric.inv()

    def cols(powers):
        return sp.Matrix.hstack(*[sp.Matrix([sp.expand(h).coeff(x, j)
                                            for j in range(size)]) for h in powers])

    def gram(a):
        return a.T*metric*a

    def prefix(z):
        return cols((M**z*x**j for j in range(size-d*z)))

    def projection(z):
        a = prefix(z)
        return a*gram(a).inv()*a.T*metric

    def layer(z):
        return projection(z) - projection(z+1)

    basis = prefix(1)
    W = sp.eye(size)[:, :size-d] * gram(basis).inv()*basis.T*metric
    V = layer(k-1)*W*layer(k)
    C = k*k*dual*V.T*metric*V
    h = sp.Poly((p-u)**k, x, domain=sp.QQ[u])
    remainders = [sp.rem(sp.Poly(x**j, x, domain=sp.QQ[u]), h) for j in range(size)]
    B = sp.Matrix(n, size, lambda i, j: remainders[j].nth(i))
    R, derivative = B.subs(u, target), B.diff(u).subs(u, target)
    inv = (R*dual*R.T).inv()
    assert dual*R.T*inv*derivative*projection(k) == k*V
    assert sp.trace(inv*derivative*projection(k)*dual*derivative.T) == sp.trace(C)

    def normalized(z):
        a = prefix(z)
        return gram(a).det()/metric[z*d:, z*d:].det()

    vectors = layer(k)*cols(M**k*x**j for j in range(d))
    c = k**(2*d)*t**(d*d)*sp.prod(
        sp.Rational(factorial(n-d+l), factorial(n+l)) for l in range(d))
    assert gram(k*V*vectors).det()/gram(vectors).det() == (
        c*normalized(k+1)*normalized(k-1)/normalized(k)**2)


def check_jets():
    """Actual Gaussian jets, x=1,-2, t=log(2) treated as a formal symbol."""
    t = sp.symbols("t")
    sites = [sp.Integer(1), sp.Integer(-2)]
    X = sp.diag(*sites)
    V = sp.diag(*(2/(2*a+1) for a in sites))
    B = V*V/2

    def kernel(i, j):
        l, r = i//2, j//2
        a, b = sites[i % 2], sites[j % 2]
        # Partial derivatives of exp(t*x*y) divided by l! r!.
        return 2**(a*b)*sum(t**(l+r-h)*a**(r-h)*b**(l-h)
                            / (factorial(h)*factorial(l-h)*factorial(r-h))
                            for h in range(min(l, r)+1))

    K = sp.Matrix(8, 8, kernel)
    def clean(A):
        return A.applyfunc(sp.cancel)

    def metric(j):
        p = 2*(j+1)
        return K[:p, :p].inv(method="DM")[-2:, -2:]

    def predicted_jet(j, extra):
        p = 2*(j+1)
        return clean(K[p+2*extra-2:p+2*extra, :p]*K[:p, :p].inv(method="DM")[:, -2:])

    Y, previous = [], None
    for j in range(3):
        g = metric(j)
        y = clean(t*g.inv(method="DM")*X*g)
        Y.append(y)
        S = clean(sum(Y, sp.zeros(2))/(j+1))
        assert clean(S - predicted_jet(j, 1)).is_zero_matrix
        if j < 2:
            second = sum((Y[a]*Y[b] for a in range(j+1)
                          for b in range(a, j+1)), sp.zeros(2))
            assert clean(second/(j+1)/(j+2) - predicted_jet(j, 2)).is_zero_matrix
        if j:
            # q-1=(x-1)(x+2)/2. In each local series divide off the first power.
            raw = sp.zeros(2)
            coeff = predicted_jet(j, 1)
            for i, a in enumerate(sites):
                for r in range(2):
                    raw[i, r] = (V[i, i]*coeff[i, r]
                                 - V[i, i]**2*sp.KroneckerDelta(i, r)/2)
            assert clean(previous*V - raw - (B+previous*V-V*S)).is_zero_matrix
        previous = S


def check_pencil(p, target, t, n, probes):
    """Fixed-target mixed determinants, including collisions in the second list."""
    d = sp.degree(p, x)
    size = d + n
    metric = sp.diag(*(sp.Rational(factorial(j), t**j) for j in range(size)))
    polynomial = sp.Poly(p/target-u, x)
    A = sp.Matrix(size, n, lambda i, j: polynomial.nth(i-j) if i >= j else 0)
    base = A.subs(u, 1)
    gram = base.T * metric * base
    W = sp.eye(size)[:, :n] * gram.inv() * base.T * metric
    pencil = sp.cancel((base.T * metric * A).det()/gram.det())
    assert sp.Poly(pencil, u).degree() <= n
    assert sp.cancel(pencil - (sp.eye(size) - (u-1)*W).det(method="domain-ge")) == 0

    def remainder(y):
        h = sp.Poly(p-y, x)
        remainders = [sp.rem(sp.Poly(x**j, x), h) for j in range(size)]
        return sp.Matrix(d, size, lambda i, j: remainders[j].nth(i))

    R = remainder(target)
    K = metric.inv()*R.T
    norm = (R*K).det()
    for y in probes:
        assert sp.cancel(pencil.subs(u, sp.Rational(y, target))
                         - (remainder(y)*K).det()/norm) == 0


def check_index(p, target, t, n):
    """Integer normalization and disk index against exact half-plane root counts."""
    d = int(sp.degree(p, x))
    depth = d.bit_length() - 1
    assert d == 2**depth and depth >= 2 and t % d == 0
    b = (depth - 1)*(d-int(sp.ceiling(sp.sqrt(d))))
    h = [sp.Rational(factorial(i), t**i) for i in range(d+n)]
    odd = sp.prod(factorial(i) >> (i-i.bit_count()) for i in range(d, d+n))
    poly = sp.Poly(p-target*u, x)
    B = sp.Matrix(d+n, n, lambda i, j: poly.nth(i-j) if i >= j else 0)
    mixed = B.subs(u, 1).T * sp.diag(*h) * B
    F = sp.Poly(odd*mixed.det(method="domain-ge")/sp.prod(h[d:]), u, domain="ZZ")
    assert F.degree() == n and F.eval(1) > 0
    assert F.LC() == odd*target**(2*n)*sp.prod(h[:n])/sp.prod(h[d:])
    assert (F.nth(0)-odd) % 2**(depth-1) == 0
    a = [F.nth(i) for i in range(n+1)]
    assert all(c % 2**(i*b) == 0 for i, c in enumerate(a) if i)
    reverse = sp.Poly.from_list(a, gens=u)
    assert F.resultant(reverse) % 2 == 1

    def toeplitz(c):
        return sp.Matrix(n, n, lambda i, j: c[i-j] if i >= j else 0)

    A, R = toeplitz(a), toeplitz(a[::-1])
    S = A*A.T - R*R.T
    assert all(c % 2 == 0 for c in S-sp.eye(n))
    minors = [1] + [S[:i, :i].det() for i in range(1, n+1)]
    assert all(m % 2 == 1 for m in minors)
    changes = sum(1 for l, r in zip(minors, minors[1:]) if l*r < 0)
    # The inverse Cayley map takes the left half-plane to the unit disk.
    H = sp.Poly(sum(c*(1+x)**i*(1-x)**(n-i) for i, c in enumerate(a)), x)
    assert H.degree() == n
    bound = 2 + max(abs(c) for c in H.all_coeffs())
    assert H.count_roots(-bound*(1+sp.I), bound*sp.I) == changes


if __name__ == "__main__":
    check_current()
    check_schur()
    check_remainders(x**3+2*x, 1, 3, 2)
    check_remainders(x**3-3*x, -2, 2, 2)
    check_remainders(x**4, 0, 2, 1)
    check_jets()
    check_pencil(x**2+x, 3, 2, 4, [0, 1, 3, -1])
    check_pencil((x**2+x)**2+x, 3, 3, 5, [0, 1, 3, -1])
    check_pencil((x**2+x)**2, 5, 3, 5, [0, 1, 3, -1])
    p2 = (x**2+x)**2+x
    check_index(p2, 3, 4, 5)
    check_index(p2-x**2-x, 5, 12, 4)
    check_index(p2**2+x, 3, 8, 6)
    check_index(p2**2+x-p2, 5, 8, 3)
    print("Current, Schur coefficients, target curvature, volumes, jets, pencils and disk indices passed.")
