"""Exact disk and physical-coordinate checks for CriticalMetric.md and CriticalProduct.md.

Run with Python 3 and python-flint. The examples include powers of
quadratics with R=1 and polynomial variations of disk maps. All tests
use rational arithmetic.
"""
from flint import fmpq as Q, fmpq_mat as Mat, fmpq_poly as Poly

x = Poly([0, 1])
one = x**0


def inverse(p, modulus):
    g, s, _ = p.xgcd(modulus)
    assert g == one
    return s % modulus


def residues(p, modulus):
    # Sum of finite residues of p / modulus, with monic modulus.
    assert modulus[modulus.degree()] == 1
    return (p % modulus)[modulus.degree()-1]


def matrix(n, entry):
    return Mat([[entry(i, j) for j in range(1, n+1)] for i in range(1, n+1)])


def verify(m, a, b):
    # P(z)=(z^2-a)^m, phi(v)=b*v/sqrt(1-a*v^2), b>0, a^2+b^2=1.
    # x stands for z in the physical quotient and v on the disk.
    assert a and b > 0 and a*a + b*b == 1
    d = 2*m
    n = d-1
    u, w = x*x-a, one-a*x*x
    C = x*u**(m-1)
    # P'=d*C, B=P(phi)=(u/w)^m, B'=d*b^2*C/w^(m+1).
    # The disk primitives v^i/w^m are interchanged by i -> d-i.
    J = matrix(n, lambda i,j: int(i+j == d))
    T = matrix(n, lambda i,j: residues(x**(i+j-2), C)/d)
    iw = inverse(w**(m+1), C)
    h = {i: x**(i-1)*(i+(d-i)*a*x*x) for i in range(1,d)}
    disk = matrix(n, lambda i,j: residues(h[i]*h[d-j]*iw, C)/(d*b*b))

    # Independent signed integral via Stokes and rational circle integrals.
    # The boundary integral has integrand h_i' h_j'(1/v) B/(v^2 B').
    A = u**m
    area_inv = inverse(w**(m+1), A)
    boundary_inv = inverse(w**m, x*A)
    area = matrix(n, lambda i,j: residues(h[i]*x**(d-j)*area_inv, A))
    edge = matrix(n, lambda i,j: residues(
        h[i]*x**(d-1-j)*(j*x*x+(d-j)*a)*boundary_inv, x*A)/(d*b*b))
    assert area-edge == disk

    # Jets of the pullbacks phi^(i-1)*phi' modulo the critical divisor C.
    # Expand about u=0, then impose the value at the critical point v=0.
    def pull(i):
        jet, term = Poly([]), x**(i-1)/(b*b)
        for k in range(m-1):
            jet += term
            term *= Q(i+2+2*k, 2*(k+1))*a*u/(b*b)
        return (jet+(b**i*int(i == 1)-jet(0))*(u/(-a))**(m-1)) % C

    pulled = {i: pull(i) for i in range(1,d)}
    W = matrix(n, lambda i,j: (h[j]*iw % C)[i-1]).inv() * matrix(
        n, lambda i,j: pulled[j][i-1])
    # W maps physical columns to disk primitive coefficients.
    G = W.transpose()*disk*W
    assert G == G.transpose()
    assert G == T*W.inv()*J*W
    assert G*T.inv()*G == T
    assert G.det() == Q(1,d)**n
    minors = [Q(1)] + [matrix(k, lambda i,j: G[i-1,j-1]).det() for k in range(1,d)]
    for k in range(d):
        assert minors[k] > 0
        assert minors[n-k] == Q(1,d)**(n-2*k)*minors[k]
    if m == 1:
        assert G[0,0] == Q(1,2)
    return G[0,0]


def critical_product(d):
    # N(v)=v^d+t*v with base B=v^d, F=v. Use y=|t|^2.
    from flint import fmpq_series as Series, ctx
    ctx.cap = 22
    y = Series([0, 1])
    m = d-1
    T = d-(d-2)*y
    delta = d*((T*T-4*y)/(d*d)).sqrt()
    kappa = (T+delta)/2
    # Interior critical points satisfy v^m=-t/kappa.
    # (17) divided by its value d^(-d) at t=0.
    prod = (d/kappa)**d * ((1-y)/(1-y/kappa)**2)**m
    # (1) computed independently from the simple critical values,
    # cancelling the common |t|^d of numerator and discriminant.
    direct = d**d/(m**m*kappa) * ((1-1/kappa)/(1-y/kappa))**m
    assert all(prod[j] == direct[j] for j in range(ctx.cap))
    # Mixed derivative from the rational product and the residue metric.
    phi = prod.log()
    mixed = (y*phi.derivative()).derivative()
    metric = m/((1-y)*delta)
    assert all(mixed[j] == metric[j] for j in range(ctx.cap-2))
    assert mixed[0] == Q(d-1, d)
    # Nontrivial projection test with B=v^d, F=v^j for both frequency ranges.
    for j in range(1, 3*d):
        u = max(j-d, 0)
        area = Q(j)
        projection = Q(u)
        boundary = Q((j-u)**2, d)
        tangent = Q(j*(d-j), d) if j < d else Q(0)
        assert area-projection-boundary == tangent


def mixed_map(d, order):
    # t^i conjugate(t)^j v^k with v on the unit circle.
    # B=v^d, F=v+v^2/3-v^(d+1)/5. The positive projection is nontrivial.
    def add(*terms):
        r = {}
        for term in terms:
            for a, x in term.items():
                r[a] = r.get(a, Q(0))+x
        return {a: x for a, x in r.items() if x}

    def scale(c, p):
        return {a: c*x for a, x in p.items() if x*c}

    def mul(p, q):
        r = {}
        for (i, j, k), x in p.items():
            for (l, m, n), y in q.items():
                if i+j+l+m <= order:
                    a = i+l, j+m, k+n
                    r[a] = r.get(a, Q(0)) + x*y
        return add(r)

    def star(p):
        return {(j, i, -k): x for (i, j, k), x in p.items()}

    def both(p):
        return add(p, star(p))

    def dv(p):
        return add({(i, j, k): k*x for (i, j, k), x in p.items()})

    def mean(p):
        return {(i, j): x for (i, j, k), x in p.items() if k == 0 and x}

    def log1p(p):
        r, term = {}, p
        for k in range(1, order+1):
            r = add(r, scale(Q((-1)**(k+1), k), term))
            term = mul(term, p)
        return r

    X = {(1, 0, 1-d): Q(1), (1, 0, 2-d): Q(1, 3), (1, 0, 1): Q(-1, 5)}
    L = log1p(X)
    pos = {a: x for a, x in L.items() if a[2] >= 0}
    neg = add(L, scale(-1, pos))
    A = dv(neg)
    S = add({(0, 0, 0): Q(d)}, both(A))
    log_S = log1p(scale(Q(1, d), both(A)))  # constant log(d) cancels
    log_W = log1p(scale(-1, mul(X, star(X))))
    log_T = add(log_W, scale(-1, both(L)))
    phi = scale(-1, add(mul(A, star(neg)), mul(S, log_S)))
    Xpow, rising = X, {}
    for j in range(1, order+1):
        rising = add(rising, scale((-1)**(j+1)*d, Xpow))
        Xpow = mul(Xpow, X)
    delta = add(A, rising)
    entropy = add(mul(S, add(log_S, scale(-1, log_T))), scale(-1, both(delta)))
    hol = add(scale(d, pos), mul(A, pos), scale(-1, delta))
    rhs = add(both(hol), scale(-1, mul(dv(pos), star(pos))),
              both(mul(dv(pos), log_W)), scale(-1, entropy))
    main = {}
    F = x + x**2/3 - x**(d+1)/5
    for j in range(1, order//2+1):
        fj = F**j
        main[j,j,0] = sum(Q(k, j*j)*fj[k]**2 for k in range(fj.degree()+1))
    assert mean(phi) == mean(add(rhs, main))


if __name__ == "__main__":
    for d in (2, 3, 5, 8):
        mixed_map(d, 8)
    print("Exact two-parameter coefficients passed through total degree 8")
    for d in range(2, 25):
        critical_product(d)
    print("Product, curvature and projection passed for degrees 2 through 24")
    for m in range(1, 11):
        s = verify(m, Q(3,5), Q(4,5))
        assert verify(m, Q(-3,5), Q(4,5)) == s
        t = verify(m, Q(5,13), Q(12,13))
        assert (s == t) == (m == 1)
        print("Exact residues, signed integrals, positivity and minors passed at d =", 2*m)
