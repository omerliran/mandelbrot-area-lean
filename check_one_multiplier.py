"""Integer multiplier resultants, rational inverse series and disk tests. Python 3.10+."""

from fractions import Fraction as F
from math import comb, factorial


def mul(a, b):
    c = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def determinant(a):
    # Bareiss with exact division and row pivots.
    n = len(a)
    prev, sign = 1, 1
    for j in range(n-1):
        if not a[j][j]:
            k = next((i for i in range(j+1, n) if a[i][j]), None)
            if k is None:
                return 0
            a[j], a[k] = a[k], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                num = pivot*a[i][k] - a[i][j]*a[j][k]
                a[i][k], rem = divmod(num, prev)
                assert not rem
        prev = pivot
    return sign*a[-1][-1]


def at(c, n, u, v):
    # Direct norm of v*(f_c^n)' - u modulo f_c^n-X.
    p = [0, 1]
    for _ in range(n):
        p = mul(p, p)
        p[0] += c
    d = 2**n
    a = [v*i*p[i] for i in range(1, d+1)]
    a[0] -= u
    critical = p[0]
    p[1] -= 1
    rows = []
    for _ in range(d):
        rows.append(a)
        a = [x-a[-1]*y for x, y in zip([0]+a[:-1], p)]
    return determinant(rows), (d*v)**d * critical**n


def differences(values, steps):
    for _ in range(steps):
        values = [b-a for a,b in zip(values, values[1:])]
    return values


def leading(n, u, v):
    eta = F(u, v)
    d = 2**n
    degree = n*d//2
    scale = (d*v)**d
    pts = [at(i, n, u, v) for i in range(-degree//2, degree//2+1)]
    assert len(pts) == degree+1
    assert differences([x for x,_ in pts], degree) == [scale*factorial(degree)]
    delta = differences([x-y for x,y in pts], degree-n)
    expected = ((-1)**n * (eta-eta**2/2)/d)*scale*factorial(degree-n)
    assert delta == [expected]*(n+1)
    print(f"Exact determinant cancellation at iterate {n}, target {eta}")


def coeff_power(g, r, n):
    # g[0] = 1, extract [z^n] g^r by logarithmic differentiation.
    v = [F(1)]
    for i in range(1, n+1):
        v.append(sum(((r+1)*j-i)*g[j]*v[i-j] for j in range(1, i+1))/i)
    return v[n]


def inverse_orbit(m):
    # Independently check Lagrange by solving P_m(Psi(w)) = w^D
    # in descending coefficients at infinity.
    d = 2**(m-1)
    p = [1]
    for step in range(1, m):
        p = (mul(p, p)+[0]*(m+1))[:m+1]
        if 2**step-1 <= m:
            p[2**step-1] += 1
    g = [F(1)] + [F(0)]*m
    for j in range(1, m+1):
        err = sum(p[k]*coeff_power(g, d-k, j-k) for k in range(j+1))
        g[j] = -err/d
        if j == 1:
            assert g[j] == -F(1, 2)
        else:
            assert g[j] == -coeff_power(p, F(j-1, d), j)/(j-1)


def aliases(g, k):
    # r=1/2. Work in the group algebra of the k-th roots of unity.
    r = F(1, 2)
    eta = r**k
    h = [sum(g[i]*r**i for i in range(j, len(g), k)) for j in range(k)]
    weights = [j/(1+j*eta**2/(k*(1-eta**2))) for j in range(k)]
    estimate = sum(weights[j]*(h[j]/r**j)**2 for j in range(1, k))
    assert estimate <= sum(j*x**2 for j, x in enumerate(g))
    for d in (0, 1, 2, 3):
        # eta^d * (d/d eta)^d on the holomorphic variable only.
        series = [sum(g[i]*r**i*F(i, k)**p for i in range(j, len(g), k))
                  for j in range(k) for p in range(d+1)]
        stencil = [1]
        for s in range(d):
            stencil = mul(stencil, [-s, 1])
        left = k*sum(h[j]*stencil[p]*series[(d+1)*j+p]
                     for j in range(k) for p in range(d+1))
        right = F(0)
        for i, x in enumerate(g):
            term = k*x*r**i
            for s in range(d):
                term *= F(i, k)-s
            for j, y in enumerate(g):
                if (i-j) % k == 0:
                    right += term*y*r**j
        assert left == right
        if k >= len(g):
            if d == 1:
                assert left == sum(j*x*x*r**(2*j) for j, x in enumerate(g))
            if d == 3:
                assert left/2 == sum(j*x*x*r**(2*j)*(1-F(j, k))*(1-F(j, 2*k))
                                     for j, x in enumerate(g))


def filters():
    # Exact arithmetic in Q(sqrt(-2)).
    a, b = 1, 0
    for j in range(10):
        re = sum(comb(j, 2*s)*3**(j-2*s)*(-2)**s for s in range(j//2+1))
        assert re == a and a*a+2*b*b == 11**j
        if j < 3:
            assert 2*2**j-1-a == 0
        if j == 3:
            assert 2*2**j-1-a != 0
        a, b = 3*a-2*b, a+3*b
    assert F(2**4, 3**2+2) == F(16, 11)
    # Arbitrary nuisance coefficients, imposing the index relation.
    u, v = F(2, 3), F(1, 3)
    total, prev = 0, F(5, 7)
    start = prev
    for j in range(1, 50):
        z = F((-1)**j*(j**2+7), j+4)
        y = -2*z+prev
        total -= y*(u-v)+z*(u*u-v*v)
        assert total == (z-start)/3
        prev = z


def projected_trace(n, c):
    # Direct trace of 1/F' on Q[y]/(F(y)-y), by solving for
    # the inverse of the derivative multiplication matrix.
    d = 2**n
    p = [0, 1]
    marks = []
    for _ in range(n):
        p = mul(p, p)
        p[0] += c
        marks.append(p[0])
    a = [F(i*p[i]) for i in range(1, d+1)]
    p[1] -= 1
    mat = []
    for j in range(d):
        mat.append(a+[F(i == j) for i in range(d)])
        a = [x-a[-1]*y for x, y in zip([0]+a[:-1], p)]
    for j in range(d):
        i = next(i for i in range(j, d) if mat[i][j])
        mat[i], mat[j] = mat[j], mat[i]
        mat[j] = [x/mat[j][j] for x in mat[j]]
        for i in range(d):
            if i != j and mat[i][j] != 0:
                mat[i] = [x-mat[i][j]*y for x, y in zip(mat[i], mat[j])]
    inv = sum(mat[j][d+j] for j in range(d))
    # Compare the diagonal of the pushforward on simple poles.
    attr = [F(1, 4)] if c == F(3, 16) else []
    diag = 0
    for v in marks+attr:
        data = {v: F(1)}
        for _ in range(n):
            nxt = {}
            for y, coef in data.items():
                u = y*y+c
                nxt[u] = nxt.get(u, 0)+coef/(2*y)
                nxt[c] = nxt.get(c, 0)-coef/(2*y)
            data = nxt
        assert sum(data.values()) == 0
        assert sum(y*coef for y, coef in data.items()) == v/d
        diag += data.get(v, 0)
    assert diag == -inv+sum((2*y)**(-n) for y in attr)


if __name__ == "__main__":
    for n in range(2, 6):
        leading(n, 1, 2**96)
    for n in range(2, 18):
        inverse_orbit(n)
    for j in range(1, 19):
        aliases([F((-1)**i*(i+2), i+1) for i in range(24)], j)
        aliases([0, F(1, 2), -F(1, 4)], j)
    filters()
    for n in range(1, 5):
        for c in (F(1), F(-3), F(3, 16)):
            projected_trace(n, c)
    print("Fixed point trace and attracting correction verified")
    print("Lagrange, Fourier bound, derivative aliases and both cancellations verified")
