"""Exact checks for Charges and Polynomial. Requires python-flint."""
from flint import fmpq as Q, fmpq_mat as Mat
from functools import lru_cache
from itertools import combinations, product
from math import prod


def pfaff(a):
    @lru_cache(None)
    def calc(I):
        if not I:
            return Q(1)
        return sum((-1)**(j+1)*a[I[0],I[j]]*calc(I[1:j]+I[j+1:])
                   for j in range(1,len(I)))
    return calc(tuple(range(a.nrows())))


def sectors(xs, with_source):
    """Sum all charges at arbitrary distinct decreasing disk coordinates."""
    n = len(xs)
    a = [Q(i+2, n+3) for i in range(n)]
    u = [Q(i+3, 2*i+5) if with_source else Q(1) for i in range(n)]
    total = {k: Q(0) for k in range(-n, n+1)}
    for signs in product([-1, 0, 1], repeat=n):
        val = prod(a[i]*u[i]**s for i, s in enumerate(signs) if s)
        val *= prod(Q(xs[i]-xs[j])**(signs[i]*signs[j])
                    for i, j in combinations(range(n), 2))
        total[sum(signs)] += val
    sign, c = Mat(n, n), Mat(n, n)
    for i, j in combinations(range(n), 2):
        sign[i, j], sign[j, i] = 1, -1
        w = a[i]*a[j]*(u[i]/u[j] + u[j]/u[i])/(xs[i]-xs[j])
        c[i, j], c[j, i] = w, -w
    eye = Mat(n, n)
    for i in range(n):
        eye[i, i] = 1
    inv = (eye - sign*c).inv()
    assert total[0]**2 == (eye - sign*c).det()
    t = -inv*sign
    w = inv * Mat(n, 1, [1]*n)
    for q in range(1, n+1):
        for side in (1, -1):
            v = Mat(n, q, [a[i]*u[i]**side*xs[i]**j
                           for i in range(n) for j in range(q)])
            p = v.transpose()*t*v
            if q % 2:
                b = Mat(q+1, q+1)
                y = v.transpose()*w
                for i in range(q):
                    for j in range(q):
                        b[i, j] = p[i, j]
                    b[i, q], b[q, i] = y[i, 0], -y[i, 0]
                p = b
            assert total[side*q] == total[0]*pfaff(p)
    return 3**n


def ellipse(x, y, eps, rx, ry):
    """Eighth powers in (17), including nonreal ellipse parameters."""
    n = len(x)
    y = [u*e for u, e in zip(y, eps)]

    def image(i, sign):
        return ((1+rx)*x[i]+ry*sign*y[i],
                ry*x[i]+(1-rx)*sign*y[i])

    def chord(i, j, sign):
        return (x[i]-x[j])**2+(y[i]-sign*y[j])**2

    def factor(real, imag):
        return (1-rx*real+ry*imag)**2 + (rx*imag+ry*real)**2

    def even(i, j, sign):
        a = x[i]*x[j]-sign*y[i]*y[j]
        b = y[i]*x[j]+sign*x[i]*y[j]
        return factor(a, b)*factor(a, -b)

    p, q = Q(1), Q(1)
    m = Mat(2*n, 2*n)
    for i in range(n):
        p *= even(i, i, 1)
        a, b = image(i, 1)
        for j in range(n):
            c, d = image(j, -1)
            den = (a-c)**2+(b-d)**2
            m[i, j] = m[i+n, j+n] = (a-c)/den
            m[i, j+n] = (b-d)/den
            m[i+n, j] = -m[i, j+n]
            if i == j:
                q *= den**2*even(i, i, 1)
            if i < j:
                p *= (chord(i, j, 1)/chord(i, j, -1))**4
                p *= (even(i, j, 1)/even(i, j, -1))**2
    # Eighth powers clear the last absolute values. Common (1-r) powers cancel.
    assert p == q*m.det()**2


def kernels(a):
    """Compare the inverse kernels and their Schur sums with rational exponentials."""
    n = len(a)
    e = [Q(i+3, 3*i+1) for i in range(n)]
    c = [(u+1/u)/2 for u in e]
    h = [(u-1/u)/2 for u in e]
    x = [(1-u*u)/(1+u*u) for u in a]
    s = [2*u/(1+u*u) for u in a]
    r = Mat(n, n)
    pairs = list(combinations(range(n), 2))
    for i, j in pairs:
        v = (-(1-x[i]*x[j])*c[i]*c[j] + s[i]*s[j]*h[i]*h[j])
        v /= s[i]*s[j]*(x[i]-x[j])
        r[i, j], r[j, i] = v, -v
    total = Q(0)
    for eps in product([-1, 1], repeat=n):
        ellipse(x, s, eps, Q(1, 3), Q(-2, 5))
        b = [u*v for u, v in zip(a, eps)]
        p = prod((b[i]-b[j])/(b[i]+b[j]) for i, j in pairs)
        total += p*prod(e[i]**eps[i]/(2*s[i]) for i in range(n))
    assert pfaff(r) == total
    return 2**n


if __name__ == "__main__":
    count = probes = 0
    for n in (2, 4, 6, 8):
        points = [Q(i+1, n+1-i) for i in range(n)]
        x = [(1-u*u)/(1+u*u) for u in points]
        for source in (False, True):
            count += sectors(x, source)
        probes += kernels(points)
    print("Configurations", count, "Schur terms", probes)
