"""Exact coefficient and sign checks for DerivativeArc.md.
Only rational arithmetic is used. No estimate of the area is computed.
"""
from fractions import Fraction as F
from math import comb

N = 40

def power_moments():
    # P_m(y-1/2), coefficient list in ascending order
    p = [-F(1, 2), F(1)]
    while len(p) - 1 < 2 * N:
        c = [F(0)] * (2 * len(p) - 1)
        for i, x in enumerate(p):
            for j, y in enumerate(p):
                c[i+j] += x*y
        c[0] -= F(1, 2)
        c[1] += 1
        p = c
    D = len(p) - 1
    p.reverse()
    # The first N centered moments stabilize when the next
    # update has its additive term at offset > N.
    m = [F(1)]
    for j in range(1, N+1):
        m.append(-j*p[j]/D - sum(p[j-i]*m[i] for i in range(1, j)))
    assert m[:5] == [1, 0, F(1, 4), -F(3, 4), F(9, 16)]
    return m

def addto(x, y, scalar=F(1), shift=0):
    for i in range(len(x)-shift):
        x[i+shift] += scalar*y[i]

def mul(x, y):
    a = [F(0)] * len(x)
    for i, t in enumerate(x):
        if t:
            addto(a, y, t, i)
    return a

def logder_limits():
    # h = 1/D. Store Taylor series in h through order N.
    m = power_moments()
    W = [[F(1)] + [F(0)] * N]
    A = [W[0]]
    for j in range(1, N+1):
        w = [F(0)] * (N+1)
        for l in range(1, j+1):
            addto(w, W[j-l], -m[l]/j, l-1)
        W.append(w)
        a = w[:]
        for r in range(1, j):
            for i in range(1, N+1):
                a[i] += r*a[i-1]
        A.append(a)
    c = []
    limits = []
    for j in range(N):
        q = [(j+1)*a for a in A[j+1]]
        for i in range(j):
            addto(q, mul(c[i], A[j-i]), -1)
        c.append(q)
        assert all(v == 0 for v in q[:j])
        limits.append(q[j])
    assert limits[:3] == [0, -F(1, 4), F(3, 4)]
    return limits

def certify(limits):
    # |lim D^j d_j| <= 12(j+1)10^j by polarization with
    # 5/2 < R < 27/10 and rho = 1/10, uniformly for large D.
    def tail_at(y):
        t = 10*y
        assert 0 < t < 1
        return 12*t**N*((N+1)-N*t)/(1-t)**2
    def bound(y):
        return sum(abs(limits[j])*y**j for j in range(2,N)) + tail_at(y)
    q = F(1, 10000)
    u = F(1, 200)
    y = F(1, 16)
    radius = u + q/(4*u) + bound(q/u)
    cost = radius/y + q/y**2 + bound(y)/y
    assert radius < F(11, 1000)
    assert cost < F(49, 200) < F(1, 4)
    print("Appell recurrence: radius < 11/1000, cost < 49/200")


def product(p, q):
    a = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            a[i+j] += x*y
    return a


def derivative(p):
    return [i*p[i] for i in range(1, len(p))]


def positive_on_interval(f, x, y):
    # power basis after shifting the origin to x
    p = [sum(f[i]*comb(i, j)*x**(i-j) for i in range(j, len(f)))
         for j in range(len(f))]
    if y is None:
        return all(t > 0 for t in p)
    # Bernstein coefficients on [x, y]
    d = len(p) - 1
    return all(sum(p[j]*(y-x)**j*comb(i, j)/comb(d, j)
                   for j in range(i+1)) > 0 for i in range(d+1))


def certify_ray():
    p = [0, 1]
    for _ in range(4):
        p = product(p, p)
        p[1] += 1
    assert len(p) == 17
    dp = derivative(p)
    a = product(dp, dp)
    b = product(p, derivative(dp))
    h = F(728, 729)
    f = [16*h*y - (16*h-1)*x for x, y in zip(a, b)]
    grid = [F(1, 4)] + list(map(F, [1, 4, 6, 7, 8, 9, 10, 12]))
    for x, y in zip(grid, grid[1:] + [None]):
        assert positive_on_interval(f, x, y)
    print("Real ray: positive on [1/4, infinity)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so exact checks are active")
    certify(logder_limits())
    certify_ray()
