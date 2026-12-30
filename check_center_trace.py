"""Exact finite checks for CenterTrace.md using Python 3 and python-flint.

All maps here are rational disk examples. No approximations to the area
of the parameter set are used.
"""
from math import prod
from flint import fmpq as Q, fmpq_mat as Mat, fmpq_poly as Poly


def identity(n):
    return Mat([[int(i == j) for j in range(n)] for i in range(n)])


def diag(values):
    n = len(values)
    return Mat([[values[j] if i == j else 0 for j in range(n)] for i in range(n)])


def trace(M):
    return sum(M[i, i] for i in range(M.nrows()))


def gram(xs, ys):
    # A pair (a,i) denotes evaluation of derivative i at real a.
    def entry(a, i, b, j):
        t = 1/(1-a*b)
        if i == j == 1:
            return (1+a*b)*t**3
        if i:
            return b*t**2
        if j:
            return a*t**2
        return t
    return Mat([[entry(a,i,b,j) for b,j in ys] for a,i in xs])


def matrices(old, new):
    D = len(old)
    old_vec = [(x,0) for x in old]
    twice = old_vec + [(x,1) for x in old]
    new_vec = [(x,0) for x in new]
    K = gram(old_vec, old_vec)
    N = gram(new_vec, new_vec)

    def overlap(test):
        G, H = gram(test, test), gram(test, new_vec)
        return G.inv()*H*N.inv()*H.transpose()

    outer, double = overlap(old_vec), overlap(twice)
    cross = prod(1-a*b for a in old for b in new)
    base = prod(1-a*b for a in old for b in old)
    full = prod(1-a*b for a in new for b in new)
    assert double.det() == base**4 * full / cross**4
    n = prod(Poly([-a,1]) for a in new)
    q = prod(Poly([1,-a]) for a in new)
    B = [n(a)/q(a) for a in old]
    Bp = [(n.derivative()(a)*q(a)-n(a)*q.derivative()(a))/q(a)**2 for a in old]
    Lp = [prod((a-b)/(1-a*b) for b in old if a != b)/(1-a*a) for a in old]
    M = Mat([[Bp[i] if i == j else (B[i]-B[j])/(a-b)
              for j,b in enumerate(old)] for i,a in enumerate(old)])
    I = identity(D)
    # Operators in the (nonorthogonal) kernel basis, J = H_L on K_L.
    J = K.inv()*diag(Lp)
    H = K.inv()*M
    Astar, A = diag(B), K.inv()*diag(B)*K
    W, Wstar = H*J, J*H
    assert J*J == I
    assert I-A*Astar == outer
    assert trace(H*H) == 2*trace(outer)-trace(double)
    assert trace(H*H) >= 0
    defect = I-outer.inv()*W*(I-Astar*A).inv()*Wstar
    assert defect.det() == double.det()/outer.det()**2
    assert 0 < defect.det() <= 1
    return trace(H*H), defect.det()


def determinant_pencil(points):
    # Independent polynomial chart f(v)=v+c*v^2 with arbitrary old points.
    # Here Q and L have roots f(points) and points, respectively.
    n = len(points)
    c = Q(1, 3)
    I = identity(n)
    def f(x):
        return x+c*x*x
    labels = [(x, 0) for x in points]
    K = gram(labels, labels)
    Ki = K.inv()
    Xt = diag([f(x) for x in points])
    X = Ki*Xt*K
    H = Ki*Mat([[1+c*(x+y) for y in points] for x in points])
    U = Ki*Mat([[(1+c*c+c*(x+y))/(1-x*y) for y in points] for x in points])
    err = K*(U-X*Xt-H*H)
    assert err == err.transpose() and err.rank() <= 1
    assert all(err[i,i] >= 0 for i in range(n))
    def kernel(z, w):
        return ((X-z*I)*(Xt-w*I)+H*H).det()
    for a in points + [Q(-1, 4), Q(3, 4)]:
        z = f(a)
        C = (X-z*I)*(Xt-z*I)
        Gt = diag([(1-a*x)*(1+c*(a+x)) for x in points])
        G = Ki*Gt*K
        v = Mat([[1/(1-a*x)] for x in points])
        P = (1-a*a)*Ki*v*v.transpose()
        h = prod((1-a*x)*(1+c*(a+x)) for x in points)
        L = prod((a-x)/(1-a*x) for x in points)
        assert C == G*(I-P)*Gt
        assert G.det() == h
        r = Q(2, 7)
        assert (C+r*I).det()/(G*Gt+r*I).det() == L*L+r*trace((Gt*G+r*I).inv()*P)
        if L == 0:
            # det(C+sI)' at zero, using det(tI-C).
            radius = (1-a*a)*(1+2*c*a)
            assert (-1)**(n-1)*C.charpoly()[1] == (h/radius)**2
    probes = [f(x) for x in points]+[Q(3)]
    S = Mat([[kernel(x, y) for y in probes] for x in probes])
    assert S == S.transpose()
    for m in range(1, n+2):
        assert Mat([[S[i,j] for j in range(m)] for i in range(m)]).det() >= 0
    # Convert from values to coefficients by ordinary interpolation.
    V = Mat([[x**k for k in range(n+1)] for x in probes]).inv()
    Kpoly = V*S*V.transpose()
    p = prod(Poly([-f(x),1]) for x in points)
    assert Kpoly[n,n] == 1 and Kpoly[n-1,n-1]-p[n-1]**2 == trace(H*H)


def run():
    # Exact parameter level P=z^2+z. Use the chart based at -1/2.
    # B=(v^2-a)/(1-a v^2), a=1/(4R). The old zero maps to sqrt(a).
    for k in (3, 5, 7, 11):
        R = Q(k*k)
        t = Q(1, 2*k)
        mass, determinant = matrices([t], [-t,t])
        assert R**2*mass == R/(1+t*t)**2
        assert determinant == 1-mass
    for d in range(1, 9):
        old = [Q(i, d+2) for i in range(d)]
        new = [Q(j, 2*d+3) for j in range(-d,d)]
        c = Q(2, 7)
        def change(data):
            return [(a-c)/(1-a*c) for a in data]
        assert matrices(old, new) == matrices(change(old), change(new))
        determinant_pencil(old)
        print("Kernel, determinant, trace and coordinate checks at sizes", d, 2*d)


if __name__ == "__main__":
    run()
