"""Exact checks of the dynamical and parameter Grunsky blocks.

Use Python 3 with python-flint. The Grunsky block and its parameter derivative
are computed from the exterior square-root recurrence, without critical roots.
"""
from math import factorial
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat as Mat


def grunsky(c, d):
    # Series G=x*psi(1/x) satisfies G^2=G(x^2)-c*x^2.
    p, q = [Q(1)], [Q(0)]
    for k in range(1, 2*d):
        a = p[k//2] if k % 2 == 0 else Q(0)
        b = q[k//2] if k % 2 == 0 else Q(0)
        p.append((a - (k == 2)*c - sum(p[j]*p[k-j] for j in range(1, k)))/2)
        q.append((b - int(k == 2) - 2*sum(p[j]*q[k-j] for j in range(1, k)))/2)

    return blocks(p, q, d)


def blocks(p, q, d):
    # -log((psi(v)-psi(w))/(v-w)) = -log(1-U).
    # U_ij = [x^(i+j)] G. Differentiate in 1/v and then in c.
    g, h = [dict() for _ in range(2)]
    for i in range(1, d):
        for j in range(1, d):
            a, b = p[i+j]*i, q[i+j]*i
            for r in range(1, i):
                for s in range(1, j):
                    k = i + j - r - s
                    a += r*g[r,s]*p[k]
                    b += r*(g[r,s]*q[k] + h[r,s]*p[k])
            g[i,j], h[i,j] = a/i, b/i
    ix = range(1, d)
    assert all(g[i,j] == g[j,i] and h[i,j] == h[j,i] for i in ix for j in ix)
    diagonal(p, g, d)
    A = Mat([[-(i+j)*g[i,j] for j in ix] for i in ix])
    B = Mat([[-2*h[i,j] for j in ix] for i in ix])
    r = [Q(1)]
    for i in range(1, d):
        r.append(-sum(p[j]*r[i-j] for j in range(1, i+1)))
    return A, B, Mat([[r[i-1]] for i in ix])


def pencil(m, c):
    d = 2**m
    D = d//2
    ix = range(1, d)
    I = Mat([[int(i == j) for j in ix] for i in ix])
    J = Mat([[int(i + j == d) for j in ix] for i in ix])
    A, B, u = grunsky(c, d)
    X, Y = J*A, D*J*B
    assert X*Y == Y*X
    P, H, product = [c], [Q(1)], Q(1)
    for j in range(m-1):
        product *= 2*P[-1]
        H.append(1 + 2*P[-1]*H[-1])
        P.append(c + P[-1]**2)
    assert X*(J*u) == P[-1]*(J*u)
    assert Y*(J*u) == H[-1]*(J*u)
    assert (u.transpose()*J*u)[0,0] == product/D
    assert J.det() == (-1)**((d-1)*(d-2)//2)
    if m > 1:
        jx = range(1, D)
        QD = Mat([[int(i+j == D) for j in jx] for i in jx])
        AD, BD, _ = grunsky(c, D)
        VD = Mat([[j*AD[i-1,j-1]/(i+j) for j in jx] for i in jx])
        K = QD*VD
        E = Mat([[int(i==j) if j<=D else K[i-1, j-D-1] for j in ix] for i in jx])
        assert A == c*J + E.transpose()*AD*E
        assert B == Q(1,D)*J + E.transpose()*BD*E
        assert E*J*E.transpose() == QD*AD*QD
        XD, YD = QD*AD, (D//2)*QD*BD
        assert E*X == XD*XD*E + c*E
        assert E*Y == 2*XD*YD*E + E
    for x, y, z in [(0,0,1), (-2,0,1), (0,1,0), (3,-2,5)]:
        target = Q(1)
        for j in range(m):
            target = target**2 * (x + y*P[j] + z*H[j])
        assert (x*I + y*X + z*Y).det() == target
    tau = Q(13, 7)
    target = H[-1] - tau*product/D
    for j in range(m-1):
        target *= H[j]**(2**(m-1-j))
    assert (Y - tau*J*u*u.transpose()).det() == target
    return X, Y



def diagonal(p, g, d):
    # Coefficients in x=1/v, Taylor polynomials in t through order eight.
    # Test the centered moment identity before the limit. Integrating
    # psi'(exp(s*t)*v)*exp(s*t) over [-1/2,1/2] multiplies the series
    # of the derivative by the corresponding exponential averages.
    def average(k):
        return Poly([Q(k**r, 2**r * factorial(r+1)) if r % 2 == 0 else Q(0)
                     for r in range(9)])

    def cut(poly):
        return Poly([poly[r] for r in range(9)])

    f, log = [average(1)], [Poly([])]
    for k in range(1, d+1):
        f.append(p[k] * (1-k) * average(1-k))
        # Extract log of the ratio of integrals via x*d/dx.
        rhs = k*f[k] - sum((r*log[r]*f[k-r] for r in range(1, k)), Poly([]))
        moment = Poly([-sum((g[i,k-i]*Q((k-2*i)**r, 2**r * factorial(r))
                             for i in range(1,k)), Q(0)) for r in range(9)])
        assert cut(k*f[0]*moment) == cut(rhs)
        log.append(moment)


def parameter(m):
    d, D = 2**m, 2**(m-1)
    # p=x*Psi(1/x) is uniquely determined through degree 2*d-2
    # by x^d P_m(Psi(1/x)) = 1+O(x^(2*d-1)).
    p = [Q(1)] + [Q(0)]*(2*d-1)
    orbit = [[Q(1)] for _ in range(m+1)]
    for k in range(1, 2*d-1):
        orbit[0].append(Q(0))
        for j in range(1,m+1):
            prev = orbit[j-1]
            value = sum(prev[i]*prev[k-i] for i in range(k+1))
            if k >= 2**j-1:
                value += p[k-(2**j-1)]
            orbit[j].append(value)
        p[k] = -orbit[m][k]/d
        for j in range(m+1):
            orbit[j][k] += p[k] * 2**j
        assert orbit[m][-1] == 0
    A, _, _ = blocks(p, [Q(0)]*len(p), d)
    ix = range(1,d)
    Z = Mat([[p[j-i+1] if j >= i-1 else 0 for j in ix] for i in ix])
    I = Mat([[int(i == j) for j in ix] for i in ix])
    J = Mat([[int(i+j == d) for j in ix] for i in ix])
    L = Mat([[i*int(i == j) for j in ix] for i in ix])
    U = Mat([[int(i == 1 and j == d-1) for j in ix] for i in ix])
    R, H = Z, I
    for _ in range(m):
        H = 2*R*H + I
        R = R*R + Z
    assert H == 0*I
    assert R == J*A
    if m == 1:
        return
    jx = range(1,D)
    AD = Mat([[A[i-1,j-1] for j in jx] for i in jx])
    K = Mat([[j*AD[D-i-1,j-1]/(D-i+j) for j in jx] for i in jx])
    E = Mat([[int(i == j) if j <= D else K[i-1,j-D-1]
              for j in ix] for i in jx])
    correction = Q(1,d)*(Z*L-L*Z) + Q(d-1,d*d)*U
    assert R == Z + J*E.transpose()*AD*E + correction
    # Exact first displacement band in ParameterBands (p=1).
    for j in range(1,d):
        b = p[j-D+1] if j >= D-1 else Q(0)
        assert 2*D*A[D-1,j-1] == (D+j)*b


if __name__ == "__main__":
    for m in range(1, 6):
        for c in [Q(0), Q(-1), Q(-1,2), Q(1,4), Q(-2), Q(5,3)]:
            pencil(m, c)
        parameter(m)
        print("Exact pencil, moment and parameter checks passed at d =", 2**m)
