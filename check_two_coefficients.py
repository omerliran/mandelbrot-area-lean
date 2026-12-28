"""Exact coefficient extraction in TwoCoefficients.md. Requires python-flint."""
from flint import fmpz_mat, fmpz_mpoly_ctx, fmpz_poly, fmpq_poly
from math import comb

ctx = fmpz_mpoly_ctx.get(("z", "w", "t", "u"))
z, w, t, u = ctx.gens()


def orbit(x, m):
    p = x
    for _ in range(m):
        p = p*p + x
    return p


def resultant_slice(m):
    D = 2**m
    N, T, K = D**2, D**3, m*D**2
    B, q = 2*N+1, N-D
    pz, pw = orbit(z, m)-T, orbit(w, m)-T
    dp = pz.derivative(0)

    def even_chebyshev(x2):
        # C_{2j}(x) follows the same recurrence with radius 9.
        y = x2-18
        a, b = 2, y
        for _ in range(1, K//2):
            a, b = b, ((b*y-81*a) % pz) % pw
        return b

    f = even_chebyshev((z+w)**2)
    g = even_chebyshev(-(z-w)**2)
    V = 2*u**B*f + (u**(B-1)+u**(B+1))*g
    p = (dp*(1+V)+t*T*w) % pz
    prod = pz.resultant(pw.resultant(p, 1), 0)
    assert prod.degrees() == (0, 0, N, (B+1)*N)
    L = fmpz_poly()
    for (i, j, k, l), coef in prod.to_dict().items():
        if l == q*B:
            L[k] = coef
    assert L.degree() <= D and L[0] > 0
    return L


def interpolate(values):
    """Polynomial from values at consecutive integers beginning at zero."""
    f = fmpq_poly()
    mult = fmpq_poly([1])
    for j in range(len(values)):
        f += values[0]*mult
        values = [b-a for a,b in zip(values, values[1:])]
        mult = mult*fmpq_poly([-j, 1])/(j+1)
    return f


def direct_slice(m):
    D, T = 2**m, 2**(3*m)
    N, K = D**2, m*D**2
    q = N-D
    p = orbit(fmpz_poly([0, 1]), m) - T
    I = fmpz_mat(N, N)
    Z = fmpz_mat(N, N)
    W = fmpz_mat(N, N)
    for k in range(N):
        I[k,k] = 1
        a,b = divmod(k, D)
        if a < D-1:
            Z[k+D,k] = 1
        else:
            for j in range(D):
                Z[j*D+b,k] = -p[j]
        if b < D-1:
            W[k+1,k] = 1
        else:
            for j in range(D):
                W[a*D+j,k] = -p[j]
    dp = fmpz_mat(N, N)
    for a in reversed(list(p.derivative())):
        dp = dp*Z+a*I

    X,Y = Z+W,Z-W
    a,b = 2*I,X
    r,s = 2*I,Y
    for _ in range(1, K):
        a,b = b,X*b-9*a
        # s_j = i^j C_j(Y/i).
        r,s = s,Y*s+9*r
    c = (-1)**(K//2)*s
    samples = []
    for h in range(D+1):
        basic = dp+h*T*W
        cts = []
        for v in range(q+1):
            direction = dp*(2*b+v*c)
            cts.append(interpolate([(basic+j*direction).det()
                                    for j in range(N+1)])[q])
        f = interpolate(cts)
        samples.append(sum(f[2*j]*comb(2*j, j) for j in range(q//2+1)))
    return interpolate(samples)


if __name__ == "__main__":
    for m in (1, 2):
        L = resultant_slice(m)
        assert direct_slice(m) == L
        print("resultant and matrix agree on exact coefficient for D =", 2**m, "degree", L.degree(), flush=True)
