"""Exact rational tests of the dyadic Gaussian formula. Requires SymPy."""
from math import factorial
from sympy import Rational as frac, Matrix, eye, zeros, diag, prod, Poly, symbols


def recursion(m, r, w, eta):
    # Scale the time-t coordinate by sqrt(w_t). The new noise variance
    # is w_t, and the subdiagonal and last row contain only zeros and ones.
    k = len(w) - 1
    I = eye(k)
    V = zeros(1, k).col_join(I)
    J = I.col_join(zeros(1, k))
    B, e = V[:k, :], V[k:, :]
    W = diag(*w[:-1])
    P = W.inv()
    H, C, S, z = I/r, zeros(k), zeros(k), 1
    for n in range(m):
        A = (P + S).inv()
        R = A*P*B
        K = e.T*e/w[-1] + B.T*(P - P*A*P)*B
        U = (I + C*K).inv()
        z = z**2 * (I + W*S).det() * (I + C*K).det()
        H, C, S = (
            I/r**(2**(n+1)) + H*R*U*H,
            C + H*(A + R*U*C*R.T)*H.T,
            S + H.T*K*U*H)
    # The unconditioned sum in Sec. 5 after the same time scaling.
    bit, bare = B, W
    for n in range(m):
        bare = bare + bit*bare*bit.T/r**(2**(n+1))
        bit = bit**2 + B
    assert (W + B*C*B.T - bare).rank() < 2**m
    Q = diag(*w) + V*C*V.T
    G = J - V*H/eta
    R0 = J.T*Q.inv()*J
    T0 = S + H.T*V.T*Q.inv()*V*H
    U0 = J.T*Q.inv()*V*H
    site = S/eta**2 + G.T*Q.inv()*G
    assert site == R0 + T0/eta**2 - (U0+U0.T)/eta
    assert (R0 - bare.inv()).rank() <= 2**m
    return (z * Q.det() * site.det() / w[-1]
            * (eta**2 * r**(2*2**m))**k * w[-1]**(2**m))


def direct(m, r, w, eta):
    D = 2**m
    c = symbols('c')
    orbit, Z = [], c
    for i in range(m):
        orbit.append(Z)
        Z = Z**2 + c
    F = Poly(Z - r**D * eta, c)

    def column(z):
        p = Poly(z, c).rem(F)
        return Matrix([p.nth(i) for i in range(D)])

    basis = [prod(z for i, z in enumerate(orbit) if (j >> i) & 1)
             / r**j for j in range(D)]
    change = Matrix.hstack(*(column(f) for f in basis))
    Y = change.inv()*Matrix.hstack(*(column(c*f) for f in basis))
    L = zeros(D)
    for i in range(D):
        for h in range(m+1):
            d = 2**h
            if i % d == 0:
                L[i, (i+d) % D] += r**(-d)
    L[:, 0] = L[:, 0]/eta
    assert L*Y == eye(D)
    return sum((v*Y**j*(Y.T)**j for j, v in enumerate(w)), zeros(D)).det()


if __name__ == "__main__":
    count = 0
    for m in range(5):
        for r in (frac(1), frac(7, 5)):
            for k in (1, 2, 3, 5):
                weights = [frac(k, 16)**j / factorial(j) for j in range(k+1)]
                for eta in (frac(1), frac(-1), frac(3, 2)):
                    test = recursion(m, r, weights, eta)
                    assert direct(m, r, weights, eta) == test
                    count += 1
    print(count, "exact determinant, twist, rank and inverse tests passed")
