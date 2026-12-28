"""Check OrbitPhase (12) over Z by congruences, without choosing any roots.

Requires python-flint.  D[n] K_n is the polynomial Y[n].  Multiplying K_n
by T, a common squarefree denominator up to a power of two, gives L[n].
Modulo each center polynomial B, the residue is L[n] / T' by simplicity.
The final test multiplies through by all denominators before reducing.
"""
from math import prod
from flint import fmpz_poly as Z



def check(depth):
    one, c, zero = Z([1]), Z([0, 1]), Z([])
    P = [c]
    D = [one]
    centers = [one]
    for p in range(1, depth + 1):
        old = prod((centers[d] for d in range(1, p) if p % d == 0), start=one)
        assert P[-1] % old == zero
        centers.append(P[-1] // old)
        D.append(2 * P[-1] * D[-1])
        P.append(P[-1] ** 2 + c)
    T = prod(centers, start=one)
    assert T.gcd(T.derivative()) == one
    T = T * (2 ** depth)
    Y = [one]
    L = [T]
    for n in range(1, depth + 1):
        y = zero
        for i in range(n):
            z = D[n-i] * D[i]
            quotient, remainder = divmod(D[n], z)
            assert not remainder
            y -= Y[i] * quotient
        Y.append(y)
        scaled, remainder = divmod(T * y, D[n])
        assert not remainder and scaled.degree() < T.degree()
        L.append(scaled)
    for p in range(1, depth + 1):
        B = centers[p]
        # Coefficients of d_b B_b(t) at all exact period-p centers.
        q = [(D[p-1] // D[j]) % B for j in range(p)]
        A = P[p-1].derivative() % B
        der = T.derivative() % B
        X = [numerator % B for numerator in L]
        for n in range(1, depth + 1):
            coeff = sum((q[j] * (2 * X[n-j] - (X[n-j-p] if n-j >= p else zero))
                         for j in range(min(n+1, p))), start=zero)
            ans = A * coeff + der * (int(n == p) - int(n == 2*p))
            assert ans % B == zero, (p, n)
        print("period", p, "centers", B.degree(), "checked through depth", depth)


if __name__ == "__main__":
    check(10)
