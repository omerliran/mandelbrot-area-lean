"""Exact checks of the finite identities in CyclicRoots.md.

Requires python-flint and sympy. No evaluation of the limiting area.
"""
from flint import fmpz_poly, fmpz_mat
from sympy import Poly, symbols, resultant, prod


def real_products():
    x, y = symbols("x y")
    orbit = x
    for m in range(1, 5):
        orbit = orbit**2 + x
        D = 2**m
        P = Poly(orbit + 3, x)
        assert P.nth(D - 1) == D // 2
        assert P.count_roots() == 0
        reciprocal = sum(P.nth(j) * y**j * x**(D-j) for j in range(D+1))
        pairs = Poly(resultant(P.as_expr(), reciprocal, x), y)
        squares = Poly(resultant(P.as_expr(), y - x**2, x), y)
        U2 = pairs.exquo(squares)
        factors = U2.sqf_list()
        assert factors[0] == 1 and all(e % 2 == 0 for f, e in factors[1])
        U = prod(f**(e // 2) for f, e in factors[1])
        assert U.degree() == D * (D-1) // 2 and U**2 == U2
        intervals = U.intervals()
        assert sum(e for _, e in intervals) == D // 2
        assert U.nth(0) and all(lo >= 0 for (lo, hi), _ in intervals)
        print("pair product at target -3, degree", D, "OK")


def grouped(D):
    # Work in Z[eta]/(eta^D+1) on synthetic real Fourier modes.
    d = D // 2
    I = range(-1, D-1)
    eta = fmpz_poly([0, 1])
    modulus = eta**D + 1
    powers = [(eta**k) % modulus for k in range(2*D)]
    def e(j):
        return powers[j % (2*D)]
    def root(j):
        return sum(B[n] * e(-n*(2*j+1)) for n in I)
    def h(k):
        return sum(B[n]**2 * e(-4*k*n) for n in I)
    def multiply(terms):
        out = fmpz_poly([1])
        for term in terms:
            out = out * term % modulus
        return out
    B = {n: (7*n + 3) % 13 - 6 for n in I}
    B[-1] = 1
    X = [root(i) for i in range(D)]
    assert sum(X[j]*e(-2*j-1) for j in range(D)) % modulus == D
    for k in range(d):
        J = sum(X[(j+2*k) % D]*X[-1-j] for j in range(D)) % modulus
        assert J == D*h(k)
    # Check (7) at w=1/b after clearing b from each difference.
    for b in (2, 3):
        bhw = sum(B[n]**2 * b**(n+1) for n in I)
        left = multiply(bhw - b*h(k) for k in range(d))
        def C(k):
            return sum(e(-4*k*j) * sum(B[n]**2 * b**(n+1-j)
                       for n in range(j, D-1)) for j in range(1, D-1))
        right = (1 - b**d)*multiply(1-C(k) for k in range(d))
        assert left == right
        matrix = [[(bhw if i == j else 0) -
                   b*sum(B[n]**2 for n in I if (i-j+n) % d == 0)
                   for j in range(d)] for i in range(d)]
        assert left == fmpz_mat(matrix).det()
    print("grouping, secant product, determinant for D =", D, "OK")


if __name__ == "__main__":
    real_products()
    for degree in (4, 8, 16, 32, 64):
        grouped(degree)
