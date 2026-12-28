"""Check both complete polynomial traces by exact integer elimination.

Requires python-flint. This checks small polynomial examples only.
"""
from flint import fmpz_poly, fmpz_mpoly_ctx
from math import factorial
import argparse

x = fmpz_poly([0, 1])
X, Y = fmpz_mpoly_ctx.get(("X", "Y")).gens()


def readout(U, J, L):
    return U**2 - U*J*L - (J*L)**2 + 25*(J-L)**2


def substitute(f, arg):
    v = 0
    for a in reversed(list(f)):
        v = v*arg + a
    return v


def exact_quotient(f, g):
    q, r = divmod(f, g)
    assert not r
    return q


def cycle_data(m, A, T):
    z = x - A
    p = z
    for _ in range(m):
        p = p**2 + z
    G = x*z*p**5
    r = G.degree()
    Z = G - T*x
    h = sum((G**i)*(a*T**(r-i)) for i, a in enumerate(G)) - x*T**(r+1)
    H = exact_quotient(h, Z)
    assert Z.leading_coefficient() == H.leading_coefficient() == 1
    assert H.degree() == r*(r-1)
    return G, Z, H


def fixed_ordered(Z, YZ, u):
    P = YZ.resultant(readout(u, X, Y), 1)
    q = fmpz_poly()
    for (k, j), a in P.to_dict().items():
        assert j == 0
        q[k] = a
    diag = readout(u, x, x)
    f = Z.resultant(q)
    g = Z.resultant(diag)
    assert g != 0 and f % g == 0
    return f // g


def cycle_ordered(G, H, T, u):
    q = (T*u)**2 - u*x*G*T - (x*G)**2 + 25*(T*x-G)**2
    f = H.resultant(q)
    g = T**(2*H.degree())
    assert f % g == 0
    return f // g


def from_values(values):
    # Integer polynomial sampled at the positive integers 1, ..., n+1.
    f, prod = fmpz_poly(), fmpz_poly([1])
    for k in range(len(values)):
        fac = factorial(k)
        assert values[0] % fac == 0
        f += prod*(values[0]//fac)
        prod *= x - (k+1)
        values = [b-a for a, b in zip(values, values[1:])]
    g = f.sqrt()
    if g.leading_coefficient() < 0:
        g = -g
    assert g**2 == f and g.leading_coefficient() == 1
    return g


def changes(p):
    signs = [int(a > 0) for a in p if a]
    return sum(i != j for i, j in zip(signs, signs[1:]))


def scale(p, n):
    return fmpz_poly([a << (i*n) for i, a in enumerate(p)])


def positive_count(p):
    # Certify an outer bound, then bisect the unit interval.
    q = scale(p, 15)
    t = x+1
    assert q(1) and changes(q(t)) == 0
    total = 0
    work = [q]
    while work:
        f = work.pop()
        # Reverse f, then shift by one. This implements x=1/(1+u).
        n = changes(fmpz_poly(list(f)[::-1])(t))
        if n <= 1:
            total += n
            continue
        left = fmpz_poly([a << (f.degree()-i) for i, a in enumerate(f)])
        right = left(t)
        total += int(right[0] == 0)
        work.extend([left, right])
    return total


def first_difference(G, T):
    # Compute (6) with the trace in Z[X]/G(X).
    r = G.degree()
    h0, h1 = fmpz_poly([2]), x
    for _ in range(2, r):
        h0, h1 = h1, x*h1+(x*x-25)*h0
    tr = (h1*G.derivative() % G)[r-1]
    return T*(tr-T*h1[r-1])


def real_count(p):
    assert p.gcd(p.derivative()).degree() == 0
    return (int(p[0] == 0) + positive_count(p)
            + positive_count(p(fmpz_poly([0, -1]))))


def check(m, A, T):
    G, Z, H = cycle_data(m, A, T)
    YZ = substitute(Z, Y)
    r, N = Z.degree(), H.degree()
    us = range(1, 2*N+2)
    C = from_values([cycle_ordered(G, H, T, u) for u in us])
    B = from_values([fixed_ordered(Z, YZ, u) for u in us])
    assert C.degree() == B.degree() == N
    assert (C-B).degree() == N-(r-1)
    assert (C-B).leading_coefficient() == first_difference(G, T)
    assert first_difference(G, T) % 5 != 0
    assert C.gcd(B).degree() == 0
    assert real_count(B) == real_count(C) == r-2
    print("m", m, "A", A, "T", T, "degree", N,
          "real per list", r-2, "matching leading coefficients", N-(C-B).degree(),
          flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true",
                        help="also check degree 462 (may take several minutes)")
    args = parser.parse_args()
    check(1, 80, 16)
    if args.extended:
        check(2, 80, 256)
