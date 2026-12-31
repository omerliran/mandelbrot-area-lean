"""Rational checks for Fresnel.md, OppositePhase.md and RootEnergy.md.

No quadrature or area estimates. The gamma cancellations leave simple fractions.
Run with python3 check_fresnel.py. Coefficient lists start at the constant term.
"""
from fractions import Fraction as Q
from math import comb, factorial


def multiply(a, b):
    p = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i + j] += x * y
    return p


def derivative(p):
    return [j * p[j] for j in range(1, len(p))]


def exterior_power(p, power, order):
    """Series of (t^d P(1/t))^power, using logarithmic differentiation."""
    assert p[-1] == 1
    terms = [Q(1)]
    for k in range(1, order + 1):
        terms.append(sum(((power + 1) * j - k) * p[-1 - j] * terms[k - j]
                         for j in range(1, min(k, len(p) - 1) + 1)) / k)
    return terms


def check_phase(p, depth):
    d = len(p) - 1
    n = d - 1
    dp = derivative(p)
    recip = exterior_power([Q(v, d) for v in dp], Q(-1), n - 1)
    # B is the residue pairing, A its proposed inverse.
    def b(i, j):
        k = i + j - n + 1
        return recip[k] / d if k >= 0 else 0

    def a(i, j):
        k = i + j + 2
        return k * p[k] if k <= d else 0

    for i in range(n):
        for j in range(n):
            assert sum(a(i, k) * b(k, j) for k in range(n)) == (i == j)
    # c(i,m) is [z^(-1)] z^i P(z)^(m/d).
    cols = {m: exterior_power(p, Q(m, d), m + 2 * d + 1)
            for m in range(-2 * d, d * (depth + 2) + 1)}

    def c(i, m):
        return cols[m][m + i + 1] if m + i + 1 >= 0 else 0

    for i in range(n):
        for m in range(-n, d * (depth + 1) + 1):
            if m % d == 0:
                assert c(i, m) == 0
                continue
            # Equations for the derivative and integration by parts.
            assert sum(t * c(i + j, m) for j, t in enumerate(p)) == c(i, m + d)
            assert i * c(i - 1, m) == -Q(m, d) * sum(
                t * c(i + j, m - d) for j, t in enumerate(dp))

    for i in range(n):
        for j in range(n):
            assert Q(1, d) * sum(c(i, m) * c(j, -d - m)
                                 for m in range(-i - 1, j + 2 - d)) == b(i, j)
            for h in range(depth + 1):
                terms = [(m, c(i, m) * c(j, h * d - m))
                         for m in range(-i - 1, h * d + j + 2) if m % d]
                for k in range(h + 1):
                    assert sum(x / (d * k - m) for m, x in terms) == 0

    if p == [0, -1, 1]:
        # H(v) = v^(-1/2) exp(-v/4) / sqrt(pi).
        for k in range(depth + 2):
            gamma = Q(factorial(2 * k), 4 ** k * factorial(k))
            assert c(0, 2 * k - 1) / gamma == Q((-1) ** k, 4 ** k * factorial(k))
    print("Degree", d, "passes through complementary order", depth)


def check_kernel():
    # Each pair stands for (a log r^2 + b) (r^2)^s.
    def lap(s, a, b):
        return 4*s*s*a, 4*(s*s*b + 2*s*a)

    assert lap(1, Q(1, 4), 0) == (1, 2)
    for s in (Q(9, 8), Q(3, 2), 2, 3, 7):
        assert lap(s - 1, *lap(s, 0, 1)) == (0, 16*s**2*(s - 1)**2)
    assert 4 - Q(4, 9) - Q(16, 225) == Q(784, 225)

    points = [(1, 2, 1), (3, -1, 1), (-2, 3, -1), (6, -2, -1)]
    assert sum(t for _, _, t in points) == 0
    assert sum(x*t for x, _, t in points) == sum(y*t for _, y, t in points) == 0

    def energy(k):
        return sum(t*u*((x-X)**2 + (y-Y)**2)**k
                   for x, y, t in points for X, Y, u in points)
    assert energy(1) == 0
    rr = sum(t*(x*x+y*y) for x, y, t in points)
    re = sum(t*(x*x-y*y) for x, y, t in points)
    im = sum(t*2*x*y for x, y, t in points)
    assert energy(2) == 4*rr**2 + 2*(re**2 + im**2)


def main():
    check_kernel()
    p = [0, -1, 1]
    for _ in range(4):
        check_phase(p, 4)
        p = multiply(p, p)
        p[1] -= 1
    for d in (3, 5, 7, 9):
        p = [(-2)**(d-j) * comb(d, j) for j in range(d+1)]
        p[0] += 3
        check_phase(p, 3)
        p[1] += 2
        check_phase(p, 3)
    print("All rational checks passed.")


if __name__ == "__main__":
    main()
