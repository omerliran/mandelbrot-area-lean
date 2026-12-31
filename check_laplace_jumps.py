"""Exact checks for PositiveJumps, LaplaceIndependence and ShortSigns. Python 3.9+."""

from fractions import Fraction as Q
from math import comb

from check_laplace_step import inverse, mul, successor


def value(f, x):
    acc = 0
    for c in f:
        acc = acc * x + c
    return acc


def derivative(f):
    return [c * (len(f) - j - 1) for j, c in enumerate(f[:-1])]


def check_prime_degree(f, p, expected_degree):
    """Irreducibility for a primitive polynomial of prime degree via Frobenius."""
    n = len(f) - 1
    assert n == expected_degree and n in (3, 7, 31)
    inv = pow(f[0], -1, p)
    g = [(a * inv) % p for a in f]
    assert all(value(g, x) % p != 0 for x in range(p))

    def reduce_mod(a):
        a = [x % p for x in a]
        start = len(a) - n
        for j in range(start):
            lead = a[j]
            if lead:
                for k, b in enumerate(g):
                    a[j + k] = (a[j + k] - b * lead) % p
        return [0] * max(-start, 0) + a[max(start, 0):]

    x = reduce_mod([1, 0])
    z = x
    for _ in range(n):
        result = [1]
        for bit in bin(p)[2:]:
            result = reduce_mod(mul(result, result))
            if bit == "1":
                result = reduce_mod(mul(result, z))
        z = result
    assert z == x
    return reduce_mod


def check_short(h):
    # The normalized d=32 pair survives both short tests, with opposite b_28.
    g = [16 * v for v in h[5]]
    perturb = derivative(h[2])
    for i, v in enumerate(reversed(perturb)):
        g[-i - 1] -= v
    reduce_mod = check_prime_degree(derivative(g), 157, 31)
    assert reduce_mod(g)[0] == 153
    for x, sign in zip((-2, Q(-3, 2), -1, 0), (-1, 1, -1, 1)):
        assert sign * value(derivative(g), x) > 0
    q = [Q(v, 16) for v in g]
    for m in range(1, 36):
        a, b = inverse(h[5], m), inverse(q, m)
        if m == 28:
            assert a == -b == Q(-1, 256)
        elif m == 35:
            assert b - a == Q(3, 1024) and a**2 != b**2
        else:
            assert a == b


def check_growth(h, ell):
    t = 2**ell
    d = 2 * t**2
    b = -Q(comb(2 * t, t), 2 * (2 * t - 1) * (2 * t - 3) * 4**t)
    f = h[2 * ell + 1]
    assert inverse(f, d - t) == b
    q = f.copy()
    for i, a in enumerate(reversed(derivative(h[ell]))):
        q[-i - 1] += (2 * d * b / t) * a
    assert inverse(q, d - t) == -b
    assert inverse(q, d + t - 1) - inverse(f, d + t - 1) == -(t - 1) * b / t


def check_jumps(h):
    def energy(k, m):
        return m * inverse(h[k], m)**2

    def stabilized(m):
        return energy(((m + 3) // 2).bit_length(), m)

    def mass(q, level):
        # Odd q only. Use a level with q/2^level < 1 for U_q.
        terms = []
        r = 0
        while 2**r <= (q + 3) // 2:
            terms.append(energy(level + r, q * 2**r))
            r += 1
        return sum(terms)

    assert mass(1, 1) == Q(9, 64)
    assert Q(3, 2) * (mass(3, 1) - mass(3, 2)) == Q(-63, 1024)
    for q in range(1, 16, 2):
        r0 = ((q + 3) // 2).bit_length()
        for level in (1, 2, 3):
            assert energy(level + r0, q << r0) == 0
        target = sum(stabilized(q << r) for r in range(r0))
        assert mass(q, q.bit_length()) == target
        for level in range(1, 4):
            d = 2**level
            if q <= 2 * d - 3:
                assert mass(q, level) == target
            elif q == 2 * d - 1:
                diff = Q(inverse(h[level + 2], 4 * d - 2)
                         - inverse(h[level + 2], 2 * d - 1) / 2, d)
                assert mass(q, level) - target == q * (diff + Q(3, 16 * d**2))


def main():
    h = [[1, 0]]
    for _ in range(8):
        h.append(successor(h[-1]))
    check_prime_degree(derivative(h[2]), 3, 3)
    check_prime_degree(derivative(h[3]), 5, 7)
    print("Prime degree checks for levels 2 and 3 passed.")
    check_short(h)
    for ell in (2, 3):
        check_growth(h, ell)
    print("First disagreement at index 35 and the two growth checks passed.")
    check_jumps(h)
    print("The finite jump checks passed.")


if __name__ == "__main__":
    main()
