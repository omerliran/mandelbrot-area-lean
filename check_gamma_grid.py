"""Exact tests of the GammaGrid formulas. No floating point or area estimation.

The opposite-spin Gamma identity is reduced using integer recurrence. The
matrix path tests keep the beta factors formal. All arithmetic is rational.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def positive(x):
    return max(0, x)


def rising(x, n):
    if n < 0:
        return 1 / rising(x + n, -n)
    return prod((x + j for j in range(n)), start=Q(1))


def binomial_gaussian(a, b, m, k):
    """Finite sum after integrating a centered Gaussian with opposite spins."""
    return sum((-1)**j * comb(m, j) * comb(k, j) * factorial(j) *
               rising(1 - a - b, -j) for j in range(min(m, k) + 1))


def test_beta():
    for n in (5, 13, 24, 51):
        h = Q(1, n + 2)
        for m, k in product(range(10), repeat=2):
            a, b = h - Q(m, 2), h - Q(k, 2)
            # Factor out Gamma(1-a-b) Gamma(a) Gamma(b)
            # / (Gamma(1-a) Gamma(1-b) Gamma(a+b)).
            prefactor = rising(b, k) * rising(a, m) / rising(a + b, m + k)
            expected = (rising(a, m) * rising(1 - a - b, -k) /
                        (rising(1 - b, -k) * rising(a + b, m)))
            assert prefactor * binomial_gaussian(a, b, m, k) == expected
    print("opposite-spin beta recurrence OK")


def density_integral(d, y):
    count = 2 * d
    return sum((-1)**j * comb(count, j) * positive(y + d - j)**count
               for j in range(count + 1)) / factorial(count)


def density(d, y):
    count = 2 * d
    return sum((-1)**j * comb(count, j) * positive(y + d - j)**(count - 1)
               for j in range(count + 1)) / factorial(count - 1)


def test_spline():
    for d in range(1, 7):
        assert density_integral(d, Q(d)) == 1
        for j in range(-9 * d - 1, 9 * d + 2):
            y = Q(j, 9)
            s = density(d, y)
            assert s == density(d, -y) and (s > 0) == (abs(y) < d)
            if d > 1:
                # Convolve the previous step with one more triangular density.
                # Its derivative is the difference of two adjacent unit intervals.
                assert s == sum(
                    (-1)**u * comb(2, u) * comb(2 * d - 2, v) * (-1)**v *
                    positive(y + d - u - v)**(2 * d - 1)
                    for u in range(3) for v in range(2 * d - 1)
                ) / factorial(2 * d - 1)
    print("radial splines OK")


def test_copies():
    base = Q(7, 3)  # exp(L)
    for n in range(1, 6):
        seen = set()
        for w in product(range(-2, 3), repeat=n):
            m = tuple(w[j] - 2 * positive(w[j - 1] if j else 0) for j in range(n))
            assert m not in seen
            seen.add(m)
            y = z = Q(1)
            for j, (u, v) in enumerate(zip(w, m, strict=True)):
                c = Q(7 + j, 4 + j)
                y = 1 + c * base**v * y**2
                z = base**(-positive(u)) + c * base**(-positive(-u)) * z**2
                assert y == base**positive(u) * z
            assert base**sum(m) / y**2 == base**(-sum(map(abs, w))) / z**2
    print("reindexed positive copies OK")


def test_frequencies():
    for n in range(2, 6):
        grid = tuple(product(range(-1, 2), repeat=2))
        stop = (0, 0)

        def shift(u, v):
            return 2 * v[0] - u[0], 2 * v[1] - u[1]

        # Use indeterminates for beta factors. The code below represents
        # each product of them by a tuple of factors, in the order used.
        layer = Counter({(stop, 0, 0, ()): 1})
        for _ in range(n):
            new = Counter()
            for (v, k, l, path), count in layer.items():
                for u in grid:
                    new[u, k + u[0], l + u[1], ((u, shift(u, v)),) + path] += count
            layer = new
        predicted = Counter()
        for (_, k, l, path), count in layer.items():
            if k == l == 0:
                predicted[path] += count

        direct = Counter()
        for words in product(grid, repeat=n):
            if any(map(sum, zip(*words, strict=True))):
                continue
            nodes = words + (stop,)
            factors = tuple((u, shift(u, v))
                            for u, v in zip(words, nodes[1:], strict=True))
            direct[factors] += 1
            # The two linear constraints from GammaGrid §6.
            for i in (0, 1):
                a = [2 * words[0][i]] + [b[i] for _, b in factors]
                assert sum(a) == sum((1 << j) * x for j, x in enumerate(a)) == 0
        assert predicted == direct
        print("matrix coefficient length", n, "paths", sum(direct.values()), "OK")


if __name__ == "__main__":
    test_beta()
    test_spline()
    test_copies()
    test_frequencies()
