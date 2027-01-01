"""Exact finite checks for JumpModes. Requires Python 3.9 or later."""

from fractions import Fraction
from itertools import permutations
from math import prod

from check_laplace_step import inverse, successor


def valuation(x):
    """2-adic valuation of a nonzero rational."""
    def exponent(n):
        n = abs(n)
        return (n & -n).bit_length() - 1

    assert x
    return exponent(x.numerator) - exponent(x.denominator)


def cost(q):
    assert q > 0 and q % 2 == 1
    return 4 * (q + 1) - 2 * bin(q + 1).count("1")


def weight(h, q):
    terms = []
    d = 1
    while 2 * d <= q + 3:
        m = d * q
        assert m <= 2 * (len(h) - 1) - 3
        terms.append(m * inverse(h, m) ** 2)
        d *= 2
    assert valuation(terms[0]) == -cost(q)
    assert all(valuation(x) > -cost(q) for x in terms[1:] if x)
    u = sum(terms, Fraction(0))
    assert valuation(u) == -cost(q) and u.denominator == 2 ** cost(q)
    return u


def check_minor(a, b, data=None):
    n = len(a)
    assert n == len(b)
    identity = tuple(range(n))
    scores = {}
    determinant = 0
    for perm in permutations(identity):
        labels = [a[i] * b[k] for i, k in enumerate(perm)]
        scores[perm] = sum(map(cost, labels))
        if data is not None:
            inversions = sum(x > y for i, x in enumerate(perm) for y in perm[i + 1:])
            determinant += (-1) ** inversions * prod(data[q] for q in labels)
    assert all(s < scores[identity] for p, s in scores.items() if p != identity)
    if data is not None:
        assert valuation(determinant) == -scores[identity]


def main():
    h = [1, 0]
    for _ in range(6):
        h = successor(h)
    data = {q: weight(h, q) for q in range(1, 16, 2)}
    assert data[1] == Fraction(9, 64)
    for p, r in ((3, 3), (3, 5), (5, 3)):
        check_minor([1, p], [1, r], data)
    for p, r in ((3, 3), (3, 5), (5, 7), (7, 11)):
        check_minor([p ** i for i in range(6)], [r ** i for i in range(6)])
        check_minor([p ** i for i in (2, 5, 6, 9)], [r ** i for i in (0, 1, 7, 10)])
    print("Exact odd-label valuations, determinants and permutation inequalities passed.")


if __name__ == "__main__":
    main()
