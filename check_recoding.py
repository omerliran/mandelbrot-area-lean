"""Finite checks for the simultaneous binary recoding calculation."""
from fractions import Fraction
from itertools import product


def sign(word, mask):
    return 1 - 2 * ((word & mask).bit_count() % 2)


def h(word):
    # The first digit of a word is the least significant bit.
    return -1 if (word & 7) == 0 else 1


def recode(word, length):
    output = 0
    for index in range(length):
        output |= (((word >> index) & 1) ^ (h(word >> (index + 1)) < 0)) << index
    return output


def walsh(values):
    a = values.copy()
    step = 1
    while step < len(a):
        for j in range(0, len(a), step * 2):
            for i in range(j, j + step):
                a[i], a[i + step] = a[i] + a[i + step], a[i] - a[i + step]
        step *= 2
    return a


def gap(length):
    count = 1 << (length + 3)
    table = [(h(x), recode(x, length)) for x in range(count)]
    top, below = [], 0
    for b in range(1 << length):
        col = walsh([a * sign(y, b) for a, y in table])
        assert sum(u * u for u in col) == count**2
        for j, u in enumerate(col):
            if 4 * abs(u) == 3 * count:
                assert u > 0
                top.append((j, b))
            else:
                below = max(below, abs(u))
    assert top == [(0, 0), (1, 1)]
    assert 8 * below <= 5 * count
    return top, Fraction(below, count)


def gray_test():
    # Full code, then restrict to words with the leading sign.
    for m in (2, 4, 8):
        remaining = 5
        for x in range(1 << (m + remaining)):
            y = x
            for _ in range(m):
                sine = y ^ (y >> 1) ^ -1
                y = sine ^ -1  # Reflection after the sine code.
            assert (y ^ x ^ (x >> m)) & ((1 << remaining) - 1) == 0

    # Actual columns of V_{1/8} compressed by the Gray powers, Eq. (5).
    m = 8
    length = 2
    masks = range(1 << length)
    count = 1 << (length + 3)
    larger = count << m
    wide_masks = [(1 << (m - 1)) ^ j ^ (j << m) for j in masks]
    for b in masks:
        col = walsh([h(x) * sign(recode(x, length), b) for x in range(count)])
        wcol = walsh([h(x) * sign(recode(x, length + m), wide_masks[b])
                      for x in range(larger)])
        for a in masks:
            assert wcol[wide_masks[a]] * count**2 == larger * col[a] ** 2


def tree_test():
    # A tail of two opposite children. Each child has both predecessors.
    # The three choices of order are a complete set of finite signs.
    bits = list(product((0, 1), repeat=3))
    for tail in range(1, 40):
        base = Fraction(tail, 41)
        words = {}
        for j, k, l in bits:
            words[j, k, l] = (base, (base + j)/2, (base + 1 - j)/2)
        cuts = sorted(set([0, 1] + [x for row in words.values() for x in row]))
        reachable = {bits[0]}
        edges = set()
        for a, b in zip(cuts, cuts[1:]):
            p = (a + b)/2

            def change(u):
                return tuple(v ^ int(x < p) for v, x in zip(u, words[u]))

            assert set(map(change, bits)) == set(bits)
            edges.update((u, change(u)) for u in bits)
        for _ in bits:
            reachable.update([v for u, v in edges if u in reachable])
        assert reachable == set(bits)


def third_harmonic():
    # (1 + g)g'/4, with g(v)=v/2-v^2/4 on the main component.
    f = [Fraction(1), Fraction(1, 2), Fraction(-1, 4)]
    gprime = [(k + 1)*t for k, t in enumerate(f[1:])]
    coeffs = [Fraction(0) for _ in range(4)]
    for i, a in enumerate(f):
        for j, b in enumerate(gprime):
            coeffs[i + j] += a*b/4
    return sum(t*t/(i+1) for i, t in enumerate(coeffs))


if __name__ == "__main__":
    print("Top Walsh entries and remaining maximum", gap(8))
    gray_test()
    tree_test()
    print("Gray powers and branch order tests passed")
    assert third_harmonic() == Fraction(85, 4096)
    print("Third harmonic contribution on the main component", third_harmonic())
