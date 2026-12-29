"""Small exact checks of TwoValues and BinaryValues.

Use Python 3.10 or later with assertions enabled. Only the branch check needs SymPy.
No floating point arithmetic is used.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import pairwise


def marks(d, q, binary):
    m = d // 2
    if binary:
        return int(m * q)
    return int((m - 1) * q) + 1


def cells(n, binary):
    cuts = {Fraction(0), Fraction(1)}
    for l in range(1, n + 1):
        den = 2**l - (not binary)
        cuts.update(Fraction(k, den) for k in range(1, den))
    cuts = sorted(cuts)
    for x, y in pairwise(cuts):
        yield (x + y) / 2


def signs(j, d, q, depth, right):
    # Input is (j+1)/d for the binary rule and (j+q)/d for the first rule.
    p, b = q.numerator, q.denominator
    top = 2 * (j * b + (b if right else p))
    mod = 2 * d * b
    dif = [((top << k) - d * p) % mod for k in range(depth)]
    assert all(x not in (0, mod // 2) for x in dif)
    return tuple(int(x < mod // 2) for x in dif)


def check_classes(d, q, binary):
    n = d.bit_length() - 2
    m = d // 2
    pairs = defaultdict(list)
    for j in range(d):
        pairs[signs(j, d, q, n, binary)].append(j)
    assert len(pairs) == m
    linked = list(range(d))

    def find(i):
        while linked[i] != i:
            i = linked[i]
        return i

    def join(i, j):
        linked[find(i)] = find(j)

    idx = marks(d, q, binary)
    mate = {}
    for word, (j, k) in pairs.items():
        assert (k - j) % 2
        mate[j], mate[k] = k, j
        if n:
            assert (idx <= j < idx + m) == bool(word[0])
            assert (idx <= k < idx + m) == bool(word[0])
        join(j, (k + 1) % d)
        join(k, (j + 1) % d)
    assert len({find(i) for i in range(d)}) == m + 1
    if not n:
        return mate, [1, 1]
    prev_mate, prev_size = check_classes(m, q, binary)
    assert all(prev_mate[i % m] == mate[i] % m for i in mate)
    cnt = defaultdict(int)
    for j in range(d):
        cnt[find(j)] += 1
    size = [cnt[find(j)] for j in range(d)]
    for j in range(m):
        assert size[j] == size[j + m]
        assert size[j] in (prev_size[j], 2 * prev_size[j])
        assert (find(j) == find(j + m)) == (size[j] == 2 * prev_size[j])
    assert size[idx] == 2 * prev_size[idx]
    return mate, size


def check_roots(binary):
    from sympy import I, expand, sqrt

    powers = [1, (1 + I) / sqrt(2), I, (-1 + I) / sqrt(2)]
    powers += [-z for z in powers]
    for q in cells(3, binary):
        k4, k8, k16 = (marks(d, q, binary) for d in (4, 8, 16))
        if binary:
            assert k4 == k8 // 2 == k16 // 4
            assert k8 == k16 // 2

        # Q_2 is the identity. The next normalized chart is z + b/z.
        c4 = 2 * (-1) ** k4
        b = -c4 // 2
        c8 = expand(powers[2 * k8] + b * powers[-2 * k8])
        assert expand(c8**2 + c4) == 2 * (-1) ** k8

        # Y_8^2 = z^2 + b/z^2 - c8. If c8 != 0 it is a perfect
        # square. Otherwise z sqrt(1 + b/z^4) fixes the branch.
        def vertex(k, b=b, c8=c8):
            z = powers[k % 8]
            if c8 == 0:
                return expand(z * sqrt(1 + b * (-1) ** k))
            assert expand(c8**2) == 4 * b
            return expand(z - c8 * powers[-(k % 8)] / 2)

        mate, _ = check_classes(8, q, binary)
        for j, l in mate.items():
            assert expand(vertex(j) - vertex(l + 1)) == 0
            assert expand(vertex(j + 1) - vertex(l)) == 0
        c16 = vertex(k16)
        assert expand((c16**2 + c8) ** 2 + c4) == 2 * (-1) ** k16


if __name__ == "__main__":
    for floor_rule in (False, True):
        check_roots(floor_rule)
        for level in range(1, 9):
            for point in cells(level, floor_rule):
                check_classes(2 << level, point, floor_rule)
        print("floor" if floor_rule else "ceiling", "passed")
