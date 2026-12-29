"""Verify GridReflection and TwoReflections in exact cyclotomic fields.

Run with SymPy installed and assertions enabled. The checks at d = 4, 8, 16
use two angles in each interval, all resistances, and all separations.
They do not test the limiting theorem.
"""

from functools import cache

from sympy import QQ
from sympy.polys.matrices import DomainMatrix


def words(d, a, numerator):
    """Use t/h = a + numerator/(d+1)."""
    angle = (d + 1) * a + numerator
    total = 2 * d * (d + 1)

    def word(p, scale, rank):
        return tuple(
            ((p << j) - angle * scale) % (total * scale) < total * scale // 2
            for j in range(rank)
        )

    n = d.bit_length() - 1
    even = [word(2 * r * (d + 1), 1, n) for r in range(d)]
    odd = {word((2 * r + 1) * (d + 1), 1, n): r for r in range(d)}
    assert len(set(even)) == len(odd) == d
    pairs = []
    for rank in range(n):
        scale = 1 << rank
        bucket = {}
        for j in range(2 * scale):
            p = angle + j * (total // 2)
            label = word(p, scale, rank)
            bucket.setdefault(label, []).append(p // (scale * (d + 1)))
        assert len(bucket) == scale
        for u, v in bucket.values():
            assert (u & 1) == (v & 1) == ((a >> rank) & 1)
            pairs.append((u, v))
    return tuple(odd[w] for w in even), pairs


def lift(d, a):
    if d == 1:
        return (0,)
    m, b = d // 2, a // 2
    low = lift(m, b)
    perm = []
    for j in range(d):
        y = low[j % m]
        t = y + m if (b < j <= b + m) != (b < y <= b + m) else y
        if a % 2 == 0 and t % m == b:
            t = (t + m) % d
        perm.append(t)
    return tuple(perm)


def components(pairs, d, parity):
    labels = list(range(d))
    for u, v in pairs:
        if u % 2 != parity:
            continue
        i, j = labels[u // 2], labels[v // 2]
        assert i != j
        labels = [i if label == j else label for label in labels]
    return [labels.index(x) for x in labels]


def check(d):
    field = QQ.cyclotomic_field(2 * d)
    zero, one = field.zero, field.one
    powers = [field.unit**k for k in range(2 * d)]

    def root(k):
        return powers[k % (2 * d)]

    @cache
    def conj(t):
        return sum(
            (field.convert(r) * root(-j) for j, r in enumerate(t.to_list()[::-1])),
            zero,
        )

    def sine(j):
        return (root(j) - root(-j)) / (2 * root(d // 2))

    def cosine(j):
        return (root(j) + root(-j)) / 2

    def matrix(rows):
        return DomainMatrix(rows, (len(rows), len(rows[0])), field)

    def diag(values):
        data = list(values)
        return matrix(
            [
                [v if j == k else zero for k in range(len(data))]
                for j, v in enumerate(data)
            ]
        )

    def bar(mat):
        return matrix([[conj(v) for v in row] for row in mat.to_list()])

    modes = range(1, d)
    identity = diag(one for _ in modes)
    signs = diag(sine(k) for k in modes)
    admittance = {m: sine(1) / (d * (cosine(1) - cosine(2 * m))) for m in modes}

    def network(labels):
        # Fuse classes and ground the last one.
        verts = sorted(set(labels))
        n = len(verts)
        loc = [verts.index(r) for r in labels]
        g = [[zero] * n for _ in range(n)]
        for i, u in enumerate(loc):
            for j in range(i):
                v = loc[j]
                if u != v:
                    w = admittance[i - j]
                    g[u][u] += w
                    g[v][v] += w
                    g[u][v] -= w
                    g[v][u] -= w
        if n > 1:
            base = matrix([row[:-1] for row in g[:-1]]).inv().to_list()
            for i, row in enumerate(base):
                g[i] = row + [zero]
        g[-1] = [zero] * n
        return [[g[u][u] + g[v][v] - 2 * g[u][v] for v in loc] for u in loc]

    totals = {
        l: sum(((2 - 2 * cosine(2 * l * j)) / sine(j) for j in modes), zero)
        for l in modes
    }
    systems = []
    for a in range(d):
        x = None
        for numerator in (1, d):
            perm, pairs = words(d, a, numerator)
            assert perm == lift(d, a)
            assert sum(u % 2 for u, _ in pairs) == a
            v = matrix([[root(u * k) - root(w * k) for k in modes] for u, w in pairs])
            candidate = -v.inv() * bar(v)
            if x is not None:
                assert (x - candidate).is_zero_matrix
            x = candidate
        systems.append(x)
        assert (x * bar(x) - identity).is_zero_matrix
        assert (signs * x - x.transpose() * signs).is_zero_matrix
        p = x[0, 0].element
        b = matrix(
            [
                [
                    sum(
                        (root((2 * perm[r] + 1) * k - 2 * r * j) for r in range(d)),
                        zero,
                    )
                    / d
                    for k in modes
                ]
                for j in modes
            ]
        )
        y = (identity + b).inv() * (identity - b)
        assert root(1) * y[0, d - 2].element == p
        graphs = [network(components(pairs, d, e)) for e in (0, 1)]
        for l in modes:
            resistances = [
                graphs[r % 2][r // 2][(r // 2 + l) % d] for r in range(2 * d)
            ]
            assert sum(resistances, zero) == totals[l]
            moment = sum((root(-2 * r) * u for r, u in enumerate(resistances)), zero)
            assert sine(1) * moment == p * (1 - root(2 * l)) ** 2

    z = field.convert(2)
    power = diag(z**k for k in modes)
    y0 = z**d
    odd = range(1, d, 2)
    normal = sum((one / sine(k) for k in odd), zero)
    for a, x in enumerate(systems[1:-1], start=1):
        det = (identity - x * power * bar(systems[1]) * power).det()
        f = (
            -sum(
                (
                    x[j - 1, d - k - 1].element * root(j - k) * z ** (j - k) / sine(k)
                    for j in odd
                    for k in odd
                ),
                zero,
            )
            / normal
        )
        assert det == (
            (1 - y0) ** (d - a - 2) * (1 + y0) ** (a - 1) * (1 + y0**2 + 2 * y0 * f)
        )
    print(f"d={d} passed", flush=True)


if __name__ == "__main__":
    for size in (4, 8, 16):
        check(size)
