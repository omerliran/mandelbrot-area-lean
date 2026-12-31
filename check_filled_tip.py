"""Exact finite checks for FilledTip.md, using only rational arithmetic."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from sys import argv

cache = lru_cache(None)


def merge(left, right):
    result = defaultdict(F)
    for (b, u), a in left.items():
        for (d, v), f in right.items():
            result[b + d, tuple(sorted(u + v))] += a * f
    return dict(result)


@cache
def layer(u):
    """Expand a product of R_i(x) down to delayed factors at x^2."""
    if not u:
        return {(0, ()): F(1)}
    i = u[0]
    if len(u) > 1:
        return merge(layer((i,)), layer(u[1:]))
    result = defaultdict(F)
    result[0, (i,)] = F(1, 2)
    if i == 1:
        result[1, ()] = F(1, 2)
    for j in range(1, i):
        for output, f in layer(tuple(sorted((j, i - j)))).items():
            result[output] += f / 2
    return dict(result)


@cache
def moments(u, v, h=0):
    """Sum of products at m=n+h and its first n-moment."""
    if not u and not v:
        return F(h == 0), F(0)
    if (not u and h <= 0) or (not v and h >= 0):
        return F(0), F(0)
    total = first = loop = F(0)
    for (b, left), a in layer(u).items():
        for (d, right), f in layer(v).items():
            new_h, odd = divmod(h + b - d, 2)
            if odd:
                continue
            if (left, right, new_h) == (u, v, h):
                assert b == d == h == 0 and u and v
                loop += a * f
                continue
            m0, m1 = moments(left, right, new_h)
            total += a * f * m0
            first += a * f * (b * m0 + 2 * m1)
    assert 0 <= loop <= F(1, 4)
    return total / (1 - loop), first / (1 - 2 * loop)


def gram(i, j):
    s, t = moments((i,), (j,))
    return 2 * t - s


def multiply(left, right, size):
    out = defaultdict(F)
    for (a, b), x in left.items():
        for (i, j), y in right.items():
            if a + i < size and b + j < size:
                out[a + i, b + j] += x * y
    return out


def volume(order):
    """Return the expansion of m{A>1-t} at t=0."""
    H = {(i, j): gram(i + 1, j + 1)
         for i in range(order) for j in range(order)}
    assert all(H[i, j] == H[j, i] for i, j in H)
    h0 = H[0, 0]
    assert h0 == F(2, 3)
    if order >= 2:
        assert H[0, 1] == F(2, 7)
    if order >= 2:
        assert H[1, 1] == F(254, 315)
    if order >= 3:
        assert H[2, 2] == F(5512, 1953)
    inv = {}
    for a in range(order):
        for b in range(order):
            inv[a, b] = (F(a == b == 0) - sum(
                H[i, j] * inv[a - i, b - j]
                for i in range(a + 1) for j in range(b + 1) if i or j
            )) / h0
    check = multiply(inv, H, order)
    assert all(x == F(i == j == 0) for (i, j), x in check.items())
    power = {(0, 0): F(1)}
    for n in range(1, order + 1):
        power = multiply(power, inv, order)
        yield power[n - 1, n - 1] / n


if __name__ == "__main__":
    for k, value in enumerate(volume(int(argv[1]) if len(argv) > 1 else 4), 1):
        if k <= 4:
            assert value == (F(3, 2), F(-363, 245), F(76386, 1860775),
                             F(-28047171186059, 55793834868800))[k - 1]
        print(k, value)
