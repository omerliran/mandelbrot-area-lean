"""Exact checks for PruneFlow and ReciprocalArea. Requires python-flint."""

from collections import defaultdict
from functools import lru_cache

from flint import ctx, fmpq as Q, fmpq_series as Series

if not __debug__:
    raise RuntimeError("Run this certificate with Python assertions enabled.")


@lru_cache(None)
def trees(n):
    """A leaf is (). At a branch the children are ordered."""
    if n == 1:
        return ((),)
    return tuple((l, r) for m in range(1, n) for l in trees(m) for r in trees(n - m))


@lru_cache(None)
def leaves(t):
    return 1 if not t else leaves(t[0]) + leaves(t[1])


@lru_cache(None)
def prune(t):
    assert t
    kept = tuple(prune(u) for u in t if u)
    return kept[0] if len(kept) == 1 else kept


def plain_cost(t):
    steps = total = 0
    while t:
        t = prune(t)
        total += leaves(t)
        steps += 1
    return steps, total


@lru_cache(None)
def law(t, alpha):
    """The conditional law and the polynomial of tail differences."""
    if not t:
        return (Q(1),), ()
    left, right = (law(u, alpha)[0] for u in t)
    s = prune(t)
    n = leaves(t)
    split, cut = [Q(0)] * n, [Q(0)] * n
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            split[i + j] += a * b
    for j, b in enumerate(law(s, alpha)[0]):
        cut[leaves(s) + j] += b
    mixed, gap = [], []
    level = Q(0)
    for a, b in zip(split, cut):
        mixed.append(a + alpha * (b - a))
        level += a - b
        assert level >= 0
        gap.append(alpha * level)
    assert level == 0 and sum(mixed) == 1
    return tuple(mixed), tuple(gap)


def enumeration(nmax, alpha):
    d, v = [Q(0)] * (nmax + 1), [Q(0)] * (nmax + 1)
    for n in range(1, nmax + 1):
        p = Q(1, 2 ** (2 * n - 1))
        for t in trees(n):
            prob, gap = law(t, alpha)
            # V conditions on an internal root, doubling its weights.
            for row, vals, weight in [(d, prob, p), (v, gap, 2 * p)]:
                for j, b in enumerate(vals):
                    if n + j <= nmax:
                        row[n + j] += weight * b
    return Series(d), Series(v)


def atoms(nmax):
    """Always prune. Keep only rank and cost."""
    weights = defaultdict(lambda: Q(0))
    for n in range(1, nmax + 1):
        p = Q(1, 2 ** (2 * n - 1))
        for t in trees(n):
            r, h = plain_cost(t)
            if n + h <= nmax:
                weights[r, n + h] += p
    return sorted(weights.items(), reverse=True)


def forests(items, m, nmax):
    """Rank product, grouping equal atoms with multiplicity e."""
    table = {(0, 0): Q(1)}
    for (rank, cost), p in items:
        after = defaultdict(lambda: Q(0))
        w = Q(1, 2 ** (rank + 1))
        for (k, j), a in table.items():
            for e in range((nmax - j) // cost + 1):
                after[k + e, j + e * cost] += a
                a *= p * (k + e - m * w) / (e + 1)
        table = after
    row = [Q(0)] * (nmax + 1)
    for (k, j), a in table.items():
        row[j] += a
    return Series(row)


def check(f, g, nmax):
    assert min(f.prec, g.prec) > nmax
    for j in range(nmax + 1):
        assert f[j] == g[j], (j, f[j], g[j])


def return_law(x, alpha):
    """Return D, V and the derivative of D with respect to alpha."""
    terms = []
    s, order = x, 1
    while order < ctx.cap:
        terms.append(s)
        s = x * (s / (2 - s)) ** 2
        order = 1 + 2 * order
    d, v, dot = (Series([0]) for _ in range(3))
    for s in reversed(terms):
        p, dp = (2 - s) * d, (2 - s) * dot
        if alpha == 1:
            d = (s + p) / 2
        else:
            d = (1 - (1 - (1 - alpha) * (s + alpha * p)).sqrt()) / (1 - alpha)
        dot = (p - d * d + alpha * dp) / (2 - 2 * (1 - alpha) * d)
        if alpha:
            z = (s + p + 2 * d) / 4
            v = alpha * (s * s + (2 - s) ** 2 * v) / (4 * (1 - (1 - alpha) * z))
        check((1 - d) ** 2, 1 - s + (1 - x) * v, ctx.cap - 1)
    return d, v, dot


def forest_test(nmax=9):
    ctx.cap = nmax + 3
    x = Series([0, 1])
    for a in [Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)]:
        d, v = enumeration(nmax, a)
        dp, vp, _ = return_law(x, a)
        check(d, dp, nmax)
        check(v, vp, nmax)
    items = atoms(nmax)
    d = return_law(x, Q(1, 2))[0]
    for m in range(1, nmax + 1):
        check(forests(items, m, nmax), (1 - d / 2) ** m, nmax)
    print("Conditional laws, stochastic order and ranked products through", nmax)


def exterior_test(nmax=96):
    ctx.cap = nmax + 6
    y = Series([0, 1])
    d, _, dd = return_law(y, Q(1, 2))
    q = -2 / ((y / (2 - d)).reversion()(-y) / y)
    x = -2 * y / q
    h = -1 + q / 2
    a, e = q, 1
    data = []
    while 2 * e - 1 <= nmax:
        c = q * y ** (2 * e - 1)
        data.append(a * a + 2 * c)
        h += (a * a + 2 * c) / (4 * e)
        a = a * a + c
        e *= 2
    check(a, Series([1]), nmax)
    h += Q(1, 2 * e)
    # d alpha/d kappa = -1/4 at kappa=1
    check(h, q * dd(x) / 8, nmax)
    assert h[0] == h[1] == 0 and h[2] == Q(-1, 16)
    for k in [Q(0), Q(1, 3), Q(1), Q(2), Q(3)]:
        alpha = 1 / (1 + k)
        d, _, _ = return_law(y, alpha)
        b = -2 / ((y / (2 - d)).reversion()(-y) / y)
        p = Series([1])
        for n in range(1, nmax):
            p *= 2 - d
            assert b[n + 1] == 2 * (-1) ** n * p[n + 1] / n
        u = q * (1 + k * (1 - d(x))) / 2
        for a in data:
            u = u * u - (k * k - 1) * a / 4
        check(u, Series([(1 + k) / 2]), nmax)
    print("Inverse, coupled iteration and radius variation through", nmax)


def reciprocal_test(nmax=96):
    """Check the Schur transform and the first column of the two-variable series."""
    ctx.cap = nmax + 10
    z = Series([0, 1])
    d, v, _ = return_law(z, Q(1, 2))
    b = z / (2 - d)
    x = b.reversion()
    f = (d / z)(x)
    h = z * (1 - (2 - z) * f) / (1 - 2 * z + z * f)
    assert h[0] == h[1] == 0 and h[2] == Q(1, 4)
    check(h(b), v / (2 - d), nmax)
    u = z * v / (2 - d) ** 2
    for mu in [Q(0), Q(3, 5), Q(1), Q(9, 7)]:
        xm = z * (2 - z + mu * h) / (1 + mu * z * h)
        check(1 - xm(b), (1 - z) * (1 + u) / (1 + mu * u), nmax)
        if mu == 1:
            check(xm, x, nmax)
    k = h / z
    kernel = (1 - z) ** 2 * k
    # z is now the parameter r. Match the z-frequencies before substitution.
    profile = [Q(0)] * ctx.cap
    for n in range(1, nmax + 2):
        for j in range(min(n + 1, nmax + 2 - n)):
            profile[n + j - 1] += n * (j + 1) * kernel[n - j]
    ratio = (1 - z) / (1 + z)
    check(Series(profile) * (1 - z) ** 2, ratio * (ratio * k).derivative(), nmax)
    print("Reciprocal deformation and first variation through", nmax)


if __name__ == "__main__":
    forest_test()
    exterior_test()
    reciprocal_test()
