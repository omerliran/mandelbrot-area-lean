"""Exact finite checks for MarkContact.md. Requires python-flint.

Reconstruct rational functions by interpolating the finite integer-power
sums and check them using the Fourier formula away from integers.
No area estimate or limiting claim is tested here.
"""

from math import comb

from flint import fmpq as Q
from flint import fmpq_poly as P

X = P([0, 1])
ONE = P([1])


def exact(p, q):
    v, r = divmod(p, q)
    assert not r
    return v


def sum_polys(seq):
    return sum(seq, P([]))


def interpolate(values):
    p = P([])
    base = ONE
    for a, b in values:
        p += base * ((b - p(a)) / base(a))
        base *= X - a
    return p


def dyn_coeffs(n):
    """Coefficients of z Z_c(1/z) in even powers of z, polynomial in c."""
    dyn = [ONE]
    for i in range(1, n + 1):
        rhs = dyn[i // 2] if i % 2 == 0 else -X if i == 1 else P([])
        p = (rhs - sum_polys(dyn[l] * dyn[i - l] for l in range(1, i))) / 2
        assert p.degree() == i
        dyn.append(p)
    return dyn


def plug(p, c):
    """Return s^(2L) p(C(s)/s) for L=degree p."""
    n = p.degree()
    return sum_polys(a * X ** (2 * n - i) * c**i for i, a in enumerate(p))


def moving(dyn, n):
    """Solve T_{Q/s}(s)=v independently at integer v."""

    def at(v):
        c = P([1 - v])
        for j in range(1, n + 1):
            c += X**j * sum(plug(dyn[i], c)[j] for i in range(1, j + 1))
        return c

    samples = [at(v) for v in range(n + 2)]
    rows = [
        interpolate((Q(v), c[j]) for v, c in enumerate(samples)) for j in range(n + 1)
    ]
    assert rows[0] == 1 - X
    assert all(rows[j].degree() == j for j in range(1, n + 1))
    return rows, samples[0]


def layers(dyn, c, n):
    """The s-coefficients of G^2 computed by polynomial division."""
    layers = [ONE]
    terms = [plug(p, c) for p in dyn]
    for j in range(1, n + 1):
        p = sum_polys(terms[i][j] * X ** (2 * i) for i in range(j + 1)) - c[j] * X
        layers.append(exact(p, 1 - X))
        assert layers[j].degree() == 2 * j - 1
    return layers


def power(layers, c, j, a):
    p = [ONE]
    for i in range(1, j + 1):
        p.append(
            sum_polys(((1 + a) * l - i) * layers[l] * p[i - l] for l in range(1, i + 1))
            / i
        )
    return sum_polys((1 - l) * c[l] * p[j - l] for l in range(j + 1))


def taper(f, j, a):
    weights = Q(0)

    def choose(r, n):
        y = Q(1)
        for l in range(n):
            y *= (r + l) / (l + 1)
        return y

    out = P([])
    for n in range(j):
        weights += choose(1 + a, n) * choose(1 - a, j - 1 - n) / j
        out += weights * f[j + n] * X ** (j + n)
        if a == int(a) and -n - 1 <= a <= -1:
            assert weights == 1
    assert weights == 1
    return out


def direct(f, j, k):
    """The row sum is finite for a positive integer k."""
    series = (1 - X) ** k * f
    assert series[j - 1] == 0
    return sum(
        Q(k - i, k * (i + 1 - j)) * a * a for i, a in enumerate(series) if i != j - 1
    ) / comb(2 * k, k)


def fourier(f, j, a):
    m = 2 * j - 1
    lower = j - 1
    q = [Q(0)] * (m + 1)
    for i in range(lower):
        q[i] = (f[i] + (i - lower + a) * q[i - 1]) / (i - lower)
    for i in range(m, lower, -1):
        q[i - 1] = ((i - lower) * q[i] - f[i]) / (i - lower + a)
    prim = P(q)
    assert X * (1 - X) * prim.derivative() - (lower * (1 - X) + (a + 1) * X) * prim == f
    h = f - X * (1 - X) * f.derivative() / a
    weights = [Q(1)]
    for n in range(m):
        weights.append(weights[-1] * (n - a) / (n + a + 1))
    return -sum(
        b * d * weights[abs(k + 1 - i)]
        for k, b in enumerate(prim)
        for i, d in enumerate(h)
    )


def rational_rows(g, c, j):
    # The primitive contributes at most j linear denominator factors.
    # The Fourier weights add at most 2j-1. At infinity the numerator
    # degree before clearing poles is <= 2j, or <= 4j after tapering.
    den = ONE
    for m in range(1, 2 * j):
        den *= (X + m) ** (1 + (m <= j))
    ordinary, modified = [], []
    for k in range(1, 7 * j + 4):
        f = power(g, c, j, Q(k))
        ordinary.append((Q(k), den(k) * direct(f, j, k)))
        modified.append((Q(k), den(k) * direct(taper(f, j, Q(k)), j, k)))
    num, alt = interpolate(ordinary), interpolate(modified)
    assert num.degree() <= 5 * j - 1 and alt.degree() <= 7 * j - 1
    return den, num, alt


def beta_approx(j, a):
    v = Q(1)
    p = ONE
    total = Q(0)
    for k in range(j + 1):
        integ = sum(c / (i + 1) for i, c in enumerate(p))
        total += v * integ
        v *= (k - a) / (k + 1)
        p *= 1 - X + X**2
    return (2 * a + 1) * total


def retained(f, j, a):
    # Use delta=1/2. Compute (1-t)^a only through the last possible term.
    n = 2 * j
    q = [Q(1)]
    for k in range(n):
        q.append(q[-1] * (k - a) / (k + 1))
    p = P(q) * f
    assert p[j - 1] == 0
    return beta_approx(j, a) * sum(
        (a - k) * p[k] ** 2 / (a * (k + 1 - j))
        for k in range(n + 1)
        if k != j - 1 and (k == 0 or 2 * abs(k + 1 - j) < j + 1)
    )


def check(n=10):
    dyn = dyn_coeffs(n)
    marked, c = moving(dyn, n)
    g = layers(dyn, c, n)
    for j in range(1, n + 1):
        den, num, alt = rational_rows(g, c, j)
        assert num(0) == (1 - j) * c[j] ** 2 * den(0) and alt(0) == 0
        pol = interpolate(
            (Q(k), retained(power(g, c, j, Q(k)), j, Q(k))) for k in range(1, 5 * j + 5)
        )
        assert pol.degree() <= 5 * j + 1
        assert pol(0) == (1 - j) * c[j] ** 2
        for a in [Q(-3, 2), Q(-1, 2), Q(1, 5), Q(1, 2), Q(4, 3), Q(17, 5)]:
            f = power(g, c, j, a)
            assert pol(a) == retained(f, j, a)
            assert num(a) == den(a) * fourier(f, j, a)
            assert alt(a) == den(a) * fourier(taper(f, j, a), j, a)
            if a == Q(-1, 2):
                assert num(a) == 2 * f(1) ** 2 * den(a)
        for l in range(1, j + 1):
            f = power(g, c, j, Q(-l))
            for ff in [f, taper(f, j, Q(-l))]:
                eta = (-1) ** l * sum(
                    ff[k] * comb(k - j, l - 1) for k in range(j + l - 1, 2 * j)
                )
                assert eta == l * marked[j][l]
            w = exact(den, (X + l) ** 2)
            assert num(-l) == alt(-l)
            assert 2 * num(-l) == -comb(2 * l, l) * (j + l - 1) * eta**2 * w(-l)
        assert 2 * num(-j) * 4 ** (2 * j) * (2 * j - 1) == -(
            comb(2 * j, j) ** 3
        ) * j * j * w(-j)
    print(
        f"Verified rows 1 to {n}, including {n * (n + 1) // 2} double-pole coefficients"
    )


if __name__ == "__main__":
    check()
