"""Exact checks for Distinct.md. Requires python-flint.

This script tests the nontrivial finite exception and both coefficient formulas
without finding a single approximate root or estimating an area.
"""

from math import prod

from flint import ctx, fmpz_mod_poly_ctx
from flint import fmpq_poly as Poly
from flint import fmpq_series as Series

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

X, ONE = Poly([0, 1]), Poly([1])


def divided(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def inverse(a, b):
    g, u, _ = a.xgcd(b)
    assert g == 1
    return u % b


def certificate(p):
    # Evaluate disc(P-W) at eight distinct integers over Q, then reduce mod 3.
    d = p.degree()
    assert d == 8
    discr = Poly()
    for k in range(d):
        basis = prod((X - j) / (k - j) for j in range(d) if k != j)
        discr += basis * (p - k).discriminant()
    assert discr.denom() == 1
    field = fmpz_mod_poly_ctx(3)
    w = field.gen()
    f = field(discr.numer().coeffs())
    assert f == -(w**7) + w**6 + w**4 + w**2 + w - 1
    assert (1 - w * w - w**4) * f + (
        w**5 - w**4 + w**3 - w * w + w - 1
    ) * f.derivative() == 1


def simple_part(numerator, denominator, factor, k):
    # Compute the residue in Q[X]/factor by expanding at X+z.
    def jets(poly, length):
        out = []
        for j in range(length):
            out.append(poly % factor)
            poly = poly.derivative() / (j + 1)
        return out

    a = jets(numerator, k)
    b = jets(denominator, 2 * k)
    assert not any(b[:k])
    r = []
    v = inverse(b[k], factor)
    for i in range(k):
        r.append((v * (a[i] - sum(r[j] * b[k + i - j] for j in range(i)))) % factor)
    return r[-1]


def reverse(p, m):
    return Series([p[m - i] for i in range(m + 1)])


def series_check(p, a, level):
    # Independent calculation of h via reversion of the inverse near infinity.
    d = p.degree()
    stop = 2 * d + 3
    ctx.cap = 2 * stop + 2
    v = Series([0, 1])
    q = reverse(p, d)
    root = q
    for _ in range(level - 1):
        root = root.sqrt()
    t = (v / root).reversion()
    widehat = reverse(a, d - 1)
    h = widehat(t) / reverse(p.derivative(), d - 1)(t)
    assert h.prec > 2 * stop and not h[0]
    current = widehat / q
    for i in range(1, 2 * stop + 1):
        current *= root
        assert h[i] == current[i] / d
        if i % d == 0:
            assert not h[i]

    # Multiply the two series for all root pairs, keeping powers of
    # exp(pi*i/(2d)) modulo its cyclotomic equation Z^(2d) = -1.
    # The outer index is the power of s^(-1/d).
    pairing = {}
    for i in range(1, 2 * stop):
        for j in range(1, 2 * stop + 1 - i):
            term = h[i] * h[j]
            if not term:
                continue
            for r in range(d):
                k = (j - i) * (4 * r + 1) % (4 * d)
                pos = (i + j, k % (2 * d))
                pairing[pos] = pairing.get(pos, 0) + (term if k < 2 * d else -term)
    for b in range(1, stop + 1):
        expected = h[b] ** 2 + 2 * sum(
            (-1) ** r * h[b - r * d] * h[b + r * d] for r in range(1, (b - 1) // d + 1)
        )
        assert pairing.pop((2 * b, 0), 0) == d * expected
    assert not any(pairing.values())


def check(limit=7):
    centers = [ONE]
    den = [ONE]
    nums = [Poly()]
    p = X
    for n in range(1, limit + 1):
        if n == 4:
            certificate(p)
        ds = [i for i in range(1, n + 1) if n % i == 0]
        centers.append(divided(p, prod((centers[i] for i in ds[:-1]), start=ONE)))
        den.append(2 * p * den[-1])
        # nums[n]/den[n] equals n L_n, by differentiating the logarithm.
        nums.append(
            n * ONE
            - sum(nums[i] * divided(den[n], den[i] * den[n - i]) for i in range(1, n))
        )
        if n >= 3:
            for period in ds:
                f = centers[period]
                b = simple_part(nums[n], n * den[n], f, n // period)
                a = divided(p, f) * ((b * f.derivative()) % f)
                assert (
                    a - b * p.derivative()
                ) % f == 0 and a.degree() <= p.degree() - 2
                if period == n:
                    assert (2 * den[n - 1] * a - 1) % f == 0
                series_check(p, a, n)
            print("Verified level", n, "for periods", ds)
        p = p * p + X


if __name__ == "__main__":
    check()
