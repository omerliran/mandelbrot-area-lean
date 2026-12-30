"""Exact checks for Shifted.md. Use python-flint with assertions enabled."""

from math import prod

from flint import ctx
from flint import fmpq as Q
from flint import fmpq_poly as Poly
from flint import fmpq_series as Series

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

X, ONE = Poly([0, 1]), Poly([1])


def divided(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def principal(n, d, f, nums, den):
    k = n // d
    h = f**k
    mod = h**2
    short = divided(den[d], f)
    long = divided(den[n], h)
    assert short.gcd(f) == long.gcd(f) == 1
    offsets = {n - d, n - 1, n, n + 2}
    if k >= 2:
        offsets.add(n - d - 1)
    orbit = [Poly()]
    for _ in range(n + max(offsets)):
        orbit.append((orbit[-1] ** 2 + X) % mod)
    for q in offsets:
        a = ONE
        for j in range(q + 1, q + n + 1):
            a = 2 * a * orbit[j] % mod
        unit = divided(a, h)
        assert unit.gcd(h) == 1
        v = (n * long - k * nums[n] * unit) % h
        if q >= n - d:
            assert v == 0
        else:
            assert v != 0
            assert (2 * d * short * v - h // f * n * nums[d] * long * unit) % h == 0


def reverse(a, m):
    return Series([a[m - i] for i in range(m + 1)])


def falling(u, m):
    return prod((u - i) / (i + 1) for i in range(m))


def root(p, n):
    for _ in range(n - 1):
        p = p.sqrt()
    return p


def unit(a, m):
    assert all(a[i] == 0 for i in range(m))
    return Series([a[i] for i in range(m, a.prec)], prec=a.prec - m)


def transformed(n, p, inv, r, f):
    # J(c)=z^(r-1) F(z) with z=1/c, R=z^r f. Differentiate in P first.
    d = 2 ** (n - 1)
    z = Series([0, 1])
    dp = d * p - z * p.derivative()
    g = p**n * f / dp
    for i in range(n - 1, 0, -1):
        g = -((r - 1 - d * i) * g + z * g.derivative()) / (i * dp)
    power = unit(inv, 1) ** (r - 1) if r else 1 / unit(inv, 1)
    return power * g(inv)


def check_interpolation(n, p, inv):
    # Compute the whole second-factor window by differentiating in P,
    # then cancel the offset using exact Lagrange weights.
    d = 2 ** (n - 1)
    m = 3 * d
    l = n - 1 + (2 * m + 1) // (2 * d - 1)
    interp = [Q(0)] * (2 * m + 2)
    weights = []
    while len(p) <= 3 * n + 4 + l:
        assert 2 ** (len(p) - 1) - 1 >= ctx.cap
        p.append(p[-1] ** 2)
    for h in range(l + 1):
        q = n + 3 + h
        M = 2**q * (2**n - 1)
        w = prod(Q(2**j, 2**j - 2**h) for j in range(l + 1) if j != h)
        weights.append(w)
        vf = 1 / prod(2 * p[j] for j in range(q + 1, q + n + 1))
        jv = transformed(n, p[n], inv, M, vf)
        assert jv.prec >= len(interp)
        for i in range(len(interp)):
            interp[i] += w * jv[i]
    assert sum(weights) == 1
    const = transformed(n, p[n], inv, 0, Series([Q(1, 2**n)]))
    assert const.prec >= len(interp)
    assert interp == [const[i] for i in range(len(interp))]


def check_series(n, nums, den):
    d = 2 ** (n - 1)
    ctx.cap = (7 if n <= 5 else 3) * d + 2 * n + 18
    z = Series([0, 1])
    p = [None, Series([1])]
    for i in range(1, 2 * n + 3):
        a = p[-1] ** 2
        if 2**i - 1 < ctx.cap:
            a += z ** (2**i - 1)
        p.append(a)
    g = root(p[n], n)
    inv = (z / g).reversion()
    full = (z / root(p[n + 2], n + 2)).reversion()
    if n <= 5:
        check_interpolation(n, p, inv)
    psi = 1 / unit(full, 1)
    deriv = psi - z * psi.derivative()
    l = reverse(nums[n], den[n].degree()) / reverse(n * den[n], den[n].degree())
    assert l[n] == Q((-1) ** (n - 1), n * 2**n)
    ell = unit(deriv * l(full), 1)
    jl = transformed(n, p[n], inv, n, unit(l, n))
    assert jl.prec >= 2 * d + 2
    for i in range(n - 1, 2 * d):
        assert jl[i - n + 1] == falling(n - 1 - Q(i, d), n - 1) * ell[i] / d
        if i % 2:
            assert jl[i - n + 1] != 0
    # First line of (7) at q=n-1.
    assert jl[d - n] != 0
    for q in [n - 1, n, n + 1, n + 2]:
        m = 2**q * (2**n - 1)
        vf = 1 / prod(2 * p[j] for j in range(q + 1, q + n + 1))
        jv = transformed(n, p[n], inv, m, vf)
        assert jv.prec >= 2 * d + 2
        assert jv[0] != 0
        if q < n:
            continue
        for i in range(1, 2 * d - 2):
            a = -i * psi[i + 1] / (2**n)
            assert (g ** (m + i) * vf)[i + 1] == a
            assert jv[i + 1] == falling(n - 1 - Q(m + i, d), n - 1) * a / d
        for i in range(n - 1, d - 1):
            value = Q(0)
            for a in range(n - 1, 2 * i + 2):
                b = m + 2 * i - a
                if (a - b) % (2 * d) == 0:
                    sign = (-1) ** (abs(a - b) // (2 * d))
                    value += sign * jl[a - (n - 1)] * jv[b - (m - 1)]
            expected = (
                (-1) ** (1 + m // (2 * d))
                * falling(n - 1 - Q(i, d), n - 1)
                * falling(n - 1 - Q(m + i, d), n - 1)
                * i
                * psi[i + 1]
                * ell[i]
                / (2**n * d**2)
            )
            assert value == expected
            if i % 2:
                assert value != 0


def check(limit=10):
    centers = [ONE]
    den = [ONE]
    nums = [Poly()]
    p = X
    for n in range(1, limit + 1):
        ds = [i for i in range(1, n + 1) if n % i == 0]
        centers.append(divided(p, prod((centers[i] for i in ds[:-1]), start=ONE)))
        den.append(2 * p * den[-1])
        # nums[n]/den[n] equals n L_n, by differentiating the logarithm.
        nums.append(
            n * ONE
            - sum(nums[i] * divided(den[n], den[i] * den[n - i]) for i in range(1, n))
        )
        for d in ds:
            principal(n, d, centers[d], nums, den)
        if 3 <= n <= 7:
            check_series(n, nums, den)
        print("Checked", n, "and all divisors", ds, flush=True)
        p = p * p + X


if __name__ == "__main__":
    check()
