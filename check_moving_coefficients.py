"""Exact tests of MovingCoefficients. Requires python-flint.

Computes no area estimates. All power series are truncated at exact orders.
"""

from flint import ctx
from flint import fmpq as Q
from flint import fmpq_poly as Poly
from flint import fmpq_series as Series

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def dynamics(limit):
    c = Poly([0, 1])
    # B(z) = z psi_c(1/z) solves B(z)^2 = B(z^2)-c z^2
    b = [Poly([1])]
    r, u = [Poly([1])], [Poly([])]
    for k in range(1, limit + 1):
        a = Poly([]) if k % 2 else b[k // 2]
        if k == 2:
            a = a - c
        b.append((a - sum(b[i] * b[k - i] for i in range(1, k))) / 2)
        r.append(
            b[k]
            - (c if k == 1 else 0)
            + sum((i - 1) * b[i] * r[k - i] for i in range(2, k + 1))
        )
        u.append(
            2 * (b[k].derivative() - (1 if k == 1 else 0))
            + sum((i - 1) * b[i] * u[k - i] for i in range(2, k + 1))
        )
        if k % 2:
            assert r[k] * 2 == c * u[k] and u[k].degree() == k // 2
        else:
            assert r[k] == r[k // 2] and 2 * u[k] == u[k // 2]
    return r, u


def orbit(degree):
    c = Poly([0, 1])
    p = c
    while p.degree() < degree:
        p = p * p + c
    return p


def exterior(degree):
    # x=1/P_n(1/y)^(1/d) agrees with 1/Phi(1/y) through degree 2d-1.
    p = orbit(degree)
    ctx.cap = degree + 8
    x = Series([0, 1])
    log_phi = Series(p.coeffs()[::-1]).log() / p.degree()
    inverse = (x * (-log_phi).exp()).reversion()
    v = 1 / Series(inverse.coeffs()[1:])
    s = v - x * v.derivative()
    return x, v, 1 / s


def central():
    r, u = dynamics(12)
    # Holomorphic moments by Newton sums of an independent finite orbit.
    moments = orbit(128)
    ctx.cap = 120
    lm = Series(moments.coeffs()[::-1]).log() / 128
    hol = [Q(1)] + [-k * lm[k] for k in range(1, 110)]
    _, v, t = exterior(832)
    small = 70
    ctx.cap = small
    vs = Series(v.coeffs()[:small])
    ts = Series(t.coeffs()[:small])
    av = [0] + [(vs**k * ts)[k - 1] for k in range(1, small)]
    # Coefficients of x^(1-k) v^k/S from a second series length.
    ctx.cap = 832
    vt = t
    max_power = 63
    table = [vt]
    for _ in range(max_power):
        vt = vt * v
        table.append(vt)
    count = 0
    for d in [16, 32, 64]:
        for q in range(1, 13):
            if d < 2 * q + 8:
                continue
            for k in range(d // 2 - q - 1):
                a = sum(r[q][i] * av[k + i] for i in range(r[q].degree() + 1))
                b = sum(u[q][i] * hol[k + i] for i in range(u[q].degree() + 1))
                assert table[k][q * d + k - 1] == a - b / d, (d, q, k)
                count += 1
    # The Faber amplitude test uses q=3 throughout.
    for d in [16, 32, 64]:
        for j in range(1, d // 2 - 4):
            rev = (j * lm).exp()

            def probe(q, rev=rev, j=j, d=d):
                return sum(rev[j - k] * table[k][q * d + k - 1] for k in range(j + 1))

            assert 2 * d * (probe(6) - probe(3)) == (j + 1) * v[j + 1]
    for d in [2, 4, 8, 16, 32, 64]:
        for k in range(d):
            correction = (1 - Q(1, d)) ** 2 if k == d - 1 else 0
            assert table[k][d + k - 1] == -av[k + 1] + 2 * hol[k] / d - correction
    # Recover moments from the unweighted slope only.
    out = []
    for j in range(6):
        d = 32
        q = 2 * j + 1
        s = 2 * d * (t[2 * q * d - 1] - t[q * d - 1])
        out.append((s - sum(out[i] * u[q][i] for i in range(j))) / u[q][j])
    assert out == hol[:6]
    print("central law", count, "exact cases, recovered moments", out)


def corners(limit):
    x, v, t = exterior(2 * limit + 16)
    a = (v + 2 * x) * t
    e = {}
    for i in range(-1, limit):
        for j in range(limit):
            v0 = v[i + 1] + (2 if i == 0 else 0)
            e[i, j] = (v0 if j == 0 else 0) + sum(
                v[p + q] * e[i - p, j - q]
                for p in range(1, i + 2)
                for q in range(1, j + 1)
            )
    assert a[2] == Q(1, 4)
    for d in [2, 4, 8, 16, 32]:
        assert a[2 * d] == -1 + Q(3, 2 * d)
        for i in range(1, 2 * d + 2):
            value = sum(e.get((d - 1 - p, d - i + p), 0) for p in range(i))
            expect = (a[2 * d - i] if i <= 2 * d else 0) + (
                1 - Q(1, d) if i == 1 else 0
            )
            assert value == expect, (d, i, value, expect)
    print("all reciprocal kernel corners verified through d =", limit)


central()
corners(32)
