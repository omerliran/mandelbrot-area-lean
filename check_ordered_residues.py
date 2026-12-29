"""Exact finite tests for the ordered residue formulas. Python 3.10+ and SymPy."""

import sympy as sp

x = sp.Symbol("x")
I = sp.I


def sign(x):
    return (x > 0) - (x < 0)


def test_geometry(d):
    # A conjugation-symmetric list with no real roots and no metric assumptions.
    positive = [sp.Integer(j) + I * (j * j + 2) for j in range(d // 2)]
    roots = positive + [z.conjugate() for z in reversed(positive)]
    p = sp.Poly(sp.prod(x - z for z in roots), x, domain=sp.QQ)
    lam = sp.Matrix([sp.cancel(1 / p.diff().eval(z)) for z in roots])
    assert sum(lam) == 0
    v = sp.Matrix(d, d, lambda j, k: sp.expand(lam[j] * roots[j] ** k))
    h = sp.Matrix(d, d, lambda j, k: -I * sign(int(k) - int(j)))
    r = sp.diag(*[(-1) ** j for j in range(d)])
    assert h * r * h == -r
    e = sp.eye(d) - sp.ones(d) / d
    hc = e * h * e
    assert hc * r * hc == -r + (r * sp.ones(d) + sp.ones(d) * r) / d
    g = (v.H * h * v).applyfunc(sp.expand)
    assert g.is_symmetric()
    ki = (-I * v.T * r * v).applyfunc(sp.expand)
    k = ki.inv()
    assert g * k * g == ki
    gc = (v.H * hc * v).applyfunc(sp.expand)
    assert (gc * k * gc)[0, 0] == ki[0, 0]
    assert gc[0, 0] == g[0, 0]
    polygon = [sum(lam[:j, 0]) for j in range(d)]
    area = sum(sp.im(z.conjugate() * w) for z, w in zip(polygon, lam)) / 2
    assert g[0, 0] == 4 * area


def test_convolution(d):
    # For positive target the first and midpoint labels are fixed by conjugation.
    h = [sp.Integer(j) + I * (j**2 - 3 * j + 7) for j in range(1, d // 2)]
    a = [sp.Integer(3)] + h
    a += [3 - 2 * sp.re(sum(a))] + [z.conjugate() for z in reversed(h)]
    assert sum(a) == 0
    p = sp.Poly.from_list(a[::-1], x, extension=I)
    b = p * p
    total = sum(
        sp.im(a[j].conjugate() * a[k]) for j in range(d) for k in range(j + 1, d)
    )
    assert total == -sp.im(sum(b.nth(j) for j in range(d)))


def poly(p):
    return sp.Poly(p, x, domain=sp.QQ)


def coeff(q, d, n):
    # b_n = -[c^-1] P(c)^(n/d) / n, from formal reversion.
    r = [sp.S.One]
    s = sp.Rational(n, d)
    for j in range(1, n + 2):
        m = sum(
            ((1 + s) * k - j) * q.nth(d - k) * r[j - k] for k in range(1, min(d, j) + 1)
        )
        r.append(m / j)
    return -r[-1] / n


def basis_and_kernel(m):
    d, n = 2**m, 2 ** (m - 1)
    z = poly(x)
    p = z
    for _ in range(m):
        prev, p = p, p * p + z
    b = [-p.nth(d - 1) / d] + [coeff(p, d, k) for k in range(1, 3 * n)]
    f = [poly(0), poly(1)]
    for k in range(1, 3 * n):
        f.append(z * f[k] - sum((b[j] * f[k - j] for j in range(k)), poly(0)))
    assert n * f[n] == prev.diff()
    assert d * f[d] == p.diff()

    # Form the first two terms in ordinary monomials before projecting to f_i.
    size = 3 * n

    def col(v):
        return sp.Matrix([v.nth(i) for i in range(size)])

    g = [col(v) for v in f]
    w0, w1 = sp.zeros(size), sp.zeros(size)
    for j in range(1, n):
        w0 += d * g[j] * g[n - j].T
        h = col(p * f[j])
        w1 += d * (h * g[n - j].T + g[n - j] * h.T)
    for j in range(1, 3 * n):
        w1 -= d * g[j] * g[3 * n - j].T
    assert w1[d:, :].is_zero_matrix and w1[:, d:].is_zero_matrix
    v = sp.Matrix.hstack(*g[1 : d + 1])[:d, :]
    inv = v.inv()
    return b, inv * w0[:d, :d] * inv.T, inv * w1[:d, :d] * inv.T


def test_iterate(m):
    b, n0, n1 = basis_and_kernel(m)
    d, n = 2**m, 2 ** (m - 1)
    assert n0 == sp.Matrix(d, d, lambda i, j: d if i + j + 2 == n else 0)
    assert n1[0, d - 2] == -d * b[n - 1]
    # All cotangents in the same exact cyclotomic ring.
    mod = poly(x**n + 1)
    v = poly(x ** (n // 2))
    cot = [poly(0)]
    for j in range(1, d):
        w = poly(x**j)
        cot.append((v * (w + 1) * sp.invert(w - 1, mod)).rem(mod))
    # All possibly contributing powers of L from the Fourier formula.
    u = {1: sp.S.One, 0: sp.S.Zero, **{-j: -j * b[j] for j in range(1, d + 1)}}
    rows = [{} for _ in range(d + 1)]
    for j in range(1, d):
        r = rows[j]
        for k in range(j - 2 * d, j + 1, d):
            if k not in u or j + k < -2:
                continue
            r[j + k] = cot[j].mul_ground((-1) ** ((j - k) // d) * u[k] / d)
        r[-2] = r.get(-2, poly(0)) + cot[1].mul_ground(u[-1] * b[j] / d)
    total = poly(0)
    for order, mat in enumerate((n0, n1)):
        part = poly(0)
        for (i, j), coeffij in mat.todok().items():
            for power, y1 in rows[i + 1].items():
                y2 = rows[j + 1].get(order * d - power)
                if y2 is not None:
                    part += (y1 * y2).mul_ground(coeffij)
        total += part
    target = -sum(u[k] * u[-n - k] for k in range(-n - 1, 2)) / d
    assert total.rem(mod) == poly(target)


def pairing(a, b):
    return -I * sum(
        a[j].conjugate() * b[k] - a[k].conjugate() * b[j]
        for j in range(len(a))
        for k in range(j + 1, len(a))
    )


def test_order():
    # The equal-base-index correction to the interleaved pairing in (17).
    for d, k in [(3, 1), (4, 3), (5, 4)]:
        a = [
            [sp.Integer(j + r**2) + I * (j * r + 1) for j in range(d)] for r in range(k)
        ]
        b = [
            [sp.Integer(j**2 - r) + I * (2 * j + r) for j in range(d)] for r in range(k)
        ]

        def interleave(g):
            return [entry for row in zip(*g) for entry in row]

        cross = sum(pairing(u, v) for u in a for v in b)
        same = sum(pairing(u, v) for u, v in zip(zip(*a), zip(*b)))
        assert sp.expand(pairing(interleave(a), interleave(b)) - cross - same) == 0


if __name__ == "__main__":
    for d in (4, 6, 8):
        test_geometry(d)
        test_convolution(d)
    test_order()
    for m in (3, 4, 5):
        test_iterate(m)
    print(
        "Ordered polygons and exact inverse checks passed. Two-term cancellation passed through critical degree 32."
    )
