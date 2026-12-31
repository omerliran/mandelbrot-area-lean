"""Exact polynomial tests of the finite odd Grunsky recursion.

Requires Python and python-flint. No numerical area calculation is used.
"""

from math import comb

from flint import ctx
from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly
from flint import fmpq_series as Series

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def table(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def gram(p, n, full=False):
    # Direct expansion of the bivariate log, via its first derivative.
    g = {}
    for i in range(1, 2 * n):
        for j in range(1, 2 * n):
            if (i + j) % 2:
                continue
            g[i, j] = p[(i + j) // 2] + sum(
                Q(k, i) * g[k, l] * p[(i + j - k - l) // 2]
                for k in range(1, i)
                for l in range(1 + (k + 1) % 2, j, 2)
            )
    if full:
        return lambda i, j: g.get((i, j), Q(0))
    return table(n, lambda i, j: g[2 * i + 1, 2 * j + 1])


def extend(p, k):
    for j in range(len(p), k + 1):
        value = p[j // 2] if not j % 2 else Poly([])
        p.append((value - sum(p[r] * p[j - r] for r in range(1, j))) / 2)
    return p


def sqrt_series(q):
    p = [Poly([1])]
    for j in range(1, len(q)):
        p.append((q[j] - sum(p[i] * p[j - i] for i in range(1, j))) / 2)
    return p


def lift(base, n, a):
    assert len(base) == (n + 1) // 2

    def g(i, j):
        if i % 2 != j % 2:
            return Poly([])
        if i % 2:
            return base[(i - 1) // 2][(j - 1) // 2]
        return g(i // 2, j // 2) / 2

    q = [Poly([1]), -a] + [
        base[0][j // 2 - 1] if j % 2 == 0 else Poly([]) for j in range(2, n + 1)
    ]
    p = sqrt_series(q)
    u = [Poly([1])]
    f = [Poly([0])]
    for j in range(1, n + 1):
        u.append(-sum(p[k] * u[j - k] for k in range(1, j + 1)))
        f.append(-j * q[j] - sum(q[k] * f[j - k] for k in range(1, j)))
    v = table(n, lambda i, j: -(i + 1 + j) * g(i + 1, j) if j else f[i + 1])
    h = table(n, lambda i, j: sum(p[i - k] * v[k][j] for k in range(i + 1)))
    m = table(n, lambda i, j: sum(u[j - k] * h[i][k] for k in range(j + 1)))
    return table(n, lambda i, j: -m[i][j] / (2 * (i + j + 1))), m, u[:n]


def jacobi(c, a, n):
    # Return the Gram determinant of degrees 0,...,n-1 times pi_n(a).
    r = [0, -c]
    for k in range(1, n // 2 + 1):
        u = r[k] / r[-1]
        r.extend((u, -c - u))
    p, q = Q(1), a
    for j in range(1, n):
        p, q = q, a * q - r[j] * p
    for j in range(1, n):
        q *= r[j] ** (n - j)
    return q


def check_lift():
    c = Poly([0, 1])
    nmax = 18
    p = extend([Poly([1]), -c / 2], 2 * nmax - 1)
    direct = gram(p, nmax)
    for a in (c, Poly([2, -3])):
        q = [Poly([1]), -a] + [
            p[j // 2] if j % 2 == 0 else Poly([]) for j in range(2, 2 * nmax)
        ]
        expected = gram(sqrt_series(q), nmax)
        if a == c:
            assert expected == direct
        for n in range(1, nmax + 1):
            b = (n + 1) // 2
            lifted, m, u = lift([row[:b] for row in direct[:b]], n, a)
            assert lifted == [row[:n] for row in expected[:n]]
            for x in (Q(-2), Q(-7, 3), Q(5, 4)):
                y = a(x)
                h = Mat([[val(x) for val in row] for row in m])
                assert h.det() == jacobi(x, y, n)
                if n & (n - 1) == 0:
                    value, derivative, degree = y, Q(1), 1
                    while degree < n:
                        value, derivative, degree = (
                            value**2 + x,
                            2 * value * derivative,
                            2 * degree,
                        )
                    if value:
                        r = Mat([[v(x)] for v in u])
                        assert (r.transpose() * h.solve(r))[0, 0] == derivative / (
                            degree * value
                        )
    print("Exact polynomial lift and marked checks through size", nmax)


def quadratic_data(n, order):
    x = Series([0, 1])
    c = Poly([0, 1])
    v = c
    while v.degree() < 2 * order + 4:
        v = v * v + c
    r = (-Series(v.coeffs()[::-1]).log() / v.degree()).exp()
    # x = 1/c, s=1/Phi(c), r=s/x. The series for sqrt(x) psi_c(w/sqrt(x)).
    p = [Series([1]), Series([Q(-1, 2)])]
    for j in range(2, 2 * n):
        d = x ** (j // 2) * p[j // 2] if not j % 2 else Series([])
        p.append((d - sum(p[k] * p[j - k] for k in range(1, j))) / 2)
    return (
        r,
        gram(p, n),
        gram([p[j] * (x * r**2) ** j for j in range(2 * (order + 2))], order + 2, True),
    )


def sections(r, o, t):
    n = len(o)
    # Drop factors sqrt(ij), which leave the first inverse entry and ratios intact.
    a = table(n, lambda i, j: -(1 + 2 * t * (i + j + 1)) * o[i][j])
    right = [Series([int(i == 0)]) for i in range(n)]
    q = Series([])
    d = Series([1])
    values = []
    for k in range(n):
        pivot = a[k][k]
        assert pivot[0]
        d = d * pivot
        q = q + right[k] ** 2 / pivot
        values.append((q / r, d))
        for i in range(k + 1, n):
            z = a[i][k] / pivot
            right[i] -= z * right[k]
            for j in range(i, n):
                a[i][j] = a[i][j] - z * a[k][j]
                a[j][i] = a[i][j]
    return values


def solve_kernel(e, t, m):
    n = 2 * m
    w = [Q(k * comb(2 * k, k), 4**k) for k in range(1, n + 1)]
    k = table(n, lambda i, j: w[i] * w[j] / (i + j + 2))
    b = table(n, lambda i, j: (1 - 2 * t * (i + j + 2)) * e(i + 1, j + 1))
    a = table(
        n, lambda i, j: Series([int(i == j)]) + sum(k[i][l] * b[l][j] for l in range(n))
    )
    rhs = [Series([u]) for u in w]
    d = Series([1])
    for i in range(n):
        h = a[i][i]
        d = d * h
        rhs[i] /= h
        for j in range(i + 1, n):
            a[i][j] /= h
        for r in range(n):
            if r != i:
                z = a[r][i]
                rhs[r] -= z * rhs[i]
                for j in range(i + 1, n):
                    a[r][j] -= z * a[i][j]
    return Q(1, 2) + 2 * sum(
        w[i] * b[i][j] * rhs[j] for i in range(n) for j in range(n)
    ), d


def check_interpolation(m=4):
    degree = 3 * m + 2
    n = 2 * (degree + 3)
    ctx.cap = m + 2
    r, o, e = quadratic_data(n, m)
    baseline = sections(r, o, Q(0))
    det0 = solve_kernel(e, Q(0), m)[1]
    for t in (Q(1, 4), Q(1), Q(-1, 3), Q(2, 7)):
        source = sections(r, o, t)
        for i, (row, _) in enumerate(source, 1):
            u = i * i
            b = t / (1 + 2 * u * t)
            a = (1 - 4 * u) * (Q(1, 3) - b)
            expected = u * (
                (1 + 4 * t) * a**2 + (4 * t - 1) * b**2 + 8 * (-1) ** i * t * a * b
            )
            assert row[1] == expected
        mass, det = solve_kernel(e, t, m)
        qstar = Q(1, 2) - t / (1 + t * mass)
        dstar = (1 + t * mass) * det / det0
        for start in (1, 2):
            for mode, target in enumerate((qstar, dstar)):
                for j in range(m + 1):
                    base = Poly([1])
                    value = Poly([])
                    for i in range(start, n + 1, 2):
                        u = i * i
                        y = source[i - 1][mode]
                        if mode:
                            y = y / baseline[i - 1][1]
                        z = y[j] * (1 + 2 * u * t) ** (j + 1)
                        diff = z - value(u)
                        if base.degree() > 3 * j + 2:
                            assert diff == 0
                        else:
                            value += base * (diff / base(u))
                            base *= Poly([-u, 1])
                    assert value(Q(1, 4)) == target[j] * (1 + t / 2) ** (j + 1), (
                        t,
                        start,
                        mode,
                        j,
                    )
    print("Both parities and both deformation identities through order", m)


if __name__ == "__main__":
    check_lift()
    check_interpolation()
