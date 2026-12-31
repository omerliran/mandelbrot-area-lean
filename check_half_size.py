"""Exact tests for HalfSize. Use Python with python-flint and sympy.

Checks matrix identities and coefficients, with no estimate of the area.
"""

import sympy as sy
from flint import ctx
from flint import fmpq as Q
from flint import fmpq_poly as Poly
from flint import fmpq_series as Series

if not __debug__:
    raise RuntimeError("These tests require Python assertions")


def check_variations():
    i, j, u = sy.symbols("i j u")

    def ratio(r):
        return 1 - u / r**2

    def t(r):
        return (r + 1) * (r + 2) * ratio(r + 1) * ratio(r + 2) / (r + sy.Rational(3, 2))

    a = (
        -1
        + ((i + 1) * ratio(i + 1) + (j + 1) * ratio(j + 1)) / (i + j + 2)
        + u / ((i + 1) * (j + 1))
    )
    b = (
        -1
        + (t(i) + t(j)) / (i + j + 3)
        + 2 * u * (1 - u) * (1 / ((i + 1) * (j + 2)) + 1 / ((i + 2) * (j + 1)))
    )
    assert sy.cancel(a) == 0
    assert sy.cancel(b + (4 * u - 1) ** 2 / ((2 * i + 3) * (2 * j + 3))) == 0
    # The three variables stand for sqrt(a-q), sqrt(a-t), sqrt(a-p).
    x, y, z = sy.symbols("x y z")

    def kernel(a, b):
        return 1 / (2 * a * b * (a + b) ** 2)

    def derivative(e, a):
        return -sy.diff(e, a) / (2 * a)

    h = kernel(x, y)
    e = (
        -derivative((h - kernel(z, y)) / (z**2 - x**2), x)
        - derivative((h - kernel(x, z)) / (z**2 - y**2), y)
        - kernel(x, z) * kernel(z, y)
    )
    assert sy.cancel(e + (derivative(h, x) + derivative(h, y)) / z**2) == 0


def scaled_grams(coeffs, size):
    # The coefficient list represents the normalized exterior map w*(1+...).
    g = {}
    last = 2 * size - 1
    for i in range(1, last + 1):
        for j in range(1, last + 1):
            if (i + j) % 2:
                continue
            g[i, j] = coeffs[(i + j) // 2] + sum(
                Q(k, i) * g[k, col] * coeffs[(i + j - k - col) // 2]
                for k in range(1, i)
                for col in range(1 + (k + 1) % 2, j, 2)
            )
    return [[-2 * g[2 * i + 1, 2 * j + 1] for j in range(size)] for i in range(size)]


def roots(t, size, fixture):
    # Compute the Laurent coefficients of sqrt(t)*g(w/sqrt(t)).
    data = [Series([1])]
    if fixture is not None:
        for r in range(1, 2 * size):
            b = fixture[r - 1] * t**r if r <= len(fixture) else Series([])
            data.append(
                (b - int(r == 1) - sum(data[k] * data[r - k] for k in range(1, r))) / 2
            )
    else:
        # sqrt(t)*psi_(1/t)(w/sqrt(t)) satisfies the dynamical equation.
        for r in range(1, 2 * size):
            b = data[r // 2] * t ** (r // 2) if r % 2 == 0 else Series([])
            data.append(
                (b - int(r == 1) - sum(data[k] * data[r - k] for k in range(1, r))) / 2
            )
    return scaled_grams(data, size)


def sections(g):
    # Each successive Schur complement gives the monic determinant ratio
    # and the (0,0) entry of the inverse. Scaling removes all leading powers.
    n = len(g)
    right = [Series([int(i == 0)]) for i in range(n)]
    logdet = Series([])
    b = Series([])
    logs = [logdet]
    rows = [b]
    for k in range(n):
        pivot = g[k][k]
        assert pivot[0] != 0
        logdet = logdet + (pivot / pivot[0]).log()
        b = b + right[k] ** 2 / pivot
        logs.append(logdet)
        rows.append(b)
        for i in range(k + 1, n):
            factor = g[i][k] / pivot
            right[i] = right[i] - factor * right[k]
            for j in range(k + 1, n):
                g[i][j] = g[i][j] - factor * g[k][j]
        assert b[0] == (k + 1) ** 2
    return logs, rows


def interpolate(samples, degree, *, adjacent=False):
    u = Poly([0, 1])
    value = Poly([])
    base = Poly([1])
    for i, y in enumerate(samples, 1):
        at = (2 * i - 1) ** 2 if adjacent else i * i
        error = y - value(at)
        if i > degree + 1:
            assert error == 0
        else:
            value = value + base * (error / base(at))
            base = base * (u - at)
    return value


def exterior(t, order, fixture):
    if fixture is not None:
        inverse = (t / Series([1] + fixture)).reversion()
        f = 1 / Series(inverse.coeffs()[1:])
        return f.log(), (f - t * f.derivative()).log(), fixture
    # A deep iterate gives log(Phi(c)/c) and the logarithm of
    # the dynamical derivative at the mark c. Differentiate at fixed c.
    p = Poly([0, 1])
    multiplier = Poly([1])
    while p.degree() < 2 * order + 4:
        multiplier = multiplier * p
        p = p * p + Poly([0, 1])
    d = p.degree()
    log_phi = Series(p.coeffs()[::-1]).log() / d
    log_derivative = Series(multiplier.coeffs()[::-1]).log() - (d - 1) * log_phi
    inv = (t * (-log_phi).exp()).reversion()
    return log_phi, log_derivative, (1 / Series(inv.coeffs()[1:])).coeffs()[1:]


def check(order, fixture=None):
    ctx.cap = order + 6
    t = Series([0, 1])
    size = 2 * order + 3
    logs, rows = sections(roots(t, size, fixture))
    log_phi, log_derivative, expected = exterior(t, order, fixture)
    quarter = Q(1, 4)
    for j in range(1, order + 1):
        degree = j if fixture is not None else 2 * j
        d = interpolate([h[j] for h in logs[1:]], degree)
        b = interpolate([h[j] / (i * i) for i, h in enumerate(rows[1:], 1)], degree)
        assert d(quarter) == log_phi[j] / 4 - log_derivative[j] / 8
        assert d.derivative()(quarter) == log_phi[j]
        assert b(quarter) == (-log_phi).exp()[j]
        assert b.derivative()(quarter) == 0
        if j == 1:
            continue
        m = j - 1
        p = interpolate(
            [-((i * i / h) ** m)[j] / m for i, h in enumerate(rows[1:], 1)], degree
        )
        assert p.derivative()(quarter) == 0
        assert p(quarter) == (expected[m] if m < len(expected) else 0)
        if m == 1 and fixture is None:
            assert 2835 * p == Poly([340, 68, 168, -928, 352])
        for kind in ("cofactor", "determinant"):
            vals = []
            for n in range(size):
                q = 2 * n + 1
                if kind == "cofactor":
                    a = (q / (rows[n + 1] - rows[n])) ** m
                else:
                    a = ((logs[n + 1] - logs[n]) * Q(m, q)).exp()
                vals.append(-a[j] / m)
            centered = interpolate(vals, degree, adjacent=True)
            assert centered(0) == p(quarter)
            if m == 1 and fixture is None:
                assert vals[1:3] == ([-48, -3408] if kind == "cofactor" else [20, 492])
    print(
        "fixed germ" if fixture is not None else "quadratic dynamics",
        "passed through order",
        order,
    )


if __name__ == "__main__":
    check_variations()
    check(12)
    check(9, [2, -1, 3, 5, -8, 7, 1, -3, 4])
