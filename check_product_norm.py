"""Exact checks for ProductNorm.md using python-flint.

Run beside check_finite_hankel.py. Checks both transpose identities of
(12) on all inputs, including the leading coefficient correction.
The convergence theorem is separate from these finite calculations.
"""

import importlib.util
from pathlib import Path

from flint import fmpq as Q
from flint import fmpq_mat as Mat

spec = importlib.util.spec_from_file_location(
    "finite_hankel", Path(__file__).with_name("check_finite_hankel.py")
)
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)


def dot(X, Y):
    return sum(X[i, j] * Y[i, j] for i in range(X.nrows()) for j in range(X.ncols()))


def check(c, g, d, beta=None):
    n = 2 * d - 1
    labels = range(1 - d, d)
    pos = range(1, d)

    def W(i):
        return Q(d + i, d) if i <= 0 else Q(d, d - i)

    M = base.table(
        labels,
        labels,
        lambda i, j: (
            W(i)
            * (
                base.b(c, j - i)
                + Q(int(beta is None and i == 1 - d and j == d - 1), 2 * d)
            )
            / W(j)
        ),
    )
    U = base.table(
        labels, pos, lambda i, j: W(i) * (int(i == j) if i >= 0 else i * g[-i][j])
    )
    R = (U.transpose() * U).inv() * U.transpose()
    P = U * R
    H = base.identity(n) - P
    assert H * M * P == Mat(n, n)
    A = P * M * P
    D = H * M * H
    B = P * M * H
    gamma = base.table(labels, [0], lambda i, j: W(i) * int(i == 1 - d))
    ell = base.table([0], labels, lambda i, j: int(j == d - 1) / W(j))
    k, other = ell * P, ell * H
    b, h = P * gamma, H * gamma
    u = h.transpose() / dot(h, h)
    v = k.transpose() / dot(k, k)
    X = b * u - v * other - (k * b)[0, 0] * (v * u)
    assert X * h == b and k * X == -other
    Z = B + A * X - X * D

    # Check the transpose maps on the entire space, including the top obstruction.
    def adj_left(E):
        return E * A * (P - v * k) + D * E * v * k

    def adj_right(E):
        return h * u * E * A + (H - h * u) * D * E

    # Sample a spanning family of operator polynomials.
    L = []
    samples = []
    for t in range(n):
        x = Q(t - 2, 4)
        samples.append(x)
        f = base.s / (c - x * base.s)
        F = base.Series([(1 - i) * c[i] for i in range(base.ctx.cap)]) / (
            c - x * base.s
        )
        J = base.table(
            labels, labels, lambda i, j, f=f: W(i) * f[j - i] / W(j) if j > i else 0
        )
        E = H * J * P
        assert E.rank() == 1
        ef = base.table([0], pos, lambda i, j, f=f: f[j]) * R
        ff = H * base.table(
            labels, [0], lambda i, j, F=F: W(i) * F[-i] if i <= 0 else 0
        )
        assert E == ff * ef
        p = x
        if beta is None:
            for _ in range(d.bit_length() - 1):
                p = p * p + x
        else:
            prev = 2
            for _ in range(2, d + 1):
                prev, p = p, x * p - beta * prev
        assert (D - x * H) * ff == -p * h and ef * (A - x * P) == -f[d] * k
        assert base.trace(B * E) == 1 - p * (ef * b)[0, 0] - f[d] * (other * ff)[0, 0]
        assert base.trace(Z * E) == 1
        assert adj_left(E) == x * E - p * (ef * v)[0, 0] * h * k
        assert adj_right(E) == x * E - f[d] * (u * ff)[0, 0] * h * k
        L.append(E.transpose())
    # Verify the polynomial constraints and the normal equations.
    G = base.table(range(n - 1), range(n - 1), lambda i, j: dot(L[i], L[j]))
    inverse = G.inv()
    for degree in (0, 1, n - 2):
        vals = [x**degree if degree else Q(1) for x in samples]
        rhs = Mat([[a] for a in vals[:-1]])
        weights = inverse * rhs
        exact = sum((weights[j, 0] * L[j] for j in range(n - 1)), Mat(n, n))
        assert all(dot(exact, E) == a for E, a in zip(L, vals))
        if degree == 0:
            assert dot(exact, Z - exact) == 0
        assert dot(exact, exact) == (rhs.transpose() * weights)[0, 0]
    print(
        "degree",
        d,
        "Mandelbrot" if beta is None else f"ellipse {beta}",
        "all identities passed",
        flush=True,
    )


if __name__ == "__main__":
    c, _ = base.exterior()
    g = base.grunsky(c)
    for d in [2, 4, 8, 16]:
        check(c, g, d)
    beta = Q(2, 5)
    c = base.one + beta * base.s**2
    g = base.grunsky(c)
    for d in [2, 3, 4, 7, 8, 12, 16]:
        check(c, g, d, beta)
