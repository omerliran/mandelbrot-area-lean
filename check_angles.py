"""Exact coefficient checks for TwoAngles.md and LagFilter.md. Python 3.10+ and python-flint 0.9.0."""

from math import comb

from flint import fmpq as Q
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("Please enable assertions.")


def central(n):
    return Q(comb(2 * n, n), 4**n)


def root(n):
    return -central(n) / (2 * n - 1)


def angle_series(depth):
    """Compute C,G and log G from the graph equation."""
    x = Poly([0, 1])
    g, c, u = [x**0], [Q(1)], [Poly([])]
    for j in range(1, depth + 1):
        a = Poly([])
        for r in range(j):
            for l in range(j - r + 1):
                a += g[r][l] * root(j - r - l) * x ** (2 * (j - r))
        c.append(a(1))
        h, rem = divmod(a - x * c[j], 1 - x)
        assert not rem
        g.append((h - sum(g[i] * g[j - i] for i in range(1, j))) * Q(1, 2))
        u.append(g[j] - sum(i * u[i] * g[j - i] for i in range(1, j)) * Q(1, j))
        assert g[j].degree() == 2 * j - 1
        assert u[j][1] == -c[j] / 2
    return g, c, u


def power(f, n):
    """Return f to an integer power, ignoring orders beyond the input list."""
    result = [Poly([1])] + [Poly([]) for _ in f[1:]]
    for _ in range(n):
        result = [
            sum(result[i] * f[j - i] for i in range(j + 1)) for j in range(len(f))
        ]
    return result


def diagonal(b, g, c, u):
    """Compute y^b P_b by the finite sum, independently of the diagonal coefficients."""
    y = Poly([0, 1])
    ratio = []
    for j in range((b + 1) // 2):
        ratio.append(g[j](y * y) - sum(c[i] * ratio[j - i] for i in range(1, j + 1)))
    p = Poly([])
    for q in range(1, b + 1, 2):
        i = (b - q) // 2
        p -= (
            Q(1, 2 * q)
            * y ** (b - q)
            * (1 - y * y) ** ((q - 1) // 2)
            * power(ratio[: i + 1], q)[i]
        )
    assert p.degree() <= b + max(-1, 2 * b - 5)
    # Verify both the unique negative power and the long positive tail.
    sqrt = sum(root(i) * y ** (2 * i) for i in range(len(u)))
    h = p * sqrt
    for j in range(len(u)):
        k = 2 * j - b
        exact = Q(-1, 2 * b) if j == 0 else (u[j][k] if k > 0 else 0)
        assert h[2 * j] == exact
    j = (b + 1) // 2
    assert (p * p * (1 - y * y))[2 * b + 2] == u[j][1] ** 2 - u[b + 1][b + 2] / b
    r, rem = divmod((1 - y * y) * y * p.derivative() - y * y * p, y**b)
    assert not rem and r[0] == 0
    assert r[1] == -j * c[j] and (r * r)[2] == j * j * c[j] ** 2
    return r


def mixed_phase(g, c):
    """Test the two undamped factors of LagFilter §10 from dynamical polynomials."""
    n = len(g) - 1
    x = Poly([0, 1])
    # First compute p_{2k+1} as polynomials in the parameter.
    p = [x * Q(-1, 2)]
    for k in range(1, n):
        rhs = p[k // 2] if k % 2 else Poly([])
        p.append((rhs - sum(p[j] * p[k - 1 - j] for j in range(k))) * Q(1, 2))
    # f[k] = s^(k+1) p_{2k+1}(C(s)/s) to order n.
    cp = [x**0]
    for j in range(n):
        cp.append((cp[-1] * Poly(c)).truncate(n + 1))
    f = [
        sum(p[k][j] * x ** (k + 1 - j) * cp[j] for j in range(k + 2)).truncate(n + 1)
        for k in range(n)
    ]
    for j in range(n):
        y = -2 * sum(f[k][j - k] * x ** (2 * k) for k in range(j + 1))
        first = c[j + 1] + x * y * Q(1, 2)
        graph = (1 - x) * sum(g[i] * g[j + 1 - i] for i in range(j + 2))
        assert -x * first == graph
        assert first(1) == 0 and y(1) == -2 * c[j + 1]
        assert first(x) + first(-x) == 2 * c[j + 1]
        assert y(x) == y(-x)


def main():
    g, c, u = angle_series(48)
    for b in range(1, 24, 2):
        diagonal(b, g, c, u)
    mixed_phase(g, c)
    print(
        "Odd diagonals through b=23 and graph and phase coefficients through j=48 passed."
    )


if __name__ == "__main__":
    main()
