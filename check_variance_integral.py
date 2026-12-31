"""Formal center expansion for the variance integral. Requires python-flint.

All operations on coefficients are exact. No area value is approximated.
"""

from functools import cache
from math import comb, factorial

from flint import ctx
from flint import fmpq as Q
from flint import fmpq_series as Series


@cache
def root(i, m):
    """[v^m](sqrt(1+v)-1)^i by Lagrange inversion."""
    if i == 0:
        return int(m == 0)
    if m < i:
        return 0
    return Q(i * (-1) ** (m - i) * comb(2 * m - i - 1, m - i), m * 2 ** (2 * m - i))


@cache
def branch(a, i):
    # Expand (sqrt(1+u-c*x) - 1)^i through degree a.
    return [
        (j, l, (-1) ** l * root(i, j + l) * comb(j + l, l))
        for j in range(a + 1)
        for l in range(a + 1 - j)
        if root(i, j + l)
    ]


@cache
def average(a, b, i, j, k):
    """[c^a d^b x^0] x^k U(c,x)^i U(d,1/x)^j."""
    if i == j == 0:
        return int(a == b == k == 0)
    if i > a or j > b or k % 2:
        return 0
    if i == 0 and a:
        return 0
    if j == 0 and b:
        return 0
    if (a, i) < (b, j):
        return average(b, a, j, i, -k)
    out = Q(0)
    for p, l, C in branch(a, i):
        for q, m, D in branch(b, j):
            if k == 0 and p == i and q == j and l == m == 0:
                continue
            out += C * D * average(a - l, b - m, p, q, k // 2 + l - m)
    if k == 0:
        out /= Q(1) - Q(1, 2 ** (i + j))
    return out


def orbit_moments(order):
    # The critical orbit stabilizes coefficientwise at its attracting fixed point.
    ctx.cap = order + 1
    c = Series([0, 1])
    p = [c]
    for n in range(order):
        p.append(p[-1] ** 2 + c)
    assert all(p[order][i] == p[order - 1][i] for i in range(order + 1))
    return {
        k: sum(p[r] ** k / 2 ** (r + 1) for r in range(order)) + p[-1] ** k / 2**order
        for k in range(1, order + 1, 2)
    }


def vector(n, moments):
    # [c^n] sum_{q odd} L_q(c) x^q represented by x^k [c^a]U^i.
    for k in range(1, n + 1, 2):
        for p in range(k, n + 1):
            u = moments[k][p] / k
            if not u:
                continue
            for i in range(1, n - p + 1) if p < n else [0]:
                yield n - p, i, k, (-1) ** i * comb(k + i - 1, i) * u


def scalar(x, y):
    return sum(
        C * D * average(a, b, i, j, k - l) for a, i, k, C in x for b, j, l, D in y
    )


def metric(order):
    moments = orbit_moments(order)
    vs = [list(vector(n, moments)) for n in range(1, order + 1)]
    # V=2v/(c*cbar), constant coefficient one
    return {(i, j): scalar(u, v) for i, u in enumerate(vs) for j, v in enumerate(vs)}


def convolution(X, Y, N):
    Z = {}
    for (i, j), x in X.items():
        for (k, l), y in Y.items():
            if i + k < N and j + l < N:
                key = (i + k, j + l)
                Z[key] = Z.get(key, 0) + x * y
    return Z


def laplace(N):
    V = metric(N)
    assert V.pop((0, 0)) == 1
    ans = [Q(0) for _ in range(N)]
    P = {(0, 0): 1}
    for i in range(2 * N - 1):
        for m in range(N):
            ans[m] += (
                (-1) ** i
                * comb(m + i, i)
                * P.get((m, m), 0)
                * 2 ** (m + 1)
                * factorial(m)
            )
        P = convolution(P, V, N)
    return ans


def main():
    V = metric(3)
    assert [[V[i, j] for j in range(3)] for i in range(3)] == [
        [1, Q(1, 2), Q(1, 2)],
        [Q(1, 2), Q(7, 12), Q(59, 84)],
        [Q(1, 2), Q(59, 84), Q(356, 315)],
    ]
    coeffs = laplace(8)
    assert coeffs[:3] == [2, Q(4, 3), Q(-916, 105)]
    assert all(x != 0 for x in coeffs)
    assert -1719 < coeffs[7] / factorial(7) < -1718
    for i, c in enumerate(coeffs, 1):
        print(f"C_{i} = {c}")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
