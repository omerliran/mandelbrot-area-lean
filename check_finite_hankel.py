"""Exact finite checks for FiniteHankel.md. Requires python-flint.

No floating point arithmetic. Neither the rank tests nor the finite
Laurent identities assert convergence. A finite Laurent truncation
is used for the two bilateral trace tests only.
"""
from flint import fmpq as Q, fmpq_series as Series, fmpq_mat as Matrix, ctx

MAX_D = 16
ctx.cap = 4 * MAX_D + 1
s, one, zero = Series([0, 1]), Series([1]), Series([0])
depth = (ctx.cap + 1).bit_length() - 1


def orbit(c, step=None):
    """Return the last normalized iterate and one formal derivative."""
    x = c
    dx = one if step is None else (c if step == 0 else zero)
    for i in range(1, depth + 1):
        power = s ** (2**i - 1)
        source = one if step is None else (c if step == i else zero)
        dx = 2 * x * dx + power * source
        x = x**2 + power * c
    return x, dx


def exterior():
    c = one
    for _ in range(ctx.cap.bit_length() + 1):
        x, dx = orbit(c)
        c = c - (x - one) / dx
    x, dx = orbit(c)
    assert all((x - one)[k] == 0 for k in range(ctx.cap))
    return c, [orbit(c, j)[1] / (c * dx) for j in range(depth + 1)]


def grunsky(c):
    """Logarithmic differentiation of the divided difference."""
    n = MAX_D
    g = [[Q(0) for _ in range(n + 1)] for _ in range(n + 1)]
    for k in range(1, n + 1):
        for r in range(1, n + 1):
            g[k][r] = c[k + r] + sum(
                i * g[i][l] * c[k + r - i - l]
                for i in range(1, k) for l in range(1, r)
            ) / Q(k)
    assert g == [list(row) for row in zip(*g)]
    return g


def table(rows, cols, entry):
    return Matrix([[Q(entry(i, j)) for j in cols] for i in rows])


def identity(n):
    return table(range(n), range(n), lambda i, j: int(i == j))


def b(c, j):
    return Q(0) if j < -1 else c[j + 1]


def verify_lift(c, g, d, responses=None):
    positive = range(1, d)
    modes = range(1 - d, d)
    T = lambda i, j: -i * g[i][j]
    for i in positive:
        assert T(1, i) == -b(c, i)
        for j in positive:
            assert sum(b(c, i - k) * T(k, j) for k in range(1, i + 2)) + b(c, i+j) == sum(
                T(i, k) * b(c, j-k) for k in range(1, j+2)
            )
    z = table(positive, positive, lambda i, j: b(c, j-i))
    big = table(modes, modes, lambda i, j: b(c, j-i))
    bare = table(modes, positive, lambda i, j: int(i == j) if i >= 0 else T(-i, j))
    diff = big * bare - bare * z
    if responses is None:
        # For the ellipse g[k,r] = delta[k,r] beta**k/k.
        assert all(T(i, j) == -int(i == j) * c[2]**i for i in positive for j in positive)
    elif d & (d - 1) == 0:
        assert diff == table(modes, positive,
                            lambda i, j: -Q(int(i == 1-d and j == d-1), 2*d))
        level = d.bit_length() - 1
        for index, row in enumerate(responses):
            for k in range(d):
                source = Q(int(k == d-1) * (int(index == level+1) - int(index == 0)), 2*d)
                assert row[d+k] == source + sum(T(k, r) * row[d-r] for r in positive)
    return big


def trace(matrix):
    return sum(matrix[i, i] for i in range(matrix.nrows()))


def verify_projection(c, g, d, big):
    pos = range(1, d)
    modes = range(1-d, d)

    def column(i, j):
        if i >= 0:
            return int(i == j)
        return Q((d+i)*(d-j)*i, d*d) * g[-i][j]

    B = table(modes, pos, column)
    Bt = B.transpose()
    P = B * (Bt * B).inv() * Bt
    assert P == P.transpose() == P * P
    assert P * B == B
    I = identity(2*d-1)
    L = (I-P) * big.transpose() * P
    assert L * L == Matrix(2*d-1, 2*d-1)
    # Enlarge by the bandwidth on both sides. Off-diagonal blocks
    # vanish outside these padded windows in the bilateral problem.
    width = 2*d-2
    wide = range(1-d-width, d+width)

    def pad(i, j):
        if i in modes and j in modes:
            return P[i+d-1, j+d-1]
        return int(i == j and i >= d)

    proj = table(wide, wide, pad)
    other = identity(len(wide)) - proj
    N = table(wide, wide, lambda i, j: b(c, j-i) if j-i <= width else 0)
    back = other * N.transpose() * proj
    front = other * N * proj
    assert L == table(modes, modes, lambda i, j: back[i-wide.start, j-wide.start])
    assert trace(back.transpose()*back - front.transpose()*front) == (
        1 - sum(k * b(c, k)**2 for k in range(1, width+1))
    )
    x = Q(-1, 3)
    coeff = s / (c - x*s)
    J = table(wide, wide, lambda i, j: coeff[j-i] if 1 <= j-i <= width else 0)
    assert trace(back.transpose() * (other * J * proj) - proj * J * front) == 1


def main():
    actual, rows = exterior()
    for c, responses in [(actual, rows), (one + Q(2, 5) * s**2, None)]:
        g = grunsky(c)
        for d in range(2, MAX_D + 1):
            big = verify_lift(c, g, d, responses)
            if d <= 7 or d in (8, 12):
                verify_projection(c, g, d, big)
    print("Finite Grunsky, lift, step, projection and padded trace identities passed.")


if __name__ == "__main__":
    main()
