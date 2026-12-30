"""Exact finite checks for CompanionTrace.md. Requires python-flint.

These are independent coefficient, determinant and trace calculations.
No numerical approximation of a limiting area is used.
"""

from flint import ctx, fmpq, fmpq_mat as Matrix, fmpq_series as Series


def orbit_series(order):
    x = Series([0, 1])
    p = Series([1])
    d = 1
    while 2 * d - 1 < order:
        p = p * p - (x / 2) ** (2 * d - 1)
        d *= 2
    eta = (p.log() / d).exp()
    return x / (2 * eta)


def exterior(order):
    ctx.cap = order + 5
    y = Series([0, 1])
    B = orbit_series(ctx.cap)
    Q = (-2) / (B.reversion()(-y) / y)
    W = (Q - 1) / y
    return y, Q, W


def square(d, entry):
    return Matrix([[entry(i, j) for j in range(d)] for i in range(d)])


def tr(M):
    return sum(M[i, i] for i in range(M.nrows()))


def section(M, d):
    return square(d, lambda i, j: M[i, j])


def faber(g, x):
    return -x * g.derivative() / g


def dynamic(c, x):
    Q = Series([1])
    for _ in range(ctx.cap.bit_length()):
        Q = (Q(x * x) - c * x * x).sqrt()
    return Q


def check_orbit(c, g, x):
    A = c
    F = faber(g, x)
    Q = dynamic(c, x)
    for n in range(1, 5):
        d = 2**n
        A = A * A + c
        assert F[d] == A
        G = faber(Q - A * x, x)
        for p in range(1, 2 * d - 1):
            assert F[p * d] == G[p]


def check_split(c, b, q):
    size = 20
    A = square(size, lambda i, j: int(i == j + 1) if i else int(j == 0) * c - b[j])
    # Compress the output after each leg. This tests unequal lengths too.
    M = []
    for r in range(10):
        X = A**r
        M.append(square(size, lambda i, j: X[i, j] if i <= r else 0))
    for r in range(10):
        for ell in range(10):
            N = ell + r
            assert tr(M[ell] * M[r]) == q[N] - sum(
                min(k, N - k, ell, r) * b[k] * q[N - k - 1] for k in range(1, N)
            )


def check_matrices(c, x, g, b, q):
    F = faber(g, x)
    for d in range(1, 9):
        E = square(d, lambda i, j: int(i == 0 and j == d - 1))
        T = square(d, lambda i, j: int(i == j + 1) + (b[j - i] if i <= j else 0))
        J = [square(d, lambda i, j: b[l * d + j - i]) for l in range(1, 5)]
        P = J[0].inv()
        U = P * (square(d, lambda i, j: int(i == j)) * c - T)
        V = square(
            d + 1,
            lambda i, j: (
                U[i, j] if i < d and j < d else -P[i, 0] if i < d else int(j == d - 1)
            ),
        )
        A = square(5 * d, lambda i, j: int(i == j + 1) if i else int(j == 0) * c - b[j])
        X = A**d
        for L in range(5):
            m = L * d + 1
            C = section(X, m)
            for p in range(1, L + 1):
                assert tr(C**p) == F[p * d]
            p = L + 1
            D = -sum((d - j) * b[p * d - j] * q[j - 1] for j in range(1, d))
            assert tr(C**p) == F[p * d] - p * D
            if L == 1:
                assert C.det() == J[0].det()
                z = 2 ** (d * (2 * d + 1)) * C.det()
                assert z.denominator == 1 and int(z) % 2 == 1
                assert C.inv().charpoly() == V.charpoly()
            if L == 0:
                continue

            def block(i, j):
                if i >= m:
                    return 0
                return sum(g[i + k + 1] * q[j - k] for k in range(j + 1))

            blocks = [
                square(d, lambda i, j: block(l * d + d - 1 - i, j))
                for l in range(L + 1)
            ]
            assert tr(blocks[0]) == -F[d]
            for p in range(2, L + 2):
                R = sum(b[p * d - j] * q[j - 1] for j in range(1, d + 1))
                D = -sum((d - j) * b[p * d - j] * q[j - 1] for j in range(1, d))
                assert tr(blocks[p - 1]) == R - (D if p <= L else 0)
            for s in map(fmpq, [1, -2, fmpq(1, 3)]):
                H = T + E * s
                G = square(d, lambda i, j: int(i == j))
                for l in range(L):
                    H += J[l] / (s ** (l + 1))
                for l in range(L + 1):
                    G += blocks[l] / (s ** (l + 1))
                assert H.charpoly()(c) == -C.charpoly()(s) / (s ** (m - 1))
                assert C.charpoly()(s) == G.det() * s**m


def check_grid(b):
    # On the unit circle the squared Frobenius norm is the Laurent
    # continuation tr(W(s) W(1/s)^T). Check its overlap counts.
    for d in range(2, 9):
        E = square(d, lambda i, j: int(i == 0 and j == d - 1))
        T = square(d, lambda i, j: int(i == j + 1) + (b[j - i] if i <= j else 0))
        for L in range(1, 6):

            def W(s):
                X = T + E * s
                for ell in range(1, L + 1):
                    X += square(d, lambda i, j: b[ell * d + j - i]) / (s**ell)
                return X

            def coeff(k):
                return 1 if k == -1 else b[k]

            def overlap(p):
                return sum(
                    min(d, max(0, (L + 1 - p) * d - k)) * coeff(k) * coeff(k + p * d)
                    for k in range(-1, (L + 1 - p) * d)
                )

            for s in map(fmpq, [-2, 1, fmpq(1, 3)]):
                expected = overlap(0) + sum(
                    overlap(p) * (s**p + s ** (-p)) for p in range(1, L + 2)
                )
                assert tr(W(s) * W(1 / s).transpose()) == expected


def main():
    x, Q, b = exterior(502)
    check_grid(b)
    assert b[0] == -fmpq(1, 2) and b[1] == fmpq(1, 8)
    for c in map(fmpq, [-2, -1, 0, fmpq(1, 3), 2]):
        g = Q - c * x
        q = 1 / g
        check_orbit(c, g, x)
        check_split(c, b, q)
        check_matrices(c, x, g, b, q)
        print(f"c = {c} passed")
    print("Exact companion checks passed.")


if __name__ == "__main__":
    main()
