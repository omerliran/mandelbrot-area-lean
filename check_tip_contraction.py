"""Two independent upward bounds for the coefficients in TipContraction.

All polynomial operations use integer arithmetic. Run with Python 3 without
optimization, so that the inequalities and packing checks are active.
"""


def verify_by_derivatives():
    N = 6000
    D = 1 << 64

    def up(a, b):
        return (a + b - 1) // b

    def conv(a, b, n):
        def pack(v):
            assert len(v) <= N + 1 and all(0 <= x < 1 << 88 for x in v)
            return int.from_bytes(
                b"".join(x.to_bytes(24, "little") for x in v), "little"
            )

        prod = pack(a) * pack(b)
        raw = prod.to_bytes(24 * (len(a) + len(b)), "little")
        assert n <= len(a) + len(b)
        return [
            up(int.from_bytes(raw[j : j + 24], "little"), D)
            for j in range(0, 24 * n, 24)
        ]

    L = [0] * (N + 1)
    b = [0, D // 2] + [0] * (N - 1)
    j, d = 0, 1
    while d <= N:
        assert not any(b[:d])
        c = [D] + [0] * (d - 1)
        while len(c) <= N:
            r = len(c)
            n = min(2 * r, N + 1)
            w = conv(b[:n], c, n)[r:n]
            c += conv(c[: n - r], w, n - r)
        g = conv([k * x for k, x in enumerate(b)], c, N + 1)
        L = [x + up(y, 1 << (j + 1)) for x, y in zip(L, g)]
        c[0] = 0
        b = [0] + [up(x, 2) for x in conv(c, c, N)]
        j, d = j + 1, 2 * d + 1
    h = [0, D // 2]
    for k in range(1, N):
        h.append(up(sum(x * y for x, y in zip(L[1 : k + 1], h[:0:-1])), k * D))
    g = [0]
    for k in range(1, N + 1):
        g.append(k * h[k] + up(sum(x * y for x, y in zip(h[1:k], g[:0:-1])), D))
    assert g[1] == g[2] == D // 2 and 2 * max(g[3:]) < D
    print(N, 2 * max(g[3:]), D)


def verify_by_fractional_powers():
    # Independent upper certificate. Nonnegative triangular equations, exact convolution.
    N = 6000
    D = 1 << 80

    def ceildiv(x, y):
        return -((-x) // y)

    def multiply(A, B, n):
        # Exact product before rounding. Binary slots, checked by total mass.
        assert all(a >= 0 for a in A) and all(b >= 0 for b in B)
        assert sum(A) * sum(B) < 2**224

        def integer(V):
            return int.from_bytes(
                b"".join(v.to_bytes(28, "little") for v in V), "little"
            )

        w = integer(A) * integer(B)
        by = w.to_bytes(28 * (len(A) + len(B)), "little")
        return [int.from_bytes(by[28 * i : 28 * i + 28], "little") for i in range(n)]

    def roundedprod(A, B):
        return [ceildiv(x, D) for x in multiply(A, B, N + 1)]

    def series(B, d):
        # d>0 -> (1-B)^(-1/d), d==0 -> 1/(1-B).
        z = [0] * (N + 1)
        z[0] = D
        agg = [0] * (N + 1)

        def solve(l, r):
            if r == l + 1:
                if l:
                    z[l] = ceildiv(agg[l], D * (d * l if d else 1))
                return
            mid = (l + r) // 2
            solve(l, mid)
            if d:
                x = multiply([z[i] * d * i for i in range(l, mid)], B[: r - l], r - l)
                y = multiply(z[l:mid], [B[j] * j for j in range(r - l)], r - l)
                for i in range(mid, r):
                    agg[i] += x[i - l] + y[i - l]
            else:
                x = multiply(z[l:mid], B[: r - l], r - l)
                for i in range(mid, r):
                    agg[i] += x[i - l]
            solve(mid, r)

        solve(0, N + 1)
        return z

    B = [0, D // 2] + [0] * (N - 1)
    h = B[:]
    d = 2
    while d - 1 <= N:
        assert all(b == 0 for b in B[: d - 1])
        H = series(B, d)
        h = roundedprod(h, H)
        if 2 * d - 1 <= N:
            x = series(B, 0)
            x[0] = 0
            B = [0] + [ceildiv(t, 2) for t in roundedprod(x, x)[:-1]]
        d *= 2
    T = series(h, 0)
    g = roundedprod([i * h[i] for i in range(N + 1)], T)
    assert g[1] == g[2] == D // 2 and all(0 < 2 * x < D for x in g[3:])
    print(N, D, 2 * max(g[3:]), g.index(max(g[3:])), D - 2 * max(g[3:]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O. The checks require assertions.")
    verify_by_derivatives()
    verify_by_fractional_powers()
