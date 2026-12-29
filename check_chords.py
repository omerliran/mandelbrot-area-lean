"""Exact checks of Chords and ChordMoments at t = π/4, 3π/4, n = 0, 1, 2.

Run python check_chords.py with SymPy installed and assertions enabled.
All field operations take place in the cyclotomic field of order 32.
Tests of finite identities do not prove the convergence statements.
"""

from itertools import product
from math import prod

from sympy import QQ

K = QQ.cyclotomic_field(32)
q = K.unit
imag_unit = q**8
one = K.one
zero = K.zero


def root(i):
    return q ** (i % 32)


def times(it):
    return prod(it, start=one)


def conj(z):
    return sum((K.convert(c) * root(-i) for i, c in enumerate(z.to_list()[::-1])), zero)


def abs_sq(z):
    return z * conj(z)


def chords(t, n):
    out = []
    for j in range(n + 1):
        buckets = {}
        for i in range(32):
            if (i * 2**j - t) % 16 == 0:
                word = tuple((i * 2**k - t) % 32 < 16 for k in range(j))
                buckets.setdefault(word, []).append(i)
        assert len(buckets) == 2**j and all(len(b) == 2 for b in buckets.values())
        out += list(buckets.values())
    return out


def det(M):
    A = [row[:] for row in M]
    x = one
    for i in range(len(A)):
        if not A[i][i]:
            k = next((j for j in range(i + 1, len(A)) if A[j][i]), None)
            if not k:
                return zero
            A[i], A[k] = A[k], A[i]
            x = -x
        b = A[i][i]
        x *= b
        for a in A[i + 1 :]:
            ratio = a[i] / b
            for j in range(i, len(A)):
                a[j] -= ratio * A[i][j]
    return x


def weights(C):
    # In the field of 32nd roots of unity use the common-phase determinant formula.
    for bits in product(range(2), repeat=len(C)):
        u = tuple(root(a[b]) for a, b in zip(C, bits))
        h = (
            (-1) ** sum(bits)
            * times(u)
            * times(v - u[i] for i in range(len(u)) for v in u[i + 1 :])
        )
        yield u, h


def P(u, j):
    return sum((a ** (j % 32) for a in u), zero)


def U(u, z):
    return times(one - z / a for a in u)


def check_depth(t, n, old):
    W = root(2 * t)
    C = chords(t, n)
    N = len(C)
    d = N + 1
    for a, b in C:
        h = sum(a < c < e < b for c, e in C)
        assert all((a < c < b) == (a < e < b) for c, e in C)
        assert (b - a) * d == 32 * (h + 1)

    def V(k):
        return [root(a * k) - root(b * k) for a, b in C]

    Vmat = [V(k) for k in range(1, d)]
    D = det(Vmat)
    Wts = list(weights(C))
    assert sum((w for u, w in Wts), zero) == D and D
    X = [-det(Vmat[:i] + [V(-1)] + Vmat[i + 1 :]) / D for i in range(N)]

    def Q(z):
        return one / z + sum((a * z**k for k, a in enumerate(X, 1)), zero)

    def expect(fn):
        return sum((w * fn(u) for u, w in Wts), zero) / D

    y = K.convert(2)
    z = K.convert(3) + imag_unit
    assert expect(lambda u: P(u, -1)) == zero
    assert expect(lambda u: P(u, -1) ** 2) == -X[0] == expect(lambda u: P(u, -2))
    assert expect(lambda u: U(u, z) * U(u, y)) == -z * y * (Q(z) - Q(y)) / (z - y)
    assert expect(lambda u: U(u, z) * conj(U(u, y))) == sum(
        ((z * y) ** i for i in range(d)), zero
    )
    assert expect(lambda u: abs_sq(U(u, W))) == K.convert(d)
    m = expect(lambda u: abs_sq(U(u, W)) * P(u, -1))
    rhs = (
        sum(((d - k) * a * W**k for k, a in enumerate(X, 1)), zero) - (d - 1) * one / W
    )
    assert m == rhs

    def altn(A):
        return times(x - A[i] for i in range(len(A)) for x in A[i + 1 :])

    def interpolant(j, z):
        if j == 0:
            return one
        return one / (z**j) + sum(
            (
                -det(Vmat[:i] + [V(-j)] + Vmat[i + 1 :]) / D * z ** (i + 1)
                for i in range(N)
            ),
            zero,
        )

    def RR(j, z):
        return conj(interpolant(j, conj(z)))

    Z = [z, y, K.convert(-5)]
    Y = [K.convert(-2) + imag_unit, K.convert(4)]
    LL = [1, 0]
    HH = [0, 1, 2]
    MM = [
        [RR(ell, b) for ell in LL] + [b**d * interpolant(h, one / b) for h in HH]
        for b in Y
    ] + [
        [v**d * RR(ell, one / v) for ell in LL] + [interpolant(h, v) for h in HH]
        for v in Z
    ]
    den = (
        altn(Y)
        / times(Y)
        * altn([one / v for v in Z])
        * times(one - b * v for b in Y for v in Z)
    )
    assert det(MM) / den == expect(
        lambda u: times(U(u, v) for v in Z) * times(conj(U(u, conj(b))) for b in Y)
    )
    if old is not None:
        H, A, T = old
        assert abs_sq(D) == 2**d * abs_sq(H) ** 2 * A**2
        assert expect(lambda u: U(u, z) * U(u, -z)) == (one - z**2 / W) * T
    if n < 2:
        table = {
            i: (root(abs(i - 2 * t) // 2) - root(-abs(i - 2 * t) // 2)) / imag_unit
            for i in range(0, 32, 2)
        }

        def absolute(u):
            return times(next(h for i, h in table.items() if a == root(i)) for a in u)

        A = expect(absolute)
        assert A**2 == abs_sq(A)
        T = expect(lambda u: absolute(u) * U(u, z**2)) / A
        old = D, A, T
    print("ok", t, n, len(Wts), flush=True)
    return old


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for angle in (4, 12):
        previous = None
        for depth in range(3):
            previous = check_depth(angle, depth, previous)
