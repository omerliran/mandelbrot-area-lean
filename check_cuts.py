"""Exact checks for LinearCuts, FiniteCuts and PairLog. Use Python 3.10+."""

from fractions import Fraction as Q
from itertools import product
from math import gcd


def square(a):
    return [sum(a[j] * a[k-j] for j in range(k+1)) for k in range(len(a))]


def subtract_shift(a, b, k):
    return [v - (b[j-k] if j >= k else 0) for j, v in enumerate(a)]


def radical(a, sign=1):
    assert a[0] == 1
    b = [Q(1)]
    for k in range(1, len(a)):
        b.append((a[k] - sum(b[j] * b[k-j] for j in range(1, k))) / 2)
    return [sign * v for v in b]


def critical_orbit(n):
    # Determine A=x Psi(1/x) from the autonomous forward iteration.
    a = [Q(1)]
    for k in range(1, n+1):
        a.append(Q(0))
        u, d = a, 1
        while 2*d-1 <= k:
            u = [
                v + (a[j-2*d+1] if j >= 2*d-1 else 0)
                for j, v in enumerate(square(u))
            ]
            d *= 2
        a[k] = -u[k] / d
    return a


def finite_diagonals(n):
    # U[m,j] = W^(-2^j) Y_m(W^(2^j),W) with x=1/W.
    # Once 2^(j+1)-1 > n this is 1 at the given precision.
    one = [Q(1)] + [Q(0)] * n
    width = n.bit_length()
    u = [one] * (width+1)
    yield u[0]
    for _ in range(n):
        u = [
            radical(subtract_shift(u[j+1], u[0], 2**(j+1)-1))
            for j in range(width)
        ] + [one]
        yield u[0]


def check_finite():
    n = 20
    a = critical_orbit(n)
    assert a[:3] == [1, -Q(1, 2), Q(1, 8)]
    diag = list(finite_diagonals(n))
    for m, b in enumerate(diag):
        assert b[:m+1] == a[:m+1]
        if m < n:
            assert b[m+1] - a[m+1] == Q((-1)**m, 2**(m+1))

    # z=i/w. The normalized terminal-zero roots -z B_m obey
    # b^2=A_{m-1}(-z^2)-z b_child.
    order = 12
    roots = [[Q(0)] * (order+1)]
    for m in range(1, 9):
        c = [Q(0) if j % 2 else diag[m-1][j//2] * (-1)**(j//2)
             for j in range(order+1)]
        roots = [radical(subtract_shift(c, child, 1), sign)
                 for sign in (1, -1) for child in roots]
        sums = list(map(sum, zip(*(square(b) for b in roots))))
        assert sums == [2**m * v for v in c]


def signs(u, t, depth):
    result = []
    for _ in range(depth):
        angle = (u-t) % 1
        assert angle not in (0, Q(1, 2))
        result.append(1 if angle < Q(1, 2) else -1)
        u = (2*u) % 1
    return tuple(result)


def check_coding():
    # Exact angles in turns. All lifts of a generic terminal angle.
    for depth in range(1, 9):
        d = 2**depth
        for j in range(12):
            t = Q(j, 12)
            labels = set()
            for h in range(d):
                u = (h + Q(1, 13)) / d
                b = signs(u, t, depth)
                assert signs(-u, Q(1, 2)-t, depth) == b
                assert signs(u+Q(1, 2), t, depth) == (-b[0],) + b[1:]
                assert signs(2*u, t, depth-1) == b[1:]
                labels.add(b)
            assert len(labels) == d


def edge_rank(r, s, p, q):
    n = max(p+r, q+s)
    groups = list(range(n))
    for shift, count in ((r, p), (s, q)):
        for i in range(count):
            a, b = groups[i], groups[i+shift]
            if a != b:
                groups = [a if h == b else h for h in groups]
    return n - len(set(groups))


def check_overlap():
    for r, s in product(range(1, 10), repeat=2):
        g = gcd(r, s)
        for p, q in product(range(13), repeat=2):
            rank = p+q-max(0, min(p-s+g, q-r+g))
            assert edge_rank(r, s, p, q) == rank

    n = 24
    # Subtract proper-period contributions in both indices.
    h = [[4**gcd(i, j) for j in range(1, n+1)] for i in range(1, n+1)]
    for axis in range(2):
        for i in range(1, n+1):
            for j in range(2*i, n+1, i):
                h[j-1] = [a-b for a, b in zip(h[j-1], h[i-1])]
        h = list(map(list, zip(*h)))
    for i in range(n):
        for j in range(n):
            assert (h[i][j] > 0) if i == j else (h[i][j] == 0)
        assert sum(h[k][k] for k in range(i+1) if (i+1) % (k+1) == 0) == 4**(i+1)


if __name__ == "__main__":
    check_finite()
    check_coding()
    check_overlap()
    print("Passed coefficient, branch, coding, overlap and period checks.")
