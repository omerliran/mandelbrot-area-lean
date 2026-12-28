"""Exact interpolation check for higher reciprocal-multiplier traces.

Requires python-flint.  Each parameter evaluation is in Q.  For degree
D=2^n, the difference of the two expressions, after clearing denominators
by D_n^(k+h-2) P_(n-1)^(n(k-1)), is a polynomial of degree less than

    (D-1)(k+h-2) + (D/2)n(k-1).

Both expressions tend to zero at infinity.  The degree bound is explained
in the accompanying proof.  Positive integer parameters avoid every pole.
"""

from itertools import permutations
from math import prod

from flint import ctx, fmpq_poly as Q, fmpq_series as Series


def coefficient_bound(n, k):
    degree, h = 2**n, k // 2
    return (degree - 1) * (k + h - 2) + (degree // 2) * n * (k - 1)


def fixed_traces(c, steps, order):
    """Exact sums of powers of the inverse derivative in the fixed algebra."""
    x = Q([0, 1])
    g = x
    out = {}
    for n in range(1, steps + 1):
        g = g*g + c
        a = g - x
        der = g.derivative()
        gcd, inverse, _ = der.xgcd(a)
        assert gcd == 1 and (inverse * der) % a == 1
        # Lagrange interpolation: Tr(H) = [x^(D-1)] (A' H mod A).
        z = a.derivative()
        total = 0
        for k in range(2, order + 1):
            z = (z * inverse) % a
            total += z[a.degree() - 1]
            out[n, k] = total
    return out


def determinant(matrix, limit):
    h = len(matrix)
    result = Q([])
    for indices in permutations(range(h)):
        inversions = sum(x > y for i, x in enumerate(indices)
                         for y in indices[i+1:])
        term = prod((matrix[i][j] for i, j in enumerate(indices)), start=Q([1]))
        result += (-1)**inversions * term.truncate(limit)
    return result


def determinant_trace(c, steps, k):
    """The matrix in the germ variable v, with a separate determinant in t."""
    h = k // 2
    rows = [[[int(i == j)] for j in range(h)] for i in range(h)]
    x = Series([c, 1])
    d = Series([1])
    for _ in range(steps):
        d *= 2*x
        z = Series([1]) / (d**(k-1))
        for i in range(h):
            for j in range(h):
                rows[i][j].append(z[j])
            z *= x*x
        x = x*x + c
    polynomial = determinant([[Q(v) for v in row] for row in rows], steps + 1)
    assert polynomial[0] == 1
    return polynomial.derivative(), polynomial


def check(steps=5, order=8):
    ctx.cap = order // 2
    count = coefficient_bound(steps, order)
    for c in range(1, count + 1):
        traces = fixed_traces(c, steps, order)
        for k in range(2, order + 1):
            # Check S' = S * sum_n (trace sum at n) t^(n-1).
            derivative, s = determinant_trace(c, steps, k)
            rhs = Q([traces[n, k] for n in range(1, steps + 1)])
            assert derivative == (s * rhs).truncate(steps), (c, k)
    print("Verified n through", steps, "and k through", order,
          "at", count, "rational parameters.")


if __name__ == "__main__":
    check()
