"""Exact checks of the step observables and polynomial deconvolution.

Use Python 3.9+ without -O. The tests do not use an area approximation.
"""

from fractions import Fraction as Q
from math import comb, factorial

from check_laplace_step import inverse, mul, power_coeff, successor
from check_heat_system import (
    add, amplitudes, data, deriv, dot, ident, mat, mm, poly,
)


def evaluate(p, c):
    """Polynomial at a matrix, via the critical quotient."""
    n = len(c)
    a = mat(n, lambda i, j: Q(0))
    for x in reversed(p):
        a = add(mm(a, c), ident(n), x)
    return a


def inverse_step_coefficient(h, e, k):
    """Direct inverse variation by a single residue at infinity."""
    d = len(h) - 1
    size = k+1+len(e)-1-d
    return sum((x * power_coeff(h, Q(k, d)-1, size-i)
                for i, x in enumerate(e[::-1]) if i <= size), Q(0)) / d


def solve(a, b):
    rows = [p[:] + [x] for p, x in zip(a, b)]
    for i in range(len(a)):
        pivot = next(j for j in range(i, len(a)) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j, r in enumerate(rows):
            if j != i:
                rows[j] = [x-r[i]*y for x, y in zip(r, rows[i])]
    return [row[-1] for row in rows]


def check_depth(depth, count):
    # h is descending, the other polynomial lists are ascending.
    h = [1, 0]
    orbits = []
    for _ in range(depth):
        orbits.append(h[::-1])
        h = successor(h)
    d = len(h)-1
    _, m, c = data(h)
    assert evaluate(h[::-1], c) == m
    e = [[0, 1]]
    for p in reversed(orbits):
        e.insert(0, [2*x for x in mul(e[0], p)])
    assert poly(*[(1, v) for v in e]) == [0] + deriv(h[::-1])
    matrices = [evaluate(v, c) for v in e]
    total = mat(d-1, lambda i, j: Q(0))
    for x in matrices:
        total = add(total, x)
    assert not any(map(any, total))

    amps = amplitudes(m, count)
    for j in range(1, d):
        p = Q(j, d)
        # All entries here have the common factor Gamma(1+p) removed.
        factor = gamma = Q(1)
        for k, block in enumerate(amps):
            col = [row[j-1] for row in block]
            u = [Q(d, j*j) * (p-k)*factor * col[0]*x for x in col]
            rhs = [-(k-p+Q(i, d))*x for i, x in enumerate(u, 1)]
            b = solve(m, rhs)
            if k:
                assert b == [-Q(d, j*j)*(p-k)*factor*col[0]*row[j-1]
                             for row in amps[k-1]]
            else:
                assert not any(b)
            observed = []
            for l, matrix in enumerate(matrices):
                obs = (u[0] if not l else Q(0)) + dot(matrix[0], b)
                observed.append(obs)
                if not k:
                    expected = Q(not l and j == 1)
                else:
                    r = k*d-j
                    marked = inverse_step_coefficient(h, e[l], r)
                    expected = -r*inverse(h, r)*marked*gamma
                    if k == 1:
                        assert marked == (inverse(h, r) if not l else 0) + matrix[0][j-1]/d
                assert obs == expected, (depth, k, j, l, obs, expected)
            assert sum(observed) == u[0]
            factor *= p-k
            gamma /= p-k
    print("step comparison at degree", d, "through order", count)


def check_reconstruction(m):
    # Use a generic rational moment series with unit constant. The finite
    # triangular cancellation works identically for the Gamma moments.
    moments = [Q((-1)**k * (k+1), 2*k+1) for k in range(m+1)]
    symbol = [x/factorial(k) for k, x in enumerate(moments)]
    reciprocal = [Q(1)]
    for k in range(1, m+1):
        reciprocal.append(-dot(symbol[1:k+1], reciprocal[::-1]))
    for w in (Q(-11, 7), Q(0), Q(3, 4), Q(9)):
        coeff = mul(reciprocal, [w**k/factorial(k) for k in range(m+1)], m)
        for j in range(m+1):
            # Derivatives at zero of E[(u+X)^j].
            values = [factorial(k)*comb(j, k)*moments[j-k] for k in range(j+1)]
            assert dot(coeff[:j+1], values) == w**j
    print("translation comparison through polynomial degree", m)


def check_cusp_blocks():
    """Test both pairings on true rational Laurent coefficients."""
    h = [1, 0]
    for _ in range(6):
        h = successor(h)
    b = [Q(0)] + [inverse(h, j) for j in range(1, 64)]
    for m in (3, 5, 8):
        blocks = (range(m+1, 2*m), range(4*m+1, 8*m))
        norms = [sum(b[j]**2 for j in block) for block in blocks]
        assert all(x > 0 for x in norms)
        means = [sum(j*b[j]**2 for j in block)/norm
                 for block, norm in zip(blocks, norms)]
        assert means[0] < means[1]
        for scalar, slope in ((Q(1, 8), Q(0)), (Q(0), Q(2, 5))):
            weights = solve([[Q(1), Q(1)], means], [scalar, -slope])
            a = [Q(0)] * len(b)
            for block, norm, weight in zip(blocks, norms, weights):
                for j in block:
                    a[j] = weight*b[j]/norm
            assert dot(a, b) == scalar
            assert -dot(a, [j*x for j, x in enumerate(b)]) == slope
    changes = [Q(0)] * 20
    for s in range(4, 20):
        for k, w in enumerate((1, -3, 2)):
            changes[s-k] -= Q(2*w, 2**s)
    assert all(x == 0 for x in changes[4:-2])
    for n in range(4, 18):
        assert sum(2**j*x for j, x in enumerate(changes[:n+1])) == 1
    print("two-block pairings and exact weighted offset")


if __name__ == "__main__":
    for n, count in enumerate((7, 6, 4, 2), 1):
        check_depth(n, count)
    check_reconstruction(48)
    check_cusp_blocks()
