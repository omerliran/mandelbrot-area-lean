"""Exact checks for BranchProjector and DerivativeTiming. No area estimates."""
from fractions import Fraction as Q
from math import comb, isqrt

from check_depth_block import power_trace
from check_dyadic_squares import add, times, one, prod, poly, c


def power(a, k):
    p = one
    for _ in range(k):
        p = prod(a, p)
    return p


def evaluate(a, x):
    total = Q(0)
    for t in reversed(a):
        total = total * x + t
    return total


def inverse_series(a, n):
    # Reciprocal, always in the physical coordinate c+2.
    b = [1 / a[0]]
    for i in range(1, n):
        b.append(-sum(a[j] * b[i-j] for j in range(1, min(i+1, len(a)))) / a[0])
    return poly(b)


def inverse_at_anchor(x, n):
    # Reversion of X(c)-X(-2) as a power series in the target displacement.
    z = poly([0])
    for i in range(1, n):
        residual = poly([0])
        for t in reversed(x[1:]):
            residual = add(prod(residual, z)[:n], (t,))
        residual = prod(residual, z)
        need = Q(int(i == 1)) - (residual[i] if i < len(residual) else 0)
        z = add(z, times(one, need / x[1], i))
    return z


def uniform_nodes_interpolate(values):
    # Consecutive nodes 0,1,..., by forward differences.
    b, output = one, poly([0])
    for i in range(len(values)):
        output = add(output, times(b, values[0]))
        b = times(prod(b, add(c, (-Q(i),))), Q(1, i + 1))
        values = [y - x for x, y in zip(values, values[1:])]
    return output


def orbit_in_shifted_coordinate(m):
    parameter = poly([-2, 1])
    p, j = parameter, one
    for _ in range(m):
        j, p = times(prod(j, p), 2), add(prod(p, p), parameter)
    return prod(j, p)


def check_jets():
    for m in range(1, 5):
        x = orbit_in_shifted_coordinate(m)
        assert x[0] == -2 * 4 ** m and x[1] > 0
        for ell in range(1, 5):
            a = power(x[1:], ell)
            k = prod(a, inverse_series(a, ell))
            assert poly(k[:ell]) == one
            assert len(k) <= ell * (len(x) - 1)
            for t in [-1, 0, x[0], Q(2, 3)]:
                assert power_trace(x, k, t) == 1
            z = inverse_at_anchor(x, ell)
            # Arbitrary insertions of low degree with a zero constant term.
            for e in [1, 3]:
                f = times(k, 1, e)
                degree = (len(f) - 1) // (len(x) - 1)
                values = [power_trace(x, f, x[0] + i) for i in range(degree + 1)]
                trace = uniform_nodes_interpolate(values)
                assert poly(trace[:ell]) == poly(power(z, e)[:ell])


def check_exact_normalization():
    for m in range(1, 16):
        d, ell = isqrt(m - 1) + 1, 20 * m
        # Variable y=s^2/16 in the two complementary polynomials.
        ym = poly([1, -1])
        f = prod(power(ym, ell), poly(comb(ell+i-1, i) for i in range(d)))
        g = poly([0])
        for j in range(ell - 1, -1, -1):
            g = add(prod(ym, g), (Q(comb(d+j-1, j)),))
        assert add(f, times(g, 1, d)) == one
        assert evaluate(f, 0) == 1
    for m in range(1, 8):
        x = orbit_in_shifted_coordinate(m)
        for exponent in [1, 2, 4, 8, 16, 32]:
            if exponent >= len(x) - 1:
                continue
            q = times(one, 1, exponent)
            t = power_trace(x, q, 0)
            assert t.denominator == 1 and t.numerator % 2 == 1
            assert power_trace(x, q, 17) == t


if __name__ == "__main__":
    check_jets()
    check_exact_normalization()
    assert Q(201, 242) < Q(5, 6)
    assert 16 * (Q(5, 6) * (1 + Q(1, 160000))) ** 20 < 1
    print("Exact branch, trace, interpolation and normalization checks passed.")
