"""Exact checks for NegativeBands, OrbitBand and BandImages. Python 3."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, prod


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i + j] += x * y
    return tuple(result)


def subtract(left, right):
    result = list(left)
    for i, x in enumerate(right):
        result[i] -= x
    return tuple(result)


def orbit_polynomials(last):
    orbit = [(0, 1)]
    for _ in range(last):
        square = list(multiply(orbit[-1], orbit[-1]))
        square[1] += 1
        orbit.append(tuple(square))
    return orbit


@lru_cache(None)
def fractional_power(base, exponent, order):
    """Coefficients through order, in ascending powers of x."""
    assert base[0] == 1
    out = [Q(1)]
    support = [(j, v) for j, v in enumerate(base) if v and j]
    for i in range(1, order + 1):
        acc = Q(0)
        for j, value in support:
            if j > i:
                break
            acc += ((exponent + 1) * j - i) * value * out[i - j]
        out.append(acc / i)
    return tuple(out)


def residue(test, index, approximant):
    """Coefficient A_index with Phi replaced by a root of approximant."""
    degree = len(approximant) - 1
    order = len(test) - index
    if order < 0:
        return Q(0)
    coeffs = fractional_power(approximant[::-1], Q(-index, degree), order)
    return sum((coeffs[i + 1 - index] * t for i, t in enumerate(test)
                if i + 1 >= index), Q(0))


def check_depth(n):
    d = 2**n
    orbit = orbit_polynomials(n + 2)
    p, short, long = orbit[n:]
    derivative = tuple(Q(i * p[i], d) for i in range(1, d + 1))

    def a(test, h):
        return residue(test, h, long)

    def inverse_coeff(m):
        if m == 0:
            return -Q(1, 2)
        return a((1,), m) / m

    assert a(derivative, d) == 1
    for h in range(1, d):
        assert a(derivative, h) == 0
    for m in range(3 - 2 * d, 2):
        assert 2 * d * a(derivative, m - d) == (d - m) * inverse_coeff(m)

    # The first two terms missed by p_1 alone come from p_3.
    for j in (2, 1):
        h = j - 3 * d
        assert Q(d, h) * a(derivative, h) + inverse_coeff(h + d) / 2 == -Q(1, 8)

    for low in range(n):
        y = subtract(p, orbit[low])[1:]
        z = list(multiply(p, y))
        z[0] += Q(1, 2)
        last_excluded = 1 + 2**low - d
        assert a(y, -d) == 0
        for m in range(last_excluded, 2 * d + 1):
            difference = a(z, m) - a(y, m - d)
            assert difference == (Q(1, 2) if m == last_excluded else 0)
        for k in range(d // 2, 3 * d // 2 + 1):
            assert residue(y, -k, short) == a(y, -k)

        # First exponent for which the short approximant can change the residue.
        k = 3 * d - 1
        assert residue(y, -k, short) - a(y, -k) == -Q(k, 4 * d)
    fractional_power.cache_clear()


def check_derivative_pair():
    # The rational identity on each atom after subtracting the first pole.
    for n in range(2, 7):
        d = 2**n
        for p in (2, n, 2 * n):
            for t in (2 * d, -d + Q(5, 4)):
                b = t + d
                for h in (1 - d, -d, -3 * d + 2, -d**2):
                    u = Q(1) / (t - h)
                    lhs = b**(p + 1) * (b * u**(p + 1) - u**p)
                    assert lhs == (h + d) * (b * u)**(p + 1)


def check_filters():
    for j_limit in range(1, 9):
        pole_count = 2 * j_limit + 3
        poles = [1 + Q(i, 2 * pole_count) for i in range(1, pole_count + 1)]

        def numerator(u):
            return prod((1 - u/k)**2 for k in range(1, j_limit + 1))

        def denominator(u):
            return prod(1 + u/a for a in poles)

        def residue_at(a):
            return -a**2 * numerator(-a) / prod(1 - a/v for v in poles if a != v)

        beta = [residue_at(a) for a in poles]
        assert sum(beta) == 0
        d = 2**(j_limit + 2)
        for m in [1, 0, -1, -d, -2*d, -5*d + 7, -d*d]:
            u = Q(-m, 2 * d)
            z = 3 / (3 + 2*u)
            lambdas = [Q(3, 3 + 2*k) for k in range(1, j_limit + 1)]
            interpolation = prod((z - v) / (1 - v) for v in lambdas)
            assert interpolation**2 == z**(2*j_limit) * numerator(u)
            h = m - d
            samples = sum(b / (d*(2*a-1) - h) for b, a in zip(beta, poles))
            assert -16 * d*d * samples == 4 * m * numerator(u) / denominator(u)

        anchor = Q(-1, 2*d)
        nodes = [anchor + k*(1 + anchor) for k in range(1, pole_count + 2)]
        for k, x in enumerate(nodes, start=1):
            weight = prod((anchor-y)/(x-y) for y in nodes if y != x)
            assert weight == (-1)**(k-1) * comb(pole_count+1, k)

def polynomial_value(coeffs, x):
    value = Q(0)
    for c in reversed(coeffs):
        value = value * x + c
    return value


def check_real_grid():
    # log(4) times the multiplier of the normalized row at h=log(4).
    for count in range(1, 16):
        for full in (True, False):
            nodes = [Q(1, 2**k) for k in range(1, 2*count+1) if full or k % 2 == 0]
            coeffs = multiply((1, -1), (Q(4, 3), -Q(1, 3)))
            for v in nodes:
                coeffs = multiply(coeffs, (-v / (1-v), 1 / (1-v)))
            assert len(coeffs) == len(nodes) + 3
            for x in [1, 4, *nodes]:
                assert polynomial_value(coeffs, x) == 0
            assert sum(j*c for j, c in enumerate(coeffs)) == -1

    # Formal coefficient identities for the disk sum in MellinGaps (11).
    for j in range(1, 64):
        alpha = Q(comb(2*j, j), 4**j)
        previous = Q(comb(2*j-2, j-1), 4**(j-1))
        ratio = Q(2*j, 2*j-1)
        assert alpha * ratio == previous
        assert alpha * ratio**2 == previous * (1 + Q(1, 2*j-1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable assertions")
    for depth in range(2, 5):
        check_depth(depth)
    check_derivative_pair()
    check_filters()
    check_real_grid()
    print("Verified Laurent shifts, both cutoffs, the next band, Mellin and Gaussian filters.")
