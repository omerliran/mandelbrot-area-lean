"""Exact checks for the returns and temperature layers. No area numerics."""
from fractions import Fraction as F
from math import comb, factorial


def bernoulli_numbers(through):
    result = [F(1)]
    for n in range(1, through + 1):
        result.append(-sum(comb(n + 1, k) * b for k, b in enumerate(result)) / (n + 1))
    return result


B = bernoulli_numbers(14)


def bernoulli_poly(n, x):
    return sum(comb(n, i) * B[i] * x ** (n - i) for i in range(n + 1))


def odd_cosine(n, x):
    """Sum of cos(2 pi q x)/(pi q)^n over positive odd q."""
    assert n >= 2 and n % 2 == 0
    sign = (-1) ** (n // 2 + 1)
    return (F(sign * 2 ** (n - 1), factorial(n))
            * (bernoulli_poly(n, x % 1)
               - bernoulli_poly(n, (2 * x) % 1) / 2 ** n))


def power_cosine(power):
    """Laurent coefficients of (1 - (z + 1/z)/2)^power."""
    table = {0: F(1)}
    for _ in range(power):
        new = {}
        for i, value in table.items():
            for j, weight in [(0, F(1)), (-1, F(-1, 2)), (1, F(-1, 2))]:
                new[i + j] = new.get(i + j, 0) + value * weight
        table = new
    for k, a in table.items():
        assert a == F((-1) ** abs(k) * comb(2 * power, power + k), 2 ** power)
    return table


def layer(power, j):
    u = F(2) ** (-j - 2)
    return F(8, 3) ** 3 * F(4) ** j * sum(
        a * odd_cosine(6, k * u) for k, a in power_cosine(power).items())


def total(power):
    return sum(layer(power, j) for j in range(-1, 2)) + F(8, 7) * layer(power, 2)


def check_layers():
    assert odd_cosine(6, F(0)) == F(1, 960)
    assert odd_cosine(8, F(0)) == F(17, 161280)
    assert odd_cosine(14, F(0)) == F(2 ** 14 - 1, 2 * factorial(14)) * F(7, 6)
    for power in (5, 6):
        weights = power_cosine(power)
        for i in range(2 * power):
            assert sum(a * k ** i for k, a in weights.items()) == 0
        for j in range(-8, -1):
            assert layer(power, j) == 0
        for j in range(2, 12):
            assert 8 * layer(power, j + 1) == layer(power, j)
    assert [layer(5, j) for j in range(-1, 3)] == [
        F(64, 405), F(8, 405), F(47, 25920), F(19, 1296 * 64)]
    assert [layer(6, j) / layer(5, 0) for j in range(-1, 3)] == [
        16, 1, F(37, 256), F(69, 4096)]
    w0 = layer(5, 0)
    a, b = total(5), total(6)
    assert (a, b) == (F(4351, 24192), F(1367, 4032))
    assert 362880 * w0 == 7168 and 362880 * (a - w0) == 58097
    alpha = -(a - w0) / (2 * (a - b))
    assert alpha == F(58097, 115530)
    assert a + 2 * alpha * (a - b) == w0
    beta = 4 * (a - w0) / (a - layer(5, 1))
    assert beta == F(232388, 64607)
    assert w0 - beta * layer(5, 1) / 4 == F(674405, 37213632)
    assert F(8, 3) ** 3 * 2 ** 6 * odd_cosine(12, F(0)) == F(5528, 4209975)
    beta13 = -F(2 ** 12, factorial(13)) * bernoulli_poly(13, F(1, 4))
    slope = -7 * F(174752, 492567075) + F(8, 3) ** 4 * 2 ** 6 * beta13
    assert slope == F(-14384317, 10508097600)
    assert F(8, 3) ** 4 * 2 ** 6 * odd_cosine(14, F(0)) == F(174752, 492567075)


def check_polynomials():
    # Differentiate in c at the same time as evaluating the iterates.
    # Check J_m by a separate differentiation in the starting point.
    for c in [F(3, 5), F(-1, 7), F(0), F(-2), F(-1), F(1, 3)]:
        p, slope = c, F(1)
        q = (1 - c) / 2
        for m in range(1, 8):
            slope, p = 2 * p * slope + 1, p * p + c
            assert q * (c + 2) == 1 - p / 2
            if c == -2:
                assert q == -slope / 2
            y, product = c, F(1)
            marks = []
            for _ in range(m):
                marks.append(y)
                product *= 2 * y
                y = y * y + c
            assert y == p
            # Coefficient of u in f_c^m(c+u), by the chain rule backwards.
            adjoint = F(1)
            derivative_c = F(0)
            for mark in reversed(marks):
                derivative_c += adjoint
                adjoint *= 2 * mark
            assert adjoint == product and slope == derivative_c + adjoint
            q = (p + 2) * q - F(1, 2)


def check_resonances():
    for m in range(200, 250):
        p = m + 1
        for j in range(-10, 11):
            for k in range(1, 13):
                assert (p * k) % (p + j) == (-k * j) % (p + j)
                assert (p * k % (p + j) == 0) == (j == 0)
            assert p ** 2 % (p + j) == j ** 2
            assert p * (p - 1) % (p + j) == j * (j + 1)


def power_trace(f, weight, x):
    """Trace of weight modulo f(c)-x, with multiplicities, by Newton's sums."""
    n = len(f) - 1
    top = [(f[n - j] - (x if j == n else 0)) / f[n] for j in range(n + 1)]
    sums = [F(n)]
    for k in range(1, len(weight)):
        item = k * top[k] if k <= n else F(0)
        item += sum(top[j] * sums[k - j] for j in range(1, min(k, n + 1)))
        sums.append(-item)
    return sum(b * t for b, t in zip(weight, sums))


def check_newton():
    from check_dyadic_squares import add, c, one, prod, times

    def power(a, n):
        v = one
        for _ in range(n):
            v = prod(v, a)
        return v

    p, j = c, one
    q = times(add(one, times(c, -1)), F(1, 2))
    for m in range(1, 6):
        j, p = times(prod(j, p), 2), add(prod(p, p), c)
        assert prod(q, add(c, times(one, 2))) == add(one, times(p, F(-1, 2)))
        f = prod(j, p)
        h = F(1, 4 ** m)
        v = times(prod(power(q, 4), power(j, 6)), h ** 10)
        assert (len(f), len(v)) == (2 ** (m + 1), 10 * (2 ** m - 1) + 1)
        values = [power_trace(f, v, x) for x in range(-3, 4)]
        assert values[3] == power_trace(p, v, 0)
        for _ in range(5):
            values = [b - a for a, b in zip(values, values[1:])]
        assert not any(values)
        q = add(prod(add(p, times(one, 2)), q), times(one, F(-1, 2)))


if __name__ == "__main__":
    check_layers()
    check_polynomials()
    check_resonances()
    check_newton()
    print("Exact cosine, Bernoulli, weight, orbit, derivative, remainder and trace checks passed.")
