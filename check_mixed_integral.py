"""Rational checks for MixedIntegral. Use Python 3.9+ without -O."""

from fractions import Fraction as Q

from check_laplace_step import inverse, mul, successor


def expansion(h, v, length):
    """Binomial expansion of h^v truncated to the given length."""
    assert h[0] == 1 and length > 0
    row = [Q(1)] + [Q(0)] * (length - 1)
    binom = Q(1)
    term = [1]
    for i in range(1, length):
        term = mul(term, h[1:], length - 1 - i)
        binom *= (v - i + 1) / i
        for j, a in enumerate(term):
            row[i + j] += binom * a
    return row


def inverse_row(h, order):
    return {1: Q(1), **{-i: inverse(h, i) for i in range(1, order)}}


def mixed(h, order):
    """The two germ formula in powers of 1/c, starting at c^2."""
    assert h[-1] == 0
    d, e = len(h) - 1, len(h) - 2
    row = [Q(0)] * (order + 1)
    x = inverse_row(h, order)
    y = inverse_row(h[:-1], order)
    for j, a in x.items():
        for k, b in y.items():
            first = 2 - j - k
            if first > order or not a or not b:
                continue
            denom = d * k - e * j
            assert denom
            weight = Q(j * k, denom) * a * b
            v = Q(j, d) + Q(k, e)
            for i, u in enumerate(expansion(h, v, order + 1 - first)):
                row[first + i] += weight * u
    return row


def single(h, m):
    """One coefficient in U^{-m}, using the finite convolution."""
    degree = 2 * len(h) - 3
    if m % degree == 0:
        return Q(0)
    v = Q(m, degree)
    coeff = expansion(h, v, m + 3)
    return v / (2 * degree) * sum(
        b * coeff[m + 2 - j] / ((j - 1 - Q(m, 2))**2 - v**2 / 4)
        for j, b in enumerate(coeff)
    )


def diagonal(h, order):
    """Compose the single coefficients back into the original c coordinate."""
    degree = 2 * len(h) - 3
    assert single(h, -2) == 1
    row = [Q(0)] * (order + 1)
    for first in range(order + 1):
        m = first - 2
        weight = single(h, m)
        v = Q(-2 * m, degree)
        for i, z in enumerate(expansion(h, v, order + 1 - first)):
            row[first + i] += weight * z
    return row


def main():
    h = [1, 0]
    for n, order in enumerate((26, 24, 24, 20, 18), 1):
        h = successor(h)
        assert mixed(h, order) == diagonal(h, order)
        print(f"Level {n} agrees through c^{2-order}.")
    # K_1 = T log(c/(c+1)) with T = -c(c+1)^2.
    log_series = [Q((-1)**i, i + 1) for i in range(27)]
    assert mixed([1, 1, 0], 26) == mul([1, 2, 1], log_series, 26)
    for h in ([1, 0, 0, 0], [1, -4, 3, 8, 0], [1, 2, 0, 1, -5, 0]):
        assert mixed(h, 24) == diagonal(h, 24)
    print("The first logarithm and the three control polynomials agree.")


if __name__ == "__main__":
    main()
