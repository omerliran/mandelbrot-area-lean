"""Exact finite checks for Sampling.md with python-flint.

The tests concern coefficient identities only. They do not approximate
an infinite series or supply a value for the limiting area.
"""

from flint import ctx
from flint import fmpq as Q
from flint import fmpq_series as Series


def iterate(q, x, count):
    # r[i](x) = x^(2^i) P_i(q(x)/x)
    r = [q]
    for i in range(count):
        r.append(r[i] ** 2 + q * x ** (2 ** (i + 1) - 1))
    return r


def prepare(precision):
    ctx.cap = precision + 10
    x = Series([0, 1])
    depth = ctx.cap.bit_length()
    p = iterate(Series([1]), x, depth)
    u = (p[-1].log() / 2**depth).exp()
    q = 1 / ((x / u).reversion() / x)
    inverse_test = (x / u)(x / q) - x
    assert all(inverse_test[j] == 0 for j in range(precision))
    r = iterate(q, x, depth)
    b = {k: q[k + 1] for k in range(-1, precision - 1)}
    assert b[-1] == 1 and b[0] == -Q(1, 2) and b[1] == Q(1, 8)
    return x, p, u, q, r, b


def check_poles(b):
    # Equation (6) holds for finite lists with the same omission rule.
    def H(m):
        return sum(k * k * v**2 / (m - k) for k, v in b.items() if k != m)

    def inverse(x):
        return Q(1, x) if x else Q(0)

    for m in range(2, 51):
        coef = sum(v**2 * (inverse(k - m) + inverse(k + m)) for k, v in b.items())
        assert -m * m * coef == H(m) + H(-m) - 2 * H(0) - 2 * m * b[m] ** 2

    for d in [4, 8, 16]:
        for p in range(1, d + 1):
            assert b[p * d] == 0


def check_intervals(x, p, u, q, r):
    logder = 1 - x * q.derivative() / q
    for n, m in [(2, 3), (2, 4), (3, 4), (2, 5), (4, 5), (3, 6)]:
        d, D = 2**n, 2**m
        assert r[m][0] == 1
        assert all(r[m][j] == 0 for j in range(1, 2 * D - 1))
        diff = p[m + 1] - x ** (D - d) * p[m] * p[n]
        coeff = logder * (1 - x ** (D - d) * r[n])
        full = logder * (r[m + 1] - x ** (D - d) * r[m] * r[n])
        for j in range(1 - D // 2, D // 2):
            a = (u ** (2 * D - j))[2 * D - j]
            h = (p[n] * u ** (D - j))[D - j + d]
            back = (diff * ((1 / u) ** j if j >= 0 else u ** (-j)))[2 * D - j]
            assert a - h == coeff[2 * D - j]
            edge = Q(1, 2) if j == 1 + d - D else 0
            assert a - h + edge == full[2 * D - j] == back
            if j == 0:
                assert a == h


def rising(a, j):
    v = Q(1)
    for h in range(j):
        v *= a + h
    return v


def residue(k):
    if k % 2 == 0:
        return Q(0)
    j, a = divmod(k, 4)
    s = 1 if a == 1 else -1
    alpha = Q(a, 4)
    return (-rising(alpha - 1, j) + 4 * s * rising(alpha - 2, j)) / rising(Q(1), j)


def beta_value(a, l, m):
    # Divide by pi/(2*sqrt(2)) and apply reflection.
    if m > l:
        return Q(0)
    b = 1 - Q(a, 4)
    return (-1) ** (m + 1) * rising(b + m, l - m) / rising(Q(1), l - m)


def check_beta(b):
    for m in range(12):
        value = sum(
            -beta_value(a, 1, m) + (4 if a == 1 else -4) * beta_value(a, 2, m)
            for a in [1, 3]
        )
        assert value == (-1 if m == 0 else 0)
    for k in range(1, max(b) + 1, 2):
        v = (k + 1) * 2 - int(k + 1).bit_count()
        assert int(b[k].q) == 2**v
        g = residue(k)
        assert int(g.q).bit_count() == 1
        if k >= 29:
            assert g > 0
        if g < 0:
            assert b[k]
        assert (k * b[k]) ** 2 + g * Q(1, 2**24) > 0


def main():
    x, p, u, q, r, b = prepare(272)
    check_poles(b)
    check_intervals(x, p, u, q, r)
    check_beta(b)
    print("Exact sampling checks passed.")


if __name__ == "__main__":
    main()
