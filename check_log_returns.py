"""Rational coefficient checks of LogReturns.md.

Requires python-flint. The tests concern polynomial and Laurent identities,
without estimating the Mandelbrot area or testing any analytic limit.
"""

from math import comb

from flint import ctx
from flint import fmpq as Q
from flint import fmpq_poly as Poly
from flint import fmpq_series as Series

x = Poly([0, 1])
one = Poly([1])


def dyn_faber(n):
    # X Z_c(1/X), then the logarithmic derivative after subtracting c X.
    values = [one]
    for i in range(1, n + 1):
        rhs = values[i // 2] if i % 2 == 0 else Poly([])
        if i == 2:
            rhs -= x
        values.append(
            (rhs - sum((values[j] * values[i - j] for j in range(1, i)), Poly([]))) / 2
        )
    values[1] = -x
    rows = [Poly([])]
    for i in range(1, n + 1):
        rows.append(
            -i * values[i]
            - sum((values[j] * rows[i - j] for j in range(1, i)), Poly([]))
        )
    return rows


def exterior(n):
    # Use the critical recurrence and Laurent inversion to obtain C=s Ψ(1/s).
    p = x
    while 2 * p.degree() - 1 <= n:
        p = p**2 + x
    log_phi = Series(p.coeffs()[::-1]).log() / p.degree()
    F = [one]
    C = [Q(1), Q(-1, 2)]
    for j in range(1, n + 1):
        terms = (j * log_phi).exp()
        F.append(Poly([terms[k] for k in range(j, -1, -1)]))
        if j < n:
            C.append(-terms[j + 1] / j)
    return F, Series(C)


def check_profiles(dyn, par, n):
    # Sum through one more power of two than the cancellation threshold.
    for q in range(1, 12, 2):
        m = (q - 1) // 2
        total = Poly([])
        r = 1
        while q * r <= n:
            diff = dyn[q * r] - par[q * r]
            assert diff == 0 or diff.degree() <= m + 1 - r
            total += diff / (2 * q * r)
            r *= 2
        assert r > m + 1
        assert total.degree() == m
        assert total[m] == -Q(comb(2 * m + 2, m + 1), 2 * 4 ** (m + 1) * (2 * m + 1))
        if q == 1:
            assert total == -one / 4
        if q == 3:
            assert total == -x / 16 - Q(7, 48)


def check_logs(dyn, par, C, n):
    s = Series([0, 1])
    unit = s**0
    powers = [C**k for k in range(n + 1)]

    def expand(faber, D):
        series = 0 * unit
        for j in range(1, 1 + n // (D - 1)):
            for k, a in enumerate(faber[j].coeffs()):
                offset = D * j - k
                if a and offset <= n:
                    series += (a / (2 * j)) * s**offset * powers[k]
        return series

    def check_equal(y, z):
        assert y.prec > n and z.prec > n
        assert all(y[k] == z[k] for k in range(n + 1))

    V = Series([(1 - k) * C[k] for k in range(n + 1)])
    D = 2
    A = C
    product = unit
    trans = unit
    rows = 0
    while D - 1 <= n:
        B = Series([C[k // D] if k % D == 0 else Q(0) for k in range(n + 1)])
        par_series = -(B - s ** (D - 1) * C).log() / 2
        dyn_series = -A.log()
        check_equal(par_series, expand(par, D))
        check_equal(dyn_series, expand(dyn, D))
        rows += dyn_series
        product *= 2 * A
        trans += s ** (D - 1) / product
        A = A * A + s ** (D - 1) * C
        D *= 2
    check_equal(V.log(), rows - trans.log())


def main():
    n = 96
    ctx.cap = n + 1
    par, C = exterior(n)
    dyn = dyn_faber(n)
    check_profiles(dyn, par, n)
    check_logs(dyn, par, C, n)
    print("Verified (6), leading terms q=1,3,5,7,9,11 and (10) through order 96")


if __name__ == "__main__":
    main()
