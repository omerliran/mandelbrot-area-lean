"""Exact algebra checks for Coupled.md using python-flint.

These test the finite projection law, the disk normalization,
the diagonal logarithm and the divisor identity.
They do not compute the Mandelbrot area or check analytic estimates.
"""

from flint import ctx
from flint import fmpq as Q
from flint import fmpq_poly as Poly
from flint import fmpq_series as Series

x = Poly([0, 1])
one = Poly([1])


def parameter_map(n):
    # Use the critical recurrence and Laurent inversion to obtain C=s Ψ(1/s).
    p = x
    while 2 * p.degree() - 1 <= n:
        p = p**2 + x
    log_phi = Series(p.coeffs()[::-1]).log() / p.degree()
    C = [Q(1), Q(-1, 2)]
    for j in range(1, n):
        C.append(-(j * log_phi).exp()[j + 1] / j)
    return Series(C)


def phase_map(n):
    # Coefficients of X Z_c(1/X) in Q[c], from f_c(Z_c(w))=Z_c(w^2).
    v = [one]
    for j in range(1, n + 1):
        rhs = v[j // 2] if j % 2 == 0 else Poly([])
        if j == 2:
            rhs -= x
        v.append((rhs - sum((v[k] * v[j - k] for k in range(1, j)), Poly([]))) / 2)
    return v


def grunsky(v, N, J):
    # n beta[n,j] by a logarithmic derivative in the first variable.
    rows = [[0] * (J + 1)]
    for n in range(1, N + 1):
        row = [0]
        for j in range(1, J + 1):
            value = n * v[n + j]
            for k in range(1, n):
                for l in range(1, j):
                    if rows[k][l]:
                        value += rows[k][l] * v[n + j - k - l]
            row.append(value)
        rows.append(row)
    return [
        [Q(0)] + [a / n for a in row[1:]] if n else row for n, row in enumerate(rows)
    ]


def v2(n):
    return (n & -n).bit_length() - 1


def check_projection(N, M):
    J = N + 2 * M + 6
    ctx.cap = 2 * (J + N + M) + 8
    C = parameter_map(ctx.cap - 1)
    T = grunsky(phase_map(N + J), N, J)
    P = grunsky(C, N, M + 1)
    # The n=2 test on f=1 forces the Laurent coefficient b_2=-1/4.
    assert T[2][2] == -x / 4 and T[2][1] == T[2][3] == T[2][4] == 0
    assert C[3] == -Q(1, 4)
    powers = [Series([1])]
    for _ in range(J + M + 2):
        powers.append(powers[-1] * C)
    for n in range(1, N + 1):
        for j in range(1, J + 1):
            beta = T[n][j]
            assert not beta or 2 * beta.degree() <= n + j
            if v2(n) != v2(j):
                assert not beta
            if n % 2 == j % 2 == 0:
                assert 2 * beta == T[n // 2][j // 2]
        for d in range(1, M + 2):
            # f=c^(d-1): cancel sqrt(n) R^(-n) in (5).
            lhs = sum(k * P[n][k] * powers[d][d - k] for k in range(1, d + 1)) / d
            assert lhs == powers[d][d + n] / d
            rhs = Q(0)
            for j in range(1, J + 1):
                value = Q(0)
                for k, a in enumerate(T[n][j].coeffs()):
                    if d + k >= j:
                        value += j * a * powers[d + k][d + k - j] / (d + k)
                if j > n + 2 * d:
                    assert value == 0
                rhs += value
            assert lhs == rhs, (n, d, lhs, rhs)
    print(f"Projection (5) and Laurent identity through n={N}, deg f={M}")


def check_diagonal(n):
    # Diagonal Grunsky logarithm vs the actual parameter derivative (19).
    ctx.cap = 4 * n + 3
    s = Series([0, 1])
    C = parameter_map(ctx.cap - 1)
    P = grunsky(C, n, n)
    T = grunsky(phase_map(4 * n), 2 * n, 2 * n)
    result = Series([0])
    for l in range(2, 2 * n + 1):
        for i in range(1, l):
            if l <= n:
                result += P[i][l - i] * s**l
            for k, a in enumerate(T[i][l - i].coeffs()):
                if a and l - k <= n:
                    result -= a * s ** (l - k) * C**k

    phase = C
    deriv = Series([1])
    trans = Series([1])
    d = 1
    while 2 * d - 1 <= n:
        deriv *= 2 * phase
        trans += s ** (2 * d - 1) / deriv
        phase = phase**2 + s ** (2 * d - 1) * C
        d *= 2
    expected = trans.log()
    assert result.prec > n and expected.prec > n
    assert all(result[k] == expected[k] for k in range(n + 1))
    assert result[1] == Q(1, 2)
    print(f"Diagonal logarithm (19) through order {n}")


def check_divisors(n):
    # In Q[[z]][sigma]/(sigma^3), take the logarithm of the product
    # as a sum of ordinary four-factor logarithms. No fitted values.
    ctx.cap = n + 1
    z = Series([0, 1])
    unit = Series([1])
    zero = Series([0])

    def plus(a, b):
        return tuple(x + y for x, y in zip(a, b, strict=True))

    def times(a, b):
        return tuple(
            sum((a[k] * b[j - k] for k in range(j + 1)), zero) for j in range(3)
        )

    def reciprocal(a):
        r = unit / a[0]
        return r, -a[1] * r**2, a[1] ** 2 * r**3 - a[2] * r**2

    def logjet(a):
        r = unit / a[0]
        return a[0].log(), a[1] * r, a[2] * r - (a[1] * r) ** 2 / 2

    e = (unit, zero, zero)
    zz = (z, zero, zero)
    arg = (unit, zero, -unit)
    u = (-z, 2 * z, -3 * z)
    value = (zero, zero, zero)
    for _ in range(n):
        den = plus(e, times(arg, u))
        num = plus(e, u)
        for factor, sign in [
            (plus(e, times((unit, unit, zero), u)), 1),
            (plus(e, times((unit, -unit, zero), u)), 1),
            (num, -1),
            (den, -1),
        ]:
            value = plus(value, tuple(sign * v for v in logjet(factor)))
        u = times(times(zz, u), times(num, reciprocal(den)))
    assert all(row.prec > n for row in value)
    assert all(value[0][k] == value[1][k] == 0 for k in range(n + 1))
    for k in range(1, n + 1):
        assert -value[2][k] == sum(d for d in range(1, k + 1) if k % d == 0)
    print(f"Koenigs product and divisor coefficients (20) through order {n}")


def check_blaschke():
    # Parametrize r=2q/(1+q^2), q=x. All identities are polynomial.
    raw = 2 * x
    den = one + x**2
    sig = one - x**2
    assert raw**2 + sig**2 == den**2
    assert x * (den + sig) == raw
    assert 2 * x * den - raw * (one + x * x) == 0  # b'(q)=0
    assert x * (den * x - raw) == -x * x * (den - raw * x)
    assert (den + raw) * (den - raw) == sig**2
    print("Blaschke critical point, critical value and Poisson scale verified")


if __name__ == "__main__":
    check_projection(24, 9)
    check_blaschke()

    check_diagonal(16)
    check_divisors(42)
