"""Exact checks for CenterJets.md and LocalSplit.md and ScalarTests.md.

Python 3.10+, SymPy and python-flint 0.9.0. Run with assertions enabled.
"""

from math import comb, prod

import sympy as sp
from flint import ctx, fmpq, fmpq_series

if not __debug__:
    raise RuntimeError("Please enable assertions.")


def jet_formula():
    """Check the two logarithmic derivatives symbolically from the tail ratios."""
    m, nu = sp.symbols("m nu")

    def ratios(alpha, j):
        return prod((alpha + k) / (alpha + k - m + 1) for k in range(j))

    def jet(p):
        alpha = p - sp.Rational(1, 2)
        beta = alpha + 1
        c = (alpha * (alpha - 1) / 2 - 2 * p * alpha + 2 * p * (p + 1)) / 16 + (
            alpha - 3 * p
        ) / 8
        w = alpha / m
        edge = w * (1 + 2 * (m - alpha) / (m + 1) + (m - beta) / m)
        first = beta / 4 * ratios(alpha, 1) - 2 * w
        second = (
            beta * (nu + sp.Rational(7, 16)) * ratios(alpha, 1)
            + c * ratios(alpha, 2)
            - beta / 2 * ratios(alpha, 1) * beta / m
            - edge
        )
        return first, 2 * second - first**2

    f1, s1 = jet(1)
    f2, s2 = jet(2)
    first = sp.factor(f2 - 3 * f1)
    second = sp.factor(s2 - 3 * s1)
    assert sp.cancel(first + 3 * m / (2 * (2 * m - 3) * (2 * m - 5))) == 0
    assert sp.cancel(sp.diff(second, nu) - 8 * first) == 0
    constant = second.subs(nu, 0)
    assert constant.subs(m, 5) == -sp.Rational(4363, 4900)
    assert sp.cancel(((constant + first**2) / first).subs(m, 6)) == sp.Rational(83, 24)
    assert sp.cancel(
        sp.Rational(3, 2) - sp.Rational(3, 4) * sp.Rational(83, 24)
    ) == -sp.Rational(35, 32)
    print("Symbolic logarithmic derivatives and principal part verified.")
    return m, nu, first, second


def det_series(rows):
    """Eliminate using a pivot of lowest order and checked power series precision."""
    n = len(rows)
    out = fmpq_series(1)
    total_order = 0
    for j in range(n):
        candidates = [
            (rows[i][j].valuation(), i) for i in range(j, n) if rows[i][j].length()
        ]
        assert candidates
        order, k = min(candidates)
        assert min(rows[i][j].prec for i in range(j, n)) > order
        if j != k:
            rows[j], rows[k] = rows[k], rows[j]
            out = -out
        pivot = rows[j][j]
        out *= pivot / fmpq_series([0] * order + [1])
        total_order += order
        for i in range(j + 1, n):
            mult = rows[i][j] / pivot
            for l in range(j + 1, n):
                rows[i][l] -= mult * rows[j][l]
    assert out.length()
    return total_order, out


def direct_jets():
    """Use the actual orbit and both rational Hankel determinants, in Q[[lambda]]."""
    m, nu, first, second = jet_formula()
    ctx.cap = 340
    var = fmpq_series([0, 1])
    for d, parameter, label in [
        (1, var / 2 - var**2 / 4, 0),
        (2, var / 4 - 1, -sp.Rational(1, 32)),
    ]:
        for size in range(3 * d, 6 * d + 1):
            count = size // d
            orbit = [fmpq_series(0)]
            for _ in range(2 * size):
                orbit.append(orbit[-1] ** 2 + parameter)

            def scaled(n, shift, p, orbit=orbit):
                # Clear row i by the orbit product through i+n-1+shift.
                rows = []
                for i in range(n):
                    x = fmpq_series(1)
                    row = []
                    for j in reversed(range(n)):
                        t = i + j + shift
                        row.append(x if t >= 0 else fmpq_series(0))
                        if t > 0:
                            x = x * orbit[t] ** p
                    rows.append(row[::-1])
                return det_series(rows)

            def blocks(p, size=size, orbit=orbit, scaled=scaled):
                num = scaled(size + 1, -p, p)
                den = scaled(size, 2 - p, p)
                factors = prod(x**p for x in orbit[1 : size - p + 1])
                k = factors.valuation()
                unit = factors / fmpq_series([0] * k + [1])
                assert num[0] == den[0] + k + 2 * p - 1
                return num[1], den[1] * unit

            a, b = blocks(1)
            c, e = blocks(2)
            t1 = a / b
            t2 = c / e
            result = t2 / t1**3
            wallis = fmpq(
                -(16 ** (count - 1)),
                (2 * count - 3) * comb(2 * count - 2, count - 1) ** 2,
            )
            assert result.prec > min(2, count - 3)
            assert result[0] == wallis
            if count >= 4:
                first_exact = result[1] / wallis
                assert sp.Rational(str(first_exact)) == first.subs(m, count)
            if count >= 5:
                second_exact = 2 * result[2] / wallis - first_exact**2
                assert sp.Rational(str(second_exact)) == second.subs(
                    {m: count, nu: label}
                )
        print(
            "Orbit determinants verified for period",
            d,
            "and sizes",
            3 * d,
            "through",
            6 * d,
        )


def window_tests():
    """Check determinant identities in independent indeterminates."""
    y = sp.Symbol("y")
    for k in range(1, 5):
        w = sp.symbols(f"w1:{2 * k + 1}")
        seq = [y]
        for x in w:
            seq.append(seq[-1] + x)
        n = sp.Matrix(k + 1, k + 1, lambda i, j, seq=seq: seq[i + j]).det(
            method="berkowitz"
        )
        d = sp.Matrix(k, k, lambda i, j, w=w: w[i + j + 1] - w[i + j]).det(
            method="berkowitz"
        )
        q = sp.Poly(n - y * d, *w)
        assert not q.as_expr().has(y)
        assert q.is_homogeneous and q.total_degree() == k + 1
        h = sp.Matrix(k, k, lambda i, j, w=w: w[i + j])
        assert h.det().expand().coeff(w[k - 1], k) == (-1) ** (k * (k - 1) // 2)

    for k in range(1, 4):
        w = sp.symbols(f"w1:{2 * k + 1}")
        seq = [y]
        for term in w:
            seq.append(seq[-1] + term)
        d = sp.Matrix(k - 1, k - 1, lambda i, j, w=w: w[i + j + 1] - w[i + j]).det()
        for p in range(1, 4):
            t = sp.Matrix(k, k, lambda i, j, seq=seq, p=p: seq[i + j] ** p).det(
                method="berkowitz"
            )
            poly = sp.Poly(t, y)
            assert poly.degree() == 1 + (p - 1) * k
            assert sp.expand(poly.LC() - p ** (k - 1) * d) == 0
    print("Sliding Hankel minors, Shanks identity and powers of partial sums verified.")


def exterior_tests():
    """Compute Phi^n directly from one high iterate at infinity. No area estimates."""
    ctx.cap = 235
    z = fmpq_series([0, 1])
    q = fmpq_series(1)
    degree = 1
    while degree < ctx.cap:
        degree *= 2
        q = q * q + z ** (degree - 1)
    unit = (q.log() / degree).exp()
    a = unit
    sample = {}
    for n in range(1, ctx.cap - 1):
        value = a[n + 1]
        if n % 2:
            assert value != 0
            coeff = -value / n
            sample[n] = coeff
            assert abs(int(coeff.p)) % 2 == 1
            assert int(coeff.q) == 2 ** (2 * (n + 1) - (n + 1).bit_count())
        d = n & -n
        if n < d * (2 * d - 3):
            assert value == 0
        if n == d * (2 * d - 3):
            assert value == fmpq(comb(2 * d - 2, d - 1), 4 ** (d - 1))
        a *= unit
    assert sample[1] * sample[15] - sample[3] * sample[5] == fmpq(
        151656723, 17179869184
    )
    assert abs(sample[1] * sample[15]) != abs(sample[3] * sample[5])
    print("Odd inputs and dyadic gaps and edges verified to index", ctx.cap - 2)


if __name__ == "__main__":
    window_tests()
    exterior_tests()
    direct_jets()
