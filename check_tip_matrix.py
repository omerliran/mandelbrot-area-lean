"""Exact finite check of the derivative of the odd Grunsky block at -2.

Run with Python 3 and python-flint. All computations are rational polynomial
arithmetic. The normalization of the rows here omits the square roots.
"""

from flint import fmpq, fmpq_poly as Poly


def dyadic_norm(k):
    """2-adic absolute value on integers, including zero."""
    return fmpq(1, k & -k) if k else fmpq(0)


def inverse_map(size):
    """Coefficients of U where U(t)^2 = U(t^2) - c*t."""
    c = Poly([0, 1])
    coeff = [Poly([1])]
    for k in range(1, 2 * size):
        target = coeff[k // 2] if k % 2 == 0 else (-c if k == 1 else Poly())
        products = sum((coeff[i] * coeff[k - i] for i in range(1, k)), Poly())
        coeff.append((target - products) / 2)
    return coeff


def faber_rows(size):
    """Cancel the lower positive powers of w in (w U(w^-2))^(2j+1)."""
    coeff = inverse_map(size)
    rows = []
    for j in range(size):
        count = j + size + 1
        row = coeff[:count]
        for _ in range(2 * j):
            row = [
                sum((row[i] * coeff[k - i] for i in range(k + 1)), Poly())
                for k in range(count)
            ]
        for r in range(j - 1, -1, -1):
            weight = row[j - r]
            for k, term in enumerate(rows[r]):
                row[j - r + k] -= weight * term
        assert row[0] == 1 and all(not value for value in row[1 : j + 1])
        rows.append(row)
    return rows


def check(size):
    rows = faber_rows(size)
    for i in range(size):
        m = 2 * i + 1
        for j in range(size):
            n = 2 * j + 1
            value = rows[i][i + j + 1]
            assert value * n == rows[j][i + j + 1] * m
            assert value(-2) == int(i == j)
            expected = m * (dyadic_norm(m + n) - dyadic_norm(m - n))
            assert -value.derivative()(-2) == expected
    print("Exact odd block and first derivative verified at size", size)


if __name__ == "__main__":
    check(18)
