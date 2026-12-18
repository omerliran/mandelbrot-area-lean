"""Test potential area identities by exact Taylor expansion modulo 65537.

This is an independent exploratory calculation, outside the Lean proofs.
The exterior and area coefficients are dyadic. All other denominators
tested here are also invertible modulo P. A full-rank minor over this
field is nonzero in characteristic zero. A rank deficiency, on the
other hand, would only be a lead to investigate.
"""

from itertools import combinations_with_replacement
from math import comb
from typing import Iterable

P = 65537
Series = list[int]


def area_series(order: int) -> tuple[Series, Series]:
    """Return C(x) = x psi(1/x) and F(x) = sum n b_n^2 x^n through x^order."""
    half = pow(2, -1, P)
    rows = [[1] + [0] * (order + 1) for _ in range((order + 1).bit_length() + 1)]
    for degree in range(1, order + 2):
        for j in reversed(range(degree.bit_length())):
            row = rows[j]
            cross = sum(row[i] * row[degree - i] for i in range(1, degree))
            shift = (1 << (j + 1)) - 1
            extra = rows[0][degree - shift] if degree >= shift else 0
            row[degree] = (rows[j + 1][degree] - cross - extra) * half % P
    b = rows[0][1:]
    return rows[0][:-1], [n * c * c % P for n, c in enumerate(b)]


def multiply(f: Series, g: Series) -> Series:
    """Truncated multiplication by packing coefficients in 64-bit slots."""
    n = len(f)
    if n != len(g) or n * (P - 1) ** 2 >= 1 << 64:
        raise ValueError("incompatible lengths or possible carry between slots")

    def pack(series: Series) -> int:
        return int.from_bytes(b"".join(c.to_bytes(8, "little") for c in series), "little")

    product = (pack(f) * pack(g)).to_bytes(16 * n, "little")
    return [int.from_bytes(product[i : i + 8], "little") % P for i in range(0, 8 * n, 8)]


def substitute(f: Series, degree: int, sign: int = 1) -> Series:
    """Substitute sign * x^degree."""
    result = [0] * len(f)
    for i in range((len(f) - 1) // degree + 1):
        result[i * degree] = f[i] * sign ** (i % 2) % P
    return result


def derivative(f: Series) -> Series:
    return [i * f[i] % P for i in range(1, len(f))]


def monomials(variables: list[Series], degree: int) -> Iterable[Series]:
    one = [1] + [0] * (len(variables[0]) - 1)
    for d in range(degree + 1):
        for factors in combinations_with_replacement(variables, d):
            product = one
            for factor in factors:
                product = multiply(product, factor)
            yield product


def columns(variables: list[Series], degree: int, x_degree: int,
            multipliers: list[Series]) -> Iterable[Series]:
    for product in monomials(variables, degree):
        for factor in multipliers:
            v = multiply(product, factor)
            for i in range(x_degree + 1):
                yield [0] * i + v[: len(v) - i]


def rank(vectors: Iterable[Series]) -> int:
    """Incremental Gaussian elimination, keeping a normalized pivot in each row."""
    basis: dict[int, Series] = {}
    for column in vectors:
        v = column.copy()
        for i in range(len(v)):
            a = v[i]
            if not a:
                continue
            if i not in basis:
                scale = pow(a, -1, P)
                basis[i] = [x * scale % P for x in v[i:]]
                break
            v[i:] = [(x - a * y) % P for x, y in zip(v[i:], basis[i], strict=True)]
    return len(basis)


def test(label: str, variables: list[Series], degree: int, x_degree: int,
         factors: list[Series] | None = None) -> None:
    one = [1] + [0] * (len(variables[0]) - 1)
    multipliers = [one, *(factors or [])]
    count = comb(len(variables) + degree, degree) * (x_degree + 1) * len(multipliers)
    actual = rank(columns(variables, degree, x_degree, multipliers))
    print(f"{label}   rank {actual} of {count}")
    if actual != count:
        print("Investigate any null vectors with more terms and other primes.")


def telescope(b: Series, weights: Series, start: int, width: int) -> None:
    """Try to sum the endpoint via weights[n] = h(n) + T(n+1) - T(n).

    Use summable alternating and inverse-square terms for h. Use shifted
    coefficients and their pairwise products for T. Each T tends to zero
    since n * b[n]^2 tends to zero.
    """
    indices = range(start, len(b) - width)
    vectors = [[weights[n] for n in indices]]
    for j in range(12):
        inverse = [pow(2 * n + j + 1, -1, P) for n in indices]
        for power, sign in [(1, -1), (2, 1), (2, -1)]:
            vectors.append([sign ** (n % 2) * x**power % P
                            for n, x in zip(indices, inverse, strict=True)])

    def differences(values: Series) -> None:
        for sign in [1, -1]:
            vectors.append([sign ** (n % 2) * (sign * values[n + 1] - values[n]) % P
                            for n in indices])

    for i in range(width):
        differences(b[i:])
        for j in range(i, width):
            product = [b[n + i] * b[n + j] % P for n in range(len(b) - j)]
            differences(product)
            differences([n * x % P for n, x in enumerate(product)])
    print(f"endpoint telescope   rank {rank(vectors)} of {len(vectors)}")


def main() -> None:
    c, f = area_series(768)
    known = [(-1, 2), (1, 8), (-1, 4), (15, 128), (0, 1), (-47, 1024), (-1, 16), (987, 32768)]
    assert c[1:9] == [a * pow(b, -1, P) % P for a, b in known]
    assert rank([[1, 2, 3], [1, 2, 3], [0, 1, 0]]) == 2
    assert multiply([1, 2, 3], [1, 2, 3]) == [1, 4, 10]
    telescope(c[1:], f, start=32, width=15)
    rays = [c, substitute(c, 1, -1), substitute(c, 2), substitute(c, 2, -1)]
    test("C(x), F(x)", [c, f], 12, 6)
    test("four C values, F(x), F(x^2)", [*rays, f, substitute(f, 2)], 4, 2)
    test("differential forms", [r[:-1] for r in rays], 3, 2,
         [derivative(r) for r in [*rays, f]])


if __name__ == "__main__":
    main()
