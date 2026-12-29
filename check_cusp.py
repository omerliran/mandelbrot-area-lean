"""Exact checks for the cusp calculation. Run with SymPy and assertions enabled.

The integers check the relabeling rule. Rational matrices and a cyclotomic
field check the two distinct eliminations. These tests concern finite
identities only.
"""

from sympy import QQ, Matrix, Rational, eye, ones, zeros

K = QQ.cyclotomic_field(32)
i_unit = K.unit**8


def phase(index, size):
    assert 32 % size == 0
    return K.unit ** ((index * (32 // size)) % 32)


def scalar(x):
    return K.convert(x)


def pair(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), K.zero)


def apply(matrix, b):
    return [pair([scalar(x) for x in row], b) for row in matrix.tolist()]


def check_permutation(d, numerator, denominator):
    # X = numerator / denominator. Coordinates on the d-grid are integers.
    order = list(range(d))
    for a in range(1, 1 + numerator // denominator):
        q = 1
        while q * a * denominator <= numerator:
            q *= 2
        step = d // q
        assert step > a
        for w in range(0, d, step):
            order[w + a] = (w - step + a) % d
    assert sorted(order) == list(range(d))
    m = 1
    while m < d:
        groups = {}
        stride = d // (2 * m)
        for location in range(0, d, stride):
            address = 0
            step = 2
            while step <= m:
                # Parity of the exact floor in CuspPeaks section 2.
                num = step * location * m * denominator - (2 * m - step) * numerator
                den = d * m * denominator
                assert num % den
                address = 2 * address + (num // den) % 2
                step *= 2
            assert address == (order[location] - 1) * m // d % m
            groups.setdefault(address, []).append(order[location])
        assert len(groups) == m
        for cell, points in groups.items():
            assert sorted(points) == sorted(
                [(2 * cell + 1) * stride, (2 * (cell + 1) * stride) % d]
            )
        m *= 2


def dyadic_grid(n):
    m = 1
    while m <= n:
        yield m
        m *= 2


def directed(n, y, extra):
    # Both conventions for the last level, CuspWindow and CuspProfile.
    generator = zeros(n)
    for m in dyadic_grid(n):
        jump = n // m
        for point in range(0, n, jump):
            rate = Rational(1 + (extra and m == n), m)
            generator[point, point] += rate
            generator[point, (point + jump) % n] -= rate
    b = [phase(-j, n) for j in range(n)]
    resolvent = (eye(n) + y * generator).inv()
    actual = pair(b, apply(generator * resolvent, b))
    if extra:
        # Adjoint identity (8) in CuspProfile.
        adjoint = apply(resolvent.T, b)
        action = apply(generator.T, adjoint)
        for m in dyadic_grid(n // 2):
            for left in range(0, n, n // m):
                mid = left + n // (2 * m)
                assert (
                    sum(action[left + 1 : mid + 1], K.zero)
                    == (adjoint[mid] - adjoint[left]) / m
                )
    alpha = (1 + int(extra)) * y / n
    diagonal = 1 + alpha
    product = K.one
    m = n
    while m >= 4:
        p = alpha / diagonal
        if m >= 8:
            ratio = scalar(p)
            product *= (K.one + ratio * phase(1, m)) * (K.one + ratio * phase(-1, m))
        else:
            d4 = diagonal
        alpha = diagonal * p**2 + 2 * y / m
        diagonal += 2 * y / m
        m //= 2
    assert actual == product * scalar(2 / (d4 * (diagonal + alpha)))


def compressed(n, rho):
    # Finite midpoint quadrature of the dyadic operator, stopping at m=n/2.
    # Use b evaluated at the left edges as the step data.
    def operator(size):
        total = zeros(size)
        for m in dyadic_grid(size // 2):
            for left in range(0, size, size // m):
                step = Matrix(
                    [int(left <= j < left + size // (2 * m)) for j in range(size)]
                )
                total += step * step.T / size
        return total

    b = [phase(-j, n) for j in range(n)]
    projected = (eye(n) + rho * (eye(n) - ones(n) / n) * operator(n)).inv()
    actual = pair(b, apply(projected, b)) / n
    size = n // 4
    u = rho / 4
    tail = (eye(size) + u * operator(size)).inv()
    g = scalar(sum(tail) / size)
    h = scalar(u) * g
    mass = apply(tail, [K.one] * size)
    mean = pair(mass, b[:size]) / (size * g)
    predicted = (i_unit - K.one) * g * h * mean**2 / (2 * K.one + 4 * h + h**2)
    assert actual == predicted


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for p in range(25):
        for r in (1, 2):
            check_permutation(8192, 3 * p + r, 3)
    for size in (4, 8, 16, 32):
        for value in (Rational(1, 3), Rational(3), Rational(9, 2)):
            directed(size, value, False)
            directed(size, value, True)
            compressed(size, value)
    print("Passed all pairing, directed resolvent and two-level cancellation checks.")
