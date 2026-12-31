"""Exact finite tests of CyclicCuts, AngleDegree and RotatingWave in the field of 65521 elements.

The fixed-point calculation inverts the derivative modulo the complete
fixed-point polynomial. Compare with the critical segments at orders one
and two, and measure ranks after grouping by cyclic class.
"""

from itertools import product
from math import isqrt
from sys import argv

P = 65521
assert all(P % d for d in range(2, isqrt(P) + 1))
I = next(x for x in range(1, P) if (x * x + 1) % P == 0)


class BadSample(Exception):
    """A vanishing denominator or multiple fixed point."""


def inverse(x):
    if not x % P:
        raise BadSample
    return pow(x, -1, P)


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(a, b, factor=1):
    out = a[:] + [0] * max(0, len(b) - len(a))
    for j, x in enumerate(b):
        out[j] = (out[j] + factor * x) % P
    return trim(out)


def mul(a, b):
    out = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return trim([v % P for v in out])


def divide(a, b):
    r = a[:]
    q = [0] * (len(a) + 1 - len(b))
    lead = inverse(b[-1])
    while len(r) >= len(b):
        i = len(r) - len(b)
        q[i] = u = r[-1] * lead % P
        for j, v in enumerate(b):
            r[i + j] = (r[i + j] - u * v) % P
        trim(r)
    return q, r


def invert_poly(a, modulus):
    r, s = modulus, a
    u, v = [], [1]
    while s:
        q, t = divide(r, s)
        u, v = v, add(u, mul(q, v), -1)
        r, s = s, t
    if len(r) != 1:
        raise BadSample
    return mul(u, [inverse(r[0])])


def traces(letters, shifts):
    poly = [0, 1]
    for eta, c in zip(letters, shifts, strict=True):
        poly = add([c], mul(poly, poly), eta)
    fixed = add(poly, [0, 1], -1)
    derivative = [i * x % P for i, x in enumerate(poly)][1:]
    invert_poly(add(derivative, [1], -1), fixed)
    inv = invert_poly(derivative, fixed)
    assert divide(mul(derivative, inv), fixed)[1] == [1]
    power = [1]
    values = []
    for _ in range(4):
        power = divide(mul(power, inv), fixed)[1]
        # Lagrange interpolation sums mu^(-m)/(1-mu).
        top = power[-1] if len(power) == len(fixed) - 1 else 0
        values.append(-top * inverse(fixed[-1]) % P)
    return values


def cuts(letters, shifts):
    n = len(letters)
    first = second = 0
    for mask in range(1, 1 << n):
        j = mask.bit_length() - 1
        x = shifts[j]
        multiplier = 1
        for step in range(1, n + 1):
            i = (j + step) % n
            multiplier = multiplier * (2 * letters[i] * x) % P
            x = (shifts[i] + (0 if (mask >> i) & 1 else letters[i] * x * x)) % P
        inv = inverse(multiplier)
        sign = 1 if mask.bit_count() % 2 else -1
        first += sign * inv
        second += sign * inv * inv
    return [first % P, second % P]


def rank(rows):
    pivots = {}
    for row in rows:
        row = row[:]
        for i in range(len(row)):
            if not row[i]:
                continue
            if i in pivots:
                row = [(x - row[i] * y) % P for x, y in zip(row, pivots[i])]
            else:
                a = inverse(row[i])
                pivots[i] = [x * a % P for x in row]
                break
    return len(pivots)


def families(size):
    keys = {}
    for n in range(1, size + 1):
        for word in product((0, 1), repeat=n):
            key = min(word[j:] + word[:j] for j in range(n))
            keys[key] = 1 + keys.get(key, 0)
    return keys


def test_alphabet(size, letter):
    keys = families(size)
    count = len(keys)
    rows = []
    for c in range(2, 20 * count + 2):
        if len(rows) >= 2 * count + 6:
            break
        totals = {}
        row = []
        try:
            for key, multiplicity in keys.items():
                n = len(key)
                letters = [letter if bit else 1 for bit in key]
                q = traces(letters, [c] * n)
                assert q[:2] == cuts(letters, [c] * n)
                for m in (1, 2):
                    factor = pow(-pow(letter, m, P), sum(key), P)
                    totals[n, m] = (totals.get((n, m), 0) +
                                    multiplicity * factor * q[m - 1]) % P
                row.extend(q)
        except BadSample:
            continue
        assert not any(totals.values())
        rows.append(row)
    for m in range(4):
        assert rank([r[m::4] for r in rows]) == count - (size if m < 2 else 0)
    assert rank([r[::4] + r[1::4] for r in rows]) == 2 * (count - size)
    print("letter", letter, "lengths 1 to", size, "classes", count,
          "samples", len(rows), "identities and ranks OK")


def test_forcing(size):
    for n in range(2, size + 1):
        assert (P - 1) % n == 0
        w = next(a for a in range(2, P)
                 if pow(a, n, P) == 1 and all(pow(a, j, P) != 1 for j in range(1, n)))
        samples = 0
        for c in range(2, 100):
            shifts = [(c + 3 * pow(w, j, P)) % P for j in range(n)]
            try:
                q = traces([1] * n, shifts)
                assert q[:2] == cuts([1] * n, shifts)
                assert q == traces([1] * n, shifts[1:] + shifts[:1])
            except BadSample:
                continue
            samples += 1
            if samples == 5:
                break
        assert samples == 5
        sign = -1 if (n - 1) % 2 else 1
        d = 1
        for j in range(n - 1):
            d = 2 * d * (pow(w, j, P) - inverse(w)) % P
        assert w * inverse(2 * d) % P == sign * inverse(n * 2**n) % P
    print("forcing lengths 2 to", size, "and leading phase OK")


def test_folds(size):
    # Last coefficient free, all other letters one. In the notation
    # of AngleDegree §3, U = c Y_d^2. Its derivative is Y_d H.
    y = [1]
    for n in range(3, size + 1):
        y = add([1], [0] + mul(y, y))
        u = [0] + mul(y, y)
        h = [(2 * i + 1) * x % P for i, x in enumerate(y)]
        assert len(u) == 2 ** (n - 1) and h[-1]
        r = len(h) - 1
        derivative = [i * x % P for i, x in enumerate(h)][1:]
        invert_poly(derivative, h)
        invert_poly(u, h)
        power = [1]
        powers = []
        for _ in range(r):
            powers.append(power + [0] * (r - len(power)))
            power = divide(mul(power, u), h)[1]
        # Full rank separates the r values of U at the roots of H.
        assert rank(powers) == r
        if n == 3:
            assert (27 * power[0] + 4) % P == 0
        print("folds length", n, "nonzero critical values", r, "OK")


if __name__ == "__main__":
    length = int(argv[1]) if len(argv) == 2 else 5
    test_alphabet(length, -1)
    test_alphabet(length, I)
    test_forcing(length)
    test_folds(max(7, length))
