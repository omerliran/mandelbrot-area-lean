"""Exact finite checks for SingularClock.md. Uses only the standard library."""


def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i + j] += x * y
    return out


def rem(p, modulus):
    assert modulus[-1] == 1
    n = len(modulus) - 1
    p = p + [0] * max(0, n - len(p))
    while len(p) > n:
        x = p.pop()
        if x:
            for j, y in enumerate(modulus[:-1]):
                p[len(p) - n + j] -= x * y
    return p


def coordinates(p, basis):
    v = [0] * len(basis)
    for i in reversed(range(len(basis))):
        v[i] = p[i]
        for j, t in enumerate(basis[i]):
            p[j] -= v[i] * t
    assert not any(p)
    return v


def transpose(a):
    return list(map(list, zip(*a)))


def product(a, b):
    bt = transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) for col in bt] for row in a]


def shift(a, d):
    return [[t - d * (i == j) for j, t in enumerate(row)] for i, row in enumerate(a)]


def direct(c, n, b):
    # b=None means the cyclic algebra.
    size = 1 << n
    orbit = [0, 1]
    basis = [[1]]
    for _ in range(n):
        basis += [multiply(p, orbit) for p in basis]
        orbit = multiply(orbit, orbit)
        orbit[0] += c
    deriv = []
    for j, a in enumerate(orbit[1:], 1):
        assert j * a % size == 0
        deriv.append(j * a // size)
    if b is None:
        orbit[1] -= 1
    else:
        orbit[0] -= b

    def matrix(q):
        cols = [coordinates(rem(multiply(p, q), orbit), basis) for p in basis]
        return transpose(cols)

    a, h = matrix([0, 1]), matrix(deriv)
    if b is not None:
        # Sum values of the remainders over all roots via Newton identities.
        power_sums = [size]
        for j in range(1, size):
            power_sums.append(-j * orbit[size - j] - sum(
                orbit[size - k] * power_sums[j - k] for k in range(1, j)))
        for i, p in enumerate(basis):
            for j, q in enumerate(basis):
                r = rem(multiply(p, q), orbit)
                assert sum(x * y for x, y in zip(r, power_sums)) == size * h[-1-i][j]
    return a, h


def check_cyclic(c, n):
    size = 1 << n
    a, h = direct(c, n, None)
    rot = [(2 * i % size) + (2 * i // size) for i in range(size)]
    l = [[row[i] for i in rot] for row in a]
    value = [[int(i == j) for j in range(size)] for i in range(size)]
    for _ in range(n):
        value = product(value, l)
    assert value == h


def check_step(c, a, h, old_a, old_h):
    size = len(old_h)
    p = product(shift(old_a, c), old_h)
    for i in range(size):
        for j in range(size):
            assert h[2*i][2*j] == h[2*i+1][2*j+1] == 0
            assert h[2*i][2*j+1] == p[i][j]
            assert h[2*i+1][2*j] == old_h[i][j]
    for d in (-3, 0, 1, 2):
        t = product(shift(a, d), h)
        z = product(shift(old_a, d*d + c), old_h)
        for k in (1, 2, 3):  # k=exp(q), clear the two square roots
            for i in range(size):
                for j in range(size):
                    x, y = t[2*i][2*j:2*j+2]
                    u, v = t[2*i+1][2*j:2*j+2]
                    assert k**4 * x - d * y == (k**4 + d*d) * p[i][j]
                    assert k*k * (d * x + y) == 0
                    assert k**4 * u - d * v == -d * (k**4 * old_h[i][j] + p[i][j])
                    assert d * u + v == z[i][j]


def rank_mod(a, prime):
    rows = [row[:] for row in a]
    k = 0
    for j in range(len(a)):
        m = next((i for i in range(k, len(rows)) if rows[i][j] % prime), None)
        if m is None:
            continue
        rows[k], rows[m] = rows[m], rows[k]
        inv = pow(rows[k][j], -1, prime)
        for i in range(k+1, len(rows)):
            x = rows[i][j] * inv % prime
            if x:
                rows[i] = [(u - x * v) % prime for u, v in zip(rows[i], rows[k])]
        k += 1
    return k


def main():
    periods = set()
    for c in range(-4, 5):
        for b in (0, 7):
            a, h = [[b]], [[1]]
            for n in range(1, 6):
                old_a, old_h = a, h
                a, h = direct(c, n, b)
                check_step(c, a, h, old_a, old_h)
                if b == 0:
                    check_cyclic(c, n)
                    for prime in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
                        x, count = 0, 1
                        for j in range(1, n+1):
                            x = (x*x + c) % prime
                            if x == 0 and count == (1 << (j-1)):
                                periods.add(j)
                            count = 2 * count - (x == 0)
                        assert rank_mod(h, prime) == count
    print("Verified the two products, Gram matrix, weighted triangularization and rank.")
    print("Sample center periods over odd finite fields:", sorted(periods))


if __name__ == "__main__":
    main()
