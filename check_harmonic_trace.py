"""Exact finite checks for the harmonic trace. No area estimates."""

from fractions import Fraction as Q
from math import gcd


def trim(row):
    result = list(row)
    while result and not result[-1]:
        result.pop()
    return result


def add(a, b):
    row = [0]*max(len(a), len(b))
    for seq in (a, b):
        for i, item in enumerate(seq):
            row[i] += item
    return trim(row)


def scale(t, a):
    return trim(t*x for x in a)


def mul(a, b):
    row = [0]*(len(a)+len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            row[i+j] += x*y
    return trim(row)


def compose(a, b):
    result = []
    for x in reversed(a):
        result = add(mul(b, result), [x])
    return result


def deriv(a):
    return trim(i*x for i, x in enumerate(a) if i)


def divide(a, b):
    quotient, rem = [0]*max(0, len(a)-len(b)+1), list(a)
    assert b
    while len(rem) >= len(b):
        j = len(rem)-len(b)
        coef = Q(rem[-1], b[-1])
        quotient[j] = coef
        rem = add(rem, [0]*j+scale(-coef, b))
    return quotient, rem


def mod(a, b):
    return divide(a, b)[1]


def monic(a):
    return scale(Q(1, a[-1]), a) if a else []


def signed_count(a, test):
    """Sum the signs of test over the real roots by the Cauchy index."""
    b = mod(mul(deriv(a), test), a)
    chain = [a]
    while b:
        chain.append(b)
        rem = mod(a, b)
        a, b = b, scale(Q(-1, abs(rem[-1])), rem) if rem else []
    assert len(chain[-1]) == 1

    def changes(sign):
        leading = [u[-1]*sign**(len(u)-1) for u in chain]
        return sum(x*y < 0 for x, y in zip(leading, leading[1:]))

    return changes(-1)-changes(1)


def represent(columns, values):
    """Express values in the columns, or report dependence among the columns."""
    height, size = len(columns[0]), len(columns)
    table = [list(map(Q, row)) for row in zip(*columns, *values)]
    for i in range(size):
        pivot = next((j for j in range(i, height) if table[j][i]), None)
        if pivot is None:
            return None
        table[i], table[pivot] = table[pivot], table[i]
        row = table[i]
        row = table[i] = [x/row[i] for x in row]
        for j, left in enumerate(table):
            if j != i and left[i]:
                table[j] = [x-left[i]*y for x, y in zip(left, row)]
    assert all(not any(row) for row in table[size:])
    return [trim(row) for row in zip(*(a[size:] for a in table[:size]))]


X = [0, 1]


def cycle_test(poly, R, expected):
    d = len(poly)-1
    f = add([-d], scale(Q(1, R), mul([d, 1], poly)))
    fixed = add(f, scale(-1, X))
    twice = add(compose(f, f), scale(-1, X))
    E, rem = divide(twice, fixed)
    assert not rem
    E = monic(E)
    h = (len(E)-1)//2
    assert 2*h == d*(d+1)
    s, t = mod(add(X, f), E), mod(mul(X, f), E)

    def pad(a):
        return a + [0]*(2*h-len(a))

    for b in range(h*(h-1)//2+1):
        w = add(s, scale(b, t))
        powers = [[1]]
        for _ in range(h):
            powers.append(mod(mul(powers[-1], w), E))
        solution = represent([pad(a) for a in powers[:-1]],
                             [pad(a) for a in [powers[-1], s, t]])
        if solution is not None:
            break
    coef, S, T = solution
    A = add([0]*h+[1], scale(-1, coef))
    assert not mod(compose(A, w), E)
    assert mod(compose(S, w), E) == s
    assert mod(compose(T, w), E) == t
    disc = add(mul(S, S), scale(-4, T))
    count = signed_count(A, [1])
    query = signed_count(A, disc)
    real_fixed = signed_count(fixed, [1])
    assert (count-query) % 2 == 0
    assert real_fixed+count-query == expected
    print("degree", d, "target", R, "label coefficient", b,
          "real fixed", real_fixed, "conjugate pairs", (count-query)//2)


def at(poly, x, modulus):
    y = 0
    for a in reversed(poly):
        y = (y*x+a) % modulus
    return y


def witness(poly):
    d = len(poly)-1
    A = [x << (d-i) for i, x in enumerate(poly)]
    assert all(x % d == 0 for x in deriv(A))
    U = [x//d for x in deriv(A)]
    assert [x % 2 for x in A] == [0]*d+[1]
    assert [x % 2 for x in U] == [0]*(d-2)+[1, 1]
    x = 1
    for bits in range(1, d+1):
        modulus = 2 << bits
        if at(U, x, modulus):
            x += 1 << bits
        assert not at(U, x, modulus)
    return at(A, x, modulus)


def check():
    orbit = [X]
    for n in range(1, 8):
        prev = orbit[-1]
        P = add(mul(prev, prev), X)
        orbit.append(P)
        d = 1 << n
        assert P[-2:] == [d//2, 1]
        assert at(P, -2, 13) == 2
        assert at(deriv(P), -2, 100003) == (-(2*4**n+1)//3) % 100003
        if n < 3:
            continue
        star = witness(P)
        for m in range(1, n):
            q = add(P, scale(-1, orbit[m]))
            product = mul(orbit[n-m-1], orbit[n-m-1])
            for j in range(m):
                product = mul(product, add(orbit[n-m+j], orbit[j]))
            assert product == q
            diff = witness(q)-star
            assert abs(diff) & -abs(diff) == 1 << (d-(1 << m))

    cycle_test(orbit[1], 5, 5)
    cycle_test(orbit[2], 5, 5)
    cycle_test(add(orbit[2], scale(-1, orbit[1])), 4, 5)
    for order in range(1, 25):
        for period in range(1, 18):
            for inner in range(1, 6):
                counts = [0]*order
                for j in range(inner*order):
                    counts[(1+j*period) % order] += 1
                step = gcd(period, order)
                want = [step*inner if not (k-1) % step else 0 for k in range(order)]
                assert counts == want
    print("orbit factors, distinguished critical values and lift counts passed")


if __name__ == "__main__":
    check()
