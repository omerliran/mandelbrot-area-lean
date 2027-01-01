"""Rational check of the fixed-point escape-rate series in PhaseLaw.md.

Only the Python standard library is used. All infinite coefficient pairings
are evaluated by dyadic recursion. There is no area approximation.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial

# (p, factor list) denotes t^p times a product of the coefficient functions
# a_i(t) from PhaseLaw (14). Use sparse dictionaries for their linear span.
ONE = (0, ())
T = (1, ())


def add_to(target, source, scale=1):
    for key, value in source.items():
        target[key] += value * scale
        if not target[key]:
            del target[key]


def product(left, right):
    out = defaultdict(Q)
    for (p, a), x in left.items():
        for (q, b), y in right.items():
            out[p+q, tuple(sorted(a+b))] += x*y
    return {i: c for i, c in out.items() if c}


@lru_cache(None)
def section(i):
    """a_i(t) = section(i)(t^2)."""
    out = defaultdict(Q)
    out[0, (i,)] = Q(1, 2)
    if i == 1:
        out[T] = -Q(1, 2)
    for j in range(1, i):
        add_to(out, product(section(j), section(i-j)), -Q(1, 2))
    return dict(out)


@lru_cache(None)
def half(mon):
    p, factors = mon
    out = {(p//2, ()): Q(1)}
    for i in factors:
        out = product(out, section(i))
    return out


@lru_cache(None)
def coefficient(mon, n):
    p, factors = mon
    if not factors:
        return Q(n == p)
    if n == 0 or n < p or (n-p) % 2:
        return Q(0)
    return sum((a*coefficient(m, n//2) for m, a in half(mon).items()), Q(0))


def gram(a, b):
    return pairing(a, b) if a <= b else pairing(b, a)


@lru_cache(None)
def pairing(a, b):
    p, aa = a
    q, bb = b
    if not aa or not bb:
        n, mon = (p, b) if not aa else (q, a)
        x = coefficient(mon, n)
        return x, n*x
    if (p-q) % 2:
        return Q(0), Q(0)
    repeat = total = first = Q(0)
    for m, x in half(a).items():
        for n, y in half(b).items():
            if m == a and n == b:
                repeat += x*y
                continue
            g, h = gram(m, n)
            total += x*y*g
            first += x*y*h
    assert 0 <= repeat <= Q(1, 4)
    total /= 1 - repeat
    first = (2*first + (p % 2)*total) / (1 - 2*repeat)
    return total, first


def bilinear(f, g):
    out = Q(0)
    for a, x in f.items():
        for b, y in g.items():
            u, v = gram(a, b)
            out += x*y*(u+2*v)
    return out


def disk_coefficients(m):
    # Compute F = A_(z-z^2)(t) - z*t.  The B_k are the coefficients of
    # F^(-1/2) with respect to z, from 2 F B' = -F' B.
    f = [defaultdict(Q) for _ in range(m+1)]
    f[0][ONE] = Q(1)
    f[1][T] = -Q(1)
    for k in range(1, m+1):
        for j in range(min(k, m-k)+1):
            f[k+j][0, (k,)] += (-1)**j * comb(k, j)
    b = [{ONE: Q(1)}]
    for n in range(1, m+1):
        value = defaultdict(Q)
        for k in range(1, n+1):
            add_to(value, product(f[k], b[n-k]), Q(k-2*n, 2*n))
        b.append(dict(value))
    return b


def multiply_pair(f, g, limit):
    terms = defaultdict(Q)
    for (j, k), a in f.items():
        for (r, s), b in g.items():
            if j+r <= limit and k+s <= limit:
                terms[j+r, k+s] += a*b
    return dict(terms)


def values(m):
    b = disk_coefficients(m)
    delta = {(j, k): bilinear(b[j], b[k])
             for j in range(1, m+1) for k in range(1, m+1)}
    assert delta[1, 1] == Q(4, 3)
    assert all(delta[i, j] == delta[j, i] for i, j in delta)
    jac = {(0, 0): 1, (1, 0): -2, (0, 1): -2, (1, 1): 4}
    out = [Q(0)] * (m+1)
    for j in range(m+1):
        for k in range(j, m+1):
            out[k] += (-1)**j * comb(k+j, j) * jac.get((k, k), 0)
        jac = multiply_pair(jac, delta, m)
    return [v*factorial(j) for j, v in enumerate(out)]


def independent_check():
    # B_2 coefficients from D(t^2) = D(t)(D(t) + 2zt).
    b = disk_coefficients(2)
    geom = lambda s: Q(1, 2**s-1)
    j12 = (2*geom(2)+geom(3))/4
    j22 = (2*geom(3)+geom(4))/4
    # Sum over j>k first, then expand in u=2^(k+1).
    for j in range(3):
        for shift, v in enumerate([Q(1, 3), Q(4, 3)]):
            r = j+shift
            j22 += comb(2, j)*v * 2**r*(1+geom(4-r))/16
    assert j12 == bilinear(b[1], b[2]) == Q(17, 84)
    assert j22 == bilinear(b[2], b[2]) == Q(3439, 1260)
    assert 2*(-3*j22 + 6*Q(4, 3)**2 + 12*j12 - 16) == -Q(1553, 70)
    for n in range(257):
        r = n.bit_count()
        if r == 1 and n >= 2:
            a = Q(1, 2*n*n)
        elif r == 2:
            x = n & -n
            a = Q(1+2*x, 4*x*(n-x))
        else:
            a = Q(0)
        assert a == sum(c*coefficient(mon, n) for mon, c in b[2].items())


def main():
    independent_check()
    out = values(5)
    assert out[:4] == [1, Q(4, 3), -Q(1553, 70), Q(24104537, 273420)]
    for j, value in enumerate(out):
        print("C", j, "=", value)


if __name__ == "__main__":
    main()
