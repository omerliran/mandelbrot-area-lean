"""A strict separation test using only integer disk enclosures for the tricorn."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt


@cache
def gamma_part(m, h):
    """The rational part of E_h(m), with E_h(0), E_h(1) set to one."""
    if m < 0:
        return (-1 if m % 2 else 1) * gamma_part(-m, h)
    if m < 2:
        return F(1)
    return (2*h+m-2)/(m-2*h)*gamma_part(m-2, h)


@cache
def edge(i, j, h):
    return gamma_part(i, h)*gamma_part(2*j-i, h)/gamma_part(2*j, 2*h)


@cache
def ratio(i, j, h):
    # Walk in the spin directly, without the normalized seeds.
    a, b = 2*j-i, -2*j-i
    r = F(1)
    for m in range(min(a,b), max(a,b), 2):
        r *= (2*h+m)/(2-2*h+m)
    return r if a <= b else 1/r


def spin_test():
    h = F(1, 31)
    for i, j in product(range(-12, 13), repeat=2):
        r = ratio(i, j, h)
        assert edge(i, j, h) * r == edge(i, -j, h) == edge(-i, j, h)
        assert (abs(r) < 1) == (i*j > 0)
        assert (abs(r) > 1) == (i*j < 0)
    n, p = 5, F(2, 7)
    # Zero radial frequencies. Both signs of a spin have identical seeds.
    for prefix in product(range(-2, 3), repeat=n-1):
        k = prefix + (-sum(prefix), 0)
        averaged = F(0)
        for tail in product((-1, 1), repeat=n-1):
            signs = (1,) + tail + (tail[-1],)
            flipped = [x*y for x, y in zip(k, signs)]
            assert sum(x*y for x,y in zip(flipped,signs)) == 0
            weight = F(1)
            for j in range(n):
                weight *= edge(flipped[j],flipped[j+1], h)
                if j < n-1:
                    weight *= p if signs[j+1] != signs[j] else 1-p
            averaged += weight
        expected = F(1)
        for i, j in zip(k, k[1:]):
            expected *= edge(i,j,h)*(1-p+p*ratio(i,j,h))
        assert averaged == expected
    print("Signed edges and averaged five-step paths verified exactly")

ONE = 1 << 38


def leaves(x, y, half, steps):
    # The full square is covered by a disk of radius 182*half/128.
    z, w, rad = 0, 0, 0
    for _ in range(steps):
        mag = isqrt(z*z+w*w)
        if mag > 2*ONE + rad:
            return True
        if rad > ONE:
            return False
        z, w = x + (z*z - w*w) // ONE, y + (-2*z*w) // ONE
        rad = (2*(mag+1)*rad+rad*rad) // ONE + 182*half//128 + 3
    return False


def cover(x, y, half, depth):
    if leaves(x, y, half, 22):
        return 0
    if depth == 0:
        return 1
    h = half // 2
    return sum(cover(x + i*h, y + j*h, h, depth-1)
               for i in (-1, 1) for j in (-1, 1))


if __name__ == '__main__':
    spin_test()
    depth = 12
    count = 2*sum(cover(i*ONE, ONE, ONE, depth-1) for i in (-1, 1))
    print("Upper half count doubled", count, "out of", 4**depth)
    # 16*count/4^depth < 3/8 * (31/10) < 3*pi/8.
    assert count == 1186084
    assert 1280 * count < 93 * 4**depth
