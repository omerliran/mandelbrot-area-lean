"""Integer disk certificate for a zero of the period-five response polynomial.

Run with python3 check_wave_zero.py. No floating-point operations are used.
"""
from math import isqrt, prod

S = 10**30


def ceiling(n):
    return (n + S - 1) // S


class Ball:
    """Closed complex disk centered at (x+i*y)/S with radius r/S."""

    def __init__(self, x, y=0, r=0):
        self.x, self.y, self.r = x, y, r
        self.m = isqrt(x*x + y*y)

    def upper(self):
        return self.m + 1 + self.r

    def lower(self):
        return self.m - self.r

    def __add__(self, z):
        return Ball(self.x+z.x, self.y+z.y, self.r+z.r)

    def __mul__(self, z):
        if isinstance(z, int):
            return Ball(z*self.x, z*self.y, abs(z)*self.r)
        x = (self.x*z.x - self.y*z.y) // S
        y = (self.x*z.y + self.y*z.x) // S
        r = 2 + ceiling((self.m+1)*z.r + z.upper()*self.r)
        return Ball(x, y, r)


def distance(a, b):
    return isqrt((a.x-b.x)**2 + (a.y-b.y)**2) + 1


c = Ball(356787*(S//10**6), 328516*(S//10**6))
z = Ball(210698088398000807750359905262, 380099053129137016124488357209)
one = Ball(S)
zero = Ball(0)


def trap(radius):
    u = Ball(z.x, z.y, radius)
    D = one
    orbit = []
    for _ in range(5):
        orbit.append(u)
        D = D * (u*2)
        u = u*u + c
    assert D.upper()*10000 < 9999*S
    assert distance(u, z) + u.r < radius
    assert distance(orbit[1], z) - 2 > orbit[1].r + radius
    assert D.lower() > 0
    return orbit

# The same attracting cycle is tested with all five choices of initial phase.
probes = [(-8085355629, 5884291727), (-8053470294, -5888026891),
          (9272203186, 1445930588), (8283216223, 38701047),
          (9330398509, -2025448098)]


def polynomial(a):
    # Coefficients multiplied by 1-lambda to avoid division.
    v = []
    for j in range(5):
        row = zero
        prefix = one
        for n in range(5):
            k = (j + n) % 5
            omit = prod((a[i]*2 for i in range(5) if i != k), start=one)
            row = row + prefix*omit*2
            prefix = prefix * (a[k]*2)
        v.append(row)
    return v


def certify(v, probe):
    t = Ball(*(x*(S//10**10) for x in probe))
    assert t.upper() + S//10**7 < S
    a = zero
    b = zero
    for h in reversed(v):
        b = b*t + a
        a = a*t + h
    assert a.upper()*10**9 < S
    assert b.lower()*3 > S
    # Bound half of the maximum second derivative on the whole closed disk.
    assert sum((j*(j-1)//2) * h.upper() for j, h in enumerate(v)) < 100*S
    assert S//10**9 + 100*(S//10**14) < S//(3*10**7)


def check_counts():
    # Enumerate ordered distinct lists with first entry 0 in GF(2^p).
    # Only the Frobenius map is needed. The polynomials are x, x^2+x+1,
    # x^3+x+1, x^4+x+1, x^5+x^2+1 respectively.
    from itertools import permutations
    from math import gcd

    for p, modulus in enumerate([2, 7, 11, 19, 37], 1):
        size = 1 << p

        def square(a):
            z = sum(((a >> i) & 1) << (2*i) for i in range(p))
            while z >= size:
                z ^= modulus << (z.bit_length() - p - 1)
            return z

        def fixed(v, k):
            offset = v[k]
            return all(squares[k][v[(j+k) % p] ^ offset] == v[j] for j in range(p))

        def exact(q, r):
            return q**r - sum(exact(q, d) for d in range(1, r) if r % d == 0)

        squares = [list(range(size))]
        for _ in range(p):
            squares.append([square(a) for a in squares[-1]])
        assert squares[-1] == squares[0]
        counts = [0] * p
        for u in permutations(range(1, size), p-1):
            v = (0,) + u
            counts[0] += 1
            for j in range(1, p):
                counts[j] += fixed(v, j)
        for j, count in enumerate(counts):
            k = gcd(p, j)
            q, r = 2**k, p//k
            w = exact(q, r)
            assert q * count == prod(w-i*r for i in range(k))
        print("Rotation fixed counts for period", p, counts)


def main():
    check_counts()
    a = trap(S//10**16)
    for k, t in enumerate(probes):
        certify(polynomial(a[k:] + a[:k]), t)
    print("Attracting exact period five and five interior zeros certified.")


if __name__ == "__main__":
    main()
