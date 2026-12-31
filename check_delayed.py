"""Exact checks for DelayedPairs. Run with ordinary Python 3."""
from fractions import Fraction as Q
from math import comb


def next_iterate(poly, c):
    result = [Q(0)] * (2 * len(poly) - 1)
    result[0] = c
    for i, a in enumerate(poly):
        for j, b in enumerate(poly):
            result[i + j] += a * b
    return result


def moments(c, z, dz, h, degree):
    """Means of powers of roots of f^h(X)=z and their parameter derivatives."""
    values = [z**i for i in range(degree + 1)]
    diff = [Q(0)] + [i * z**(i - 1) * dz for i in range(1, degree + 1)]
    for _ in range(h):
        new, derivatives = [], []
        for i in range(degree + 1):
            if i % 2:
                new.append(Q(0))
                derivatives.append(Q(0))
                continue
            # X^2 = Y - c, with fair signs.
            n = i // 2
            coeff = [comb(n, j) * (-c)**(n-j) for j in range(n+1)]
            new.append(sum(a * b for a, b in zip(coeff, values)))
            derivatives.append(sum(a * b for a, b in zip(coeff, diff)) -
                               (n * new[i - 2] if n else Q(0)))
        values, diff = new, derivatives
    return values, [d / (i+1) for i, d in enumerate(diff[1:])]


def evaluate(c, z, dz, w, dw, h):
    """Trace via polynomial division, without solving for the preimages."""
    f = [Q(0), Q(1)]
    for _ in range(h):
        f = next_iterate(f, c)
    assert z != w
    # All preimages are simple.
    x = Q(0)
    for _ in range(h):
        x = x*x + c
        assert x != z and x != w
    x, vx = moments(c, z, dz, h, len(f))
    y, vy = moments(c, w, dw, h, len(f))

    def mixed(a, b):
        return vx[a] * y[b] - x[a] * vy[b]

    bare = weighted = Q(0)
    # Replace 1/(X-Y) with the polynomial difference quotient divided by z-w.
    for k, coeff in enumerate(f):
        if not coeff:
            continue
        for j in range(k):
            i = k - 1 - j
            bare += coeff * mixed(i, j)
            weighted += coeff * (mixed(i+1, j+1) + c * mixed(i, j))
    return bare / (z-w), weighted / (z-w)


def checks():
    for data in [(0, 3, 2, -1, 7), (-2, 3, 1, -5, -2),
                 (Q(1, 4), Q(-1, 2), 5, Q(3, 2), 0)]:
        c, z, dz, w, dw = map(Q, data)
        for h in range(1, 7):
            bare, weighted = evaluate(c, z, dz, w, dw, h)
            assert bare == (dz - dw) / (2**h * (z-w))
            assert weighted == Q(1, 2) + ((w*dz - z*dw)/(2*(z-w)) if h == 1 else 0)
            if h == 1:
                assert weighted != Q(1, 2)
    print("Conditional traces verified, including the depth-one correction.")


if __name__ == "__main__":
    checks()
