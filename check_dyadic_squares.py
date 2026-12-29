"""Exact formal orbit, phase and moment checks for DyadicSquares.md."""

from fractions import Fraction as Q
from functools import cache
from math import comb


# Low-to-high polynomials, constant term retained.
def poly(seq):
    a = list(map(Q, seq))
    while len(a) > 1 and not a[-1]:
        a.pop()
    return tuple(a or [Q(0)])


one, zero, c = poly([1]), poly([0]), poly([0, 1])


def add(*args):
    v = [Q(0)] * max((len(a) for a in args), default=1)
    for a in args:
        for i, b in enumerate(a):
            v[i] += b
    return poly(v)


def times(a, k, shift=0):
    return poly([0] * shift + [k * b for b in a])


def prod(a, b):
    v = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    v[i + j] += x * y
    return poly(v)


def diff(a):
    return poly(i * a[i] for i in range(1, len(a)))


@cache
def orbit(d):
    if d == 1:
        return c
    a = orbit(d // 2)
    return add(prod(a, a), c)


# Phase B(y)^2=(1+c y)B(y^2/(1+c y)^2), y=z^{-2}.
@cache
def phase(k):
    if k == 0:
        return one
    terms = [c] if k == 1 else []
    for j in range(1, k // 2 + 1):
        n = k - 2 * j
        terms.append(times(phase(j), (-1) ** n * comb(k - 2, n), n))
    terms.extend(times(prod(phase(j), phase(k - j)), -1) for j in range(1, k))
    return times(add(*terms), Q(1, 2))


# rho=phi_z/phi= R(y)/z, R=1-2y B'/B.
@cache
def rho(k):
    if k == 0:
        return one
    return add(
        times(phase(k), -2 * k),
        *(times(prod(phase(j), rho(k - j)), -1) for j in range(1, k)),
    )


@cache
def bp(q, k):
    if k == 0:
        return one
    return add(
        *(
            times(prod(phase(j), bp(q, k - j)), Q((q + 1) * j - k, k))
            for j in range(1, k + 1)
        )
    )


# z phi^{q+1}/phi_z = z^{q+2} B^q/R.
@cache
def phase_a(q, k):
    p = add(
        bp(q, k), *(times(prod(rho(j), phase_a(q, k - j)), -1) for j in range(1, k + 1))
    )
    assert len(p) <= k + 1
    return p


def powers(limit):
    d = 1
    while d <= limit:
        yield d
        d *= 2


@cache
def power(a, exponent, n):
    # [x^k]a(x)^exponent for k=0,...,n, with a(0)=1.
    assert a[0] == 1
    v = [Q(1)]
    exponent = Q(exponent)
    for k in range(1, n + 1):
        v.append(
            sum(
                (
                    ((1 + exponent) * j - k) * a[j] * v[k - j]
                    for j in range(1, min(k, len(a) - 1) + 1)
                ),
                Q(0),
            )
            / k
        )
    return tuple(v)


@cache
def phi(m, n):
    # (x Phi(1/x))^m = (x^D P_logD(1/x))^(m/D) mod x^(2D-1)
    d = 1 << ((n + 1) // 2).bit_length()
    assert 2 * d - 1 > n
    return power(orbit(d)[::-1], Q(m, d), n)


@cache
def faber(n):
    return poly(phi(n, n)[::-1])


def coeff(a, i):
    return a[i] if 0 <= i < len(a) else Q(0)


@cache
def t(n):
    # x T(1/x) with T=Phi/Phi'.
    g = phi(1, n)
    return prod(g, power(poly((1 - j) * a for j, a in enumerate(g)), -1, n))[: n + 1]


def vecconv(a, b, k):
    return sum(
        (a[j] * b[k - j] for j in range(max(0, k + 1 - len(b)), min(k + 1, len(a)))),
        Q(0),
    )


@cache
def e(q, m):
    # E_q(c), exponents through -(m+2). Return pairs (exponent, coefficient).
    first = (q + 2) // 2 + 1
    out = {}
    if q % 2 == 0:
        gc = phase_a(q, (q + 2) // 2)
        for k in range(m + 1 + len(gc)):
            for i, a in enumerate(prod(gc, rho(k))):
                expo = i - 2 * k - 1
                if expo >= -m - 2:
                    out[expo] = out.get(expo, Q(0)) + Q(2, q) * a
    bound = (m + 2 + first) // (2 * first - q)
    for d in powers(2 * bound + 2):
        limit = (q * d + m + 2) // (2 * d - 1)
        if d > bound:
            assert limit < first
        for k in range(first, limit + 1):
            phase_term = add(
                *(prod(phase_a(q, j), rho(k - j)) for j in range(first, k + 1))
            )
            degree = d * (q - 2 * k) + len(phase_term) - 1
            if degree < -m - 2:
                continue
            v = power(orbit(d)[::-1], q - 2 * k, degree + m + 2)
            for i in range(degree + m + 3):
                out[degree - i] = out.get(degree - i, Q(0)) - vecconv(
                    phase_term[::-1], v, i
                ) / (q * d)
    return tuple(sorted(out.items()))


@cache
def collapsed(q, j):
    # p=c^j.
    return -sum((v * coeff(t(j + 2 + q), i + j + 2) for i, v in e(q, j)), Q(0))


def polynomial_sum(q, p):
    return sum(a * collapsed(q, j) for j, a in enumerate(p))


def gram(q, i, j):
    fi, fj = faber(i), faber(j)
    di, dj = times(diff(fi), Q(1, i)), times(diff(fj), Q(1, j))
    v = polynomial_sum(q, prod(di, dj))
    p, r = add(prod(di, fj), prod(dj, fi)), diff(prod(fi, fj))
    for d in powers(i + j + (q + 1) // 2):
        n = q * d
        v -= (
            sum(
                u * phi(n, n + i + j)[n + 1 + k]
                for k, u in enumerate(add(p, times(r, Q(1, n))))
            )
            / n
        )
    return v


@cache
def dot(q, d):
    # Independently compose the polynomial phase perturbation at every iterate.
    gc = phase_a(q, (q + 2) // 2) if q % 2 == 0 else zero
    if d == 1:
        return gc
    x = orbit(d // 2)
    v = one
    terms = [times(prod(x, dot(q, d // 2)), 2)]
    for j in range(q + 3):
        if (q + 2 - j) % 2 == 0:
            terms.append(prod(v, phase_a(q, (q + 2 - j) // 2)))
        v = prod(v, x)
    return add(*terms)


def center(q, d, n):
    gz = phase_a(q, (q + 1) // 2) if q % 2 else zero
    numer = times(add(dot(q, d), times(gz, Q(1, 2))), Q(2, q * d))
    inv = power(orbit(d)[::-1], -1, len(numer) + n)
    return tuple(
        vecconv(numer[::-1], inv, len(numer) - 1 - d + j) for j in range(1, n + 1)
    )


def center_formal(q, n):
    tail = dict(e(q, n - 2))
    z = [tail.get(-j, Q(0)) for j in range(1, n + 1)]
    for d in powers(n + (q + 1) // 2):
        u = q * d
        for j, a in enumerate(phi(u, u + n)[u + 1 :]):
            z[j] += a / u
    return tuple(z)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python with assertions enabled.")
    assert [phase_a(3, j) for j in range(3)] == [
        one,
        times(c, Q(5, 2)),
        poly([0, Q(7, 4), Q(15, 8)]),
    ]
    assert collapsed(1, 0) == 1 and collapsed(3, 0) == Q(-35, 192)
    checks = {
        1: [
            [Q(3, 8), Q(-15, 32), Q(15, 64)],
            [Q(-15, 32), Q(1, 2), Q(-65, 256)],
            [Q(15, 64), Q(-65, 256), Q(183, 512)],
        ],
        3: [
            [Q(-25, 96), Q(121, 384), Q(-1, 96)],
            [Q(121, 384), Q(-3, 32), Q(19, 3072)],
            [Q(-1, 96), Q(19, 3072), Q(-223, 6144)],
        ],
    }
    for q, M in checks.items():
        assert [[gram(q, i, j) for j in range(1, 4)] for i in range(1, 4)] == M
    print(
        "PASS. Two constant tests and both 3x3 mixed blocks by collapsed direct residues."
    )
    for q in range(1, 12):
        # Verify proper terms c^-1 through c^-6 at two consecutive dyadic degrees.
        z = center_formal(q, 6)
        d = 32 if q < 9 else 64
        assert z == center(q, d, 6) == center(q, 2 * d, 6), (q, z, center(q, d, 6))
    assert center(9, 32, 6)[-1] - center_formal(9, 6)[-1] == Q(1, 144)
    print(
        "PASS. Eleven phase generators at two levels and the D=32 endpoint correction for q=9."
    )
    for q in range(1, 10):
        for j in range(7):
            first = vecconv(t(q + j + 2), phi(q, q + j + 2), q + j + 2) / q
            assert collapsed(q, j) - collapsed(2 * q, j) == first, (q, j)
    print(
        "PASS. Sixty-three exact chain subtraction identities for odd and even indices."
    )
