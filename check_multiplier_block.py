"""Check the exact congruences in MultiplierBlock.md. Requires python-flint.

The integer identities are checked in Z[c], and the all-cycle trace uses
exact rational arithmetic modulo powers of the center polynomial. The last check uses finite rings modulo two and four.
"""

from collections import defaultdict
from functools import cache
from math import comb

from flint import fmpq_poly as Q
from flint import fmpz_poly as Poly
from flint import nmod_poly as N

C = Poly([0, 1])


@cache
def centers(d):
    z = C
    for _ in range(1, d):
        z = z * z + C
    for h in range(1, d):
        if d % h == 0:
            z, rem = divmod(z, centers(h))
            assert not rem
    return z


def filter_rows(m, copies=2):
    rows = {(0, 0): 1}
    for j in range(m):
        for _ in range(copies):
            new = defaultdict(int)
            for (i, e), t in rows.items():
                new[i, e + j] += t
                new[i + 1, e] -= t
            rows = new
    return rows


def check(d, m):
    a = centers(d)
    n = m**3 + m
    mod = a ** (n + 2)
    big = mod * a
    z = Poly()
    times = [(1 + i) * m * d for i in range(2 * m + 1)]
    marks = {}
    for t in range(1, max(times[-1], (n + 2) * d) + 1):
        z = (z * z + C) % big
        if t in times:
            marks[t] = z
        if t == (n + 2) * d:
            beta = z

    lam = Poly([1])
    z = beta
    for _ in range(d):
        lam = (2 * z * lam) % big
        z = (z * z + C) % big
    assert z == beta
    unit, rem = divmod(lam, a)
    assert not rem and unit.gcd(a).degree() == 0
    lp = lam.derivative()
    power = [Poly([1])]
    step = (lam**m) % mod
    for _ in range(m * m):
        power.append((power[-1] * step) % mod)

    def numerator(copies):
        rows = filter_rows(m, copies)
        lhs = Poly()
        denom = Poly([1])
        for i, t in enumerate(times[: copies * m + 1]):
            wt = sum((val * power[e] for (k, e), val in rows.items() if k == i), Poly())
            u, rem = divmod(marks[t], a)
            assert not rem and u.gcd(a).degree() == 0
            term = ((wt * marks[t].derivative() % mod) * denom) % mod
            lhs = (lhs * u + term) % mod
            denom = (denom * u) % mod
        return ((2 * unit * lhs) % mod + m * power[m * m] * lp * denom) % mod, (
            lp * denom
        ) % mod

    rem, divisor = numerator(2)
    assert not rem % (a**n)
    plain, _ = numerator(1)
    assert not plain % (a ** (m * m))
    assert plain % (a ** (m * m + 1))
    base = (power[m * m] * step) % mod
    assert not rem % (a**n) and rem % (a ** (n + 1))
    # Twice the first correction, times 2*4**m.
    r = 2 * 4**m
    rem = (r * rem - (3 * m * r + (m + 1) * comb(2 * m, m)) * base * divisor) % mod
    assert not rem % (a ** (n + 1))
    # First chart-dependent coefficient, denominator cleared.
    z = C
    L, J = Poly([1]), Poly()
    for _ in range(d - 1):
        J = (2 * (z * J + L * L)) % a
        L = (2 * z * L) % a
        z = (z * z + C) % a
    assert L.gcd(a).degree() == 0
    A = comb(2 * m, m) // (m + 1)
    B = comb(2 * m - 2, m - 1) // m
    # 2 r b_m = A/2 + B/2 + J B / L^3
    coeff = (A + B) * L**3 + 2 * J * B
    assert not (2 * L**3 * rem - (m * m + m + 1) * coeff * lam * base * divisor) % mod
    print(
        f"d={d}, m={m}: congruence through order {n + 1} over degree {a.degree()}.",
        flush=True,
    )


def inverse_mod(p, modulus):
    g, u, _ = p.xgcd(modulus)
    assert g == Q([1])
    return u % modulus


def trace_test(d, m):
    # The exact multiplier polynomial is w^2 - S*w + rho
    # for d=1,3 and rho-w for d=2. Here rho=scale*A.
    assert 1 <= d <= 3 and not m % 2
    a = Q(centers(d))
    n = a.degree()
    x = Q([0, 1])
    one = Q([1])
    S = [None, 2 * one, one, 8 * (x + 2)][d]
    scale = 64 if d == 3 else 4
    rho = scale * a
    order = 2 * m * m - m
    top = d * m * m // 2
    hmax = order + m - 1
    div = a**hmax
    # Nonzero multiplier reciprocal sums at a non-common center,
    # written as V_h / rho^h.
    V = [2 * one, S]
    while len(V) <= hmax:
        V.append(one if d == 2 else S * V[-1] - rho * V[-2])
    # Common centers have multiplier 0, and for d=1,3 just one
    # further multiplier S. Compute its power sums separately.
    u = inverse_mod(S, a)
    other = [(u**j) % a if d != 2 else Q() for j in range(hmax + 1)]
    rows = filter_rows(m)
    measured = [[0] * (top + 1) for _ in range(m)]
    z = Q()
    for t in range(1, 3 * m * d + 1):
        z = (z * z + x) % (div * a * a)
        if t < m * d or t % d:
            continue
        i = t // d - m
        # b represents X/A. Carry one extra a-adic digit for
        # its derivative after dividing by a.
        b, rem = divmod(z, a)
        assert not rem
        deriv = (b.derivative() * inverse_mod(b, div)) % div
        for s in range(m):
            num, at_common = Q(), Q()
            for (j, e), wt in rows.items():
                if j != i:
                    continue
                h = order + s - e
                num += wt * V[h] * a ** (hmax - h) / (scale**h)
                at_common += wt * other[h]
            # Sum num/div over all roots of X/A. By rational
            # residues we only need local data at roots of A
            # and the constant term at infinity.
            finite = (num * deriv) % div
            common = (at_common * a.derivative()) % a
            for power in range(top + 1):
                assert num.degree() <= div.degree()
                measured[s][power] += (
                    ((1 << (t - 1)) - n) * num[div.degree()]
                    - finite[div.degree() - 1]
                    + common[n - 1]
                )
                finite = (x * finite) % div
                common = (x * common) % a
                num = x * num

    # Independent power sums in the parameter, via the multiplier
    # equation at prescribed w. The variable x now denotes w.
    coeff = [a[k] * one for k in range(n + 1)]
    coeff[0] -= S[0] * x / scale
    if d != 2:
        coeff[0] += x * x / scale
    if d == 3:
        coeff[1] -= S[1] * x / scale
    sums = [n * one]
    for j in range(1, top + 1):
        val = -j * coeff[n - j] if j <= n else Q()
        for h in range(1, min(n, j - 1) + 1):
            val -= coeff[n - h] * sums[j - h]
        sums.append(val)

    U = one
    for j in range(1, m + 1):
        U *= (one - x**j) ** 2
    correction = Q()
    for j in range(1, m + 1):
        part, rem = divmod(U, one - x**j)
        assert not rem
        correction += 2 * x**j * part
    # 2*T_s equals the s-th coefficient of m*U_m*sum.
    for power, sm in enumerate(sums):
        predicted = (m * U - correction) * sm
        for s in range(m):
            excess = 2 * measured[s][power] - predicted[s]
            if power == top and s == 0:
                assert (
                    excess
                    == (
                        one
                        * (2 ** (m * d))
                        * (2**d - 1) ** 2
                        * (2 * n)
                        / (d * (-4) ** top)
                    )[0]
                )
                assert excess
            else:
                assert not excess, (d, m, s, power, excess)
    print(
        f"d={d}, m={m}: all-cycle trace and first degree correction passed.", flush=True
    )


def spatial_check(stop):
    x, L, J = [Poly(), C], [Poly(), Poly([1])], [Poly(), Poly()]
    for n in range(1, stop + 1):
        if n > 1:
            x.append(x[-1] * x[-1] + C)
            J.append(2 * (x[-2] * J[-1] + L[-1] * L[-1]))
            L.append(2 * x[-2] * L[-1])
        # (13) cleared by x_n. Each difference is a polynomial
        # after the multiplication, despite apparent double poles.
        H = Poly([1]) if n == 1 else -4 * C * L[n - 1] ** 2
        for j in range(1, n):
            r = 1 + (n - 1) % j
            term, rem = divmod(L[j] * (x[n] - x[r]), x[j] * x[r])
            assert not rem
            H += term
        assert H.degree() == x[n].degree() - 1
        assert H[H.degree()] == (1 if n == 1 else -(4 ** (n - 1)))
        # x_n is squarefree and the center factors are coprime.
        # The following tests uniquely determine this numerator.
        for e in range(1, n + 1):
            if n % e == 0:
                assert not ((H - L[e] ** 2) * L[e] + J[e]) % centers(e)
    print(
        f"Spatial identity, all centers and all divisors through period {stop}.",
        flush=True,
    )


def binary_check(d):
    # Work in a degree-d unramified lift modulo four.
    def digits(j):
        return [(j >> k) & 1 for k in range(d)]

    for j in range(1, 1 << d, 2):
        coeff = digits(j) + [1]
        factors = N(coeff, 2).factor()[1]
        if len(factors) == 1 and factors[0][1] == 1:
            modulus = N(coeff, 4)
            break
    else:
        raise AssertionError("No irreducible polynomial")
    zero = N([], 4)
    one = N([1], 4)
    counts = {2: set(), 4: set()}
    number = 0

    def key(poly, base):
        return tuple(int(poly[j]) % base for j in range(d))

    for bits in range(1 << d):
        c = N(digits(bits), 4)
        z = zero
        for j in range(1, d + 1):
            z = (z * z + c) % modulus
            if not any(key(z, 2)):
                break
        if j != d or any(key(z, 2)):
            continue
        # x_d' equals 1 modulo two, hence the one-step lift.
        a = c - z
        orbit = [zero]
        for _ in range(d):
            orbit.append((orbit[-1] ** 2 + a) % modulus)
        assert not orbit.pop()
        row = [one]
        for i, y in enumerate(orbit):
            v = one + 2 * orbit[i - 1]
            nxt = [zero] * (len(row) + 1)
            for k, t in enumerate(row):
                nxt[k] = (nxt[k] + y * t) % modulus
                nxt[k + 1] = (nxt[k + 1] + v * t) % modulus
            row = nxt
        number += 1
        for base, s in counts.items():
            s.add(tuple(key(y, base) for y in row[1:d]))
    assert number == centers(d).degree()
    assert len(counts[4]) == number
    if d == 4:
        assert len(counts[2]) < number
    print(
        f"d={d}: {number} centers, {len(counts[2])} lists modulo 2, {len(counts[4])} modulo 4.",
        flush=True,
    )


if __name__ == "__main__":
    for d, stop in [(1, 8), (2, 6), (3, 5), (4, 4), (5, 3)]:
        for m in range(2, stop):
            check(d, m)

    for d in range(1, 4):
        for m in (2, 4):
            trace_test(d, m)
    spatial_check(11)
    for d in range(2, 11):
        binary_check(d)
