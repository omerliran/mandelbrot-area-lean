"""Exact short transfer for the signed trace in FastReturnTrace.md.

All coefficients are in increasing order. Use integers until the final scaling.
No computation of the area is involved.
"""

from fractions import Fraction
from functools import lru_cache
from math import comb


def mul(a, b, cap=None):
    n = len(a) + len(b) - 1
    if cap is not None:
        n = min(n, cap)
    out = [0] * n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[: n - i]):
                out[i + j] += x * y
    return tuple(out)


def power(a, exponent, cap=None):
    v = (1,)
    for _ in range(exponent):
        v = mul(v, a, cap)
    return v


def derivative(a):
    return tuple(i * x for i, x in enumerate(a) if i)


def forward(c, through, cap=None):
    p, j = c, (1,)
    yield p, j
    for _ in range(through):
        j = mul(j, tuple(2 * x for x in p), cap)
        square = list(mul(p, p, cap))
        for i, a in enumerate(c):
            square[i] += a
        p = tuple(square)
        yield p, j


def divide_at_zero(a, b, length):
    assert b[0] == 1
    out = []
    for i in range(length):
        x = a[i] if i < len(a) else 0
        x -= sum(b[j] * out[i - j] for j in range(1, min(i + 1, len(b))))
        out.append(x)
    return out


def coefficient(m, k):
    """Coefficient of x^k at the original, unscaled target X_m=x."""
    assert m >= 1 and 0 <= k <= 4
    b = 6 - k
    stop = min(m, (b * m + 2).bit_length() - 2)
    jets = list(forward((-2, 1), m, 5))
    p0, j0 = list(forward((0, 1), stop))[-1]
    a = 1 << stop

    @lru_cache(None)
    def terminal(ell, r, f, p):
        # Polynomial states. Taylor expansion at c=-2.
        assert r + f <= 0
        u, v = jets[ell]
        jet = mul(power(v, b, p), power(u, -r - f, p), p)
        if f:
            jet = mul(jet, derivative(u), p)
        return jet + (0,) * (p - len(jet))

    @lru_cache(None)
    def low(r, f, p):
        # Reversed numerator and denominator of W/(c+2)^p at the last level.
        num = power(j0[::-1], b)
        if f:
            num = mul(num, derivative(p0)[::-1])
        den = mul(power(p0[::-1], r + f), power((1, 2), p))
        delta = (b - r) * a - b - f - p + 1
        return delta, divide_at_zero(num, den, max(0, (b * (m - stop) + b) // 2 + delta + 1))

    def add(table, key, weight):
        table[key] = table.get(key, 0) + weight

    def evaluate(pole):
        states = {}
        for i in range(5):
            weight = comb(4, i) * (-1) ** i * 2 ** (4 - i)
            f = int(pole == 4)
            add(states, (k - i, f, 0), weight * (6 - i if f else 4))
        total = 0
        for ell in range(m, stop - 1, -1):
            new = {}
            for (r, f, s), weight in states.items():
                if not weight or r > b:
                    continue
                if r + f <= 0:
                    jet = terminal(ell, r, f, pole)
                    total += weight * sum(
                        comb(s, i) * (-2) ** (s - i) * jet[pole - 1 - i]
                        for i in range(min(s + 1, pole)))
                    continue
                if ell == stop:
                    delta, v = low(r, f, pole)
                    if s + delta >= 0:
                        total += weight * v[s + delta]
                    continue
                for j in range(b - r + 1):
                    t = 2 * r + 2 * j - b
                    u = weight * 2 ** b * (-1) ** j * comb(r + f + j - 1, j)
                    if f:
                        add(new, (t + 2, 0, s + j), u)
                        add(new, (t, 1, s + j), 2 * u)
                    else:
                        add(new, (t, 0, s + j), u)
            states = new
        return total

    return Fraction(evaluate(4) + evaluate(5), 16 * b * 4 ** (10 * m))


def trace(m):
    return tuple(coefficient(m, k) for k in range(5))


def check_small():
    from check_depth_block import power_trace

    for m in range(1, 7):
        p, j = list(forward((0, 1), m))[-1]
        f = mul(j, p)
        # Exact division of 2-P by c+2 by descending powers.
        v = [2 - p[0]] + [-x for x in p[1:]]
        q = [0] * (len(p) - 1)
        for i in range(len(q) - 1, -1, -1):
            q[i] = v[i + 1]
            v[i] -= 2 * q[i]
        assert v[0] == 0
        weight = tuple(Fraction(x, 16 * 4 ** (10 * m)) for x in mul(power(q, 4), power(j, 6)))
        coeffs = trace(m)
        for target in range(-2, 3):
            expected = power_trace(tuple(map(Fraction, f)), weight, target)
            assert sum(u * target ** i for i, u in enumerate(coeffs)) == expected


def solve(rows, rhs):
    """Solve a square system, allowing several right hand sides."""
    a = [list(map(Fraction, x + y)) for x, y in zip(rows, rhs)]
    n = len(rows)
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        a[i], a[j] = a[j], a[i]
        v = a[i][i]
        a[i] = [x / v for x in a[i]]
        for j in range(n):
            if i != j and a[j][i]:
                v = a[j][i]
                a[j] = [x - v * y for x, y in zip(a[j], a[i])]
    return tuple(tuple(row[n:]) for row in a)


@lru_cache(None)
def interpolation(level):
    # h=4^(-ell), basis h^a ell^j. Degree in each is at most level.
    n = (level + 1) ** 2
    v = [[Fraction(i ** j, 4 ** (i * a))
          for a in range(level + 1) for j in range(level + 1)]
         for i in range(1, n + 1)]
    return solve(v, [[int(i == j) for j in range(n)] for i in range(n)])


JETS = list(forward((-2, 1), 26, 5))


@lru_cache(None)
def base(b, r, f, level):
    """The normalized polynomial terminal row, in h and ell."""
    assert r + f <= 0 and f <= level <= 4
    n = (level + 1) ** 2
    samples = []
    for i, (p, j) in enumerate(JETS[1:n+2], 1):
        a = mul(power(j, b, 5), power(p, -r-f, 5), 5)
        if f:
            a = mul(a, derivative(p), 5)
        z = a[level-f] if len(a) > level-f else 0
        samples.append(Fraction(z, 4 ** (i * (b + level))))
    coeff = [sum(u * v for u, v in zip(row, samples)) for row in interpolation(level)]
    width = level + 1
    result = tuple(tuple(coeff[j:j+width]) for j in range(0, n, width))
    i = n + 1
    assert samples[-1] == sum(t * Fraction(i ** j, 4 ** (i * a))
                              for a, row in enumerate(result) for j, t in enumerate(row))
    return result


def arrows(b, r, f):
    """Coefficients before multiplication by (-c)^i. Target row is (s,g)."""
    for i in range(b-r):
        s = 2 * (r + i) - b
        coeff = 2 ** b * comb(r + f + i - 1, i)
        if f and s + 2 < b:
            yield s + 2, 0, i, coeff
        yield s, f, i, (1 + f) * coeff


@lru_cache(None)
def solve_level(b, level, n):
    """Active rows of the asymptotic expansion at h^n, normalized at level."""
    assert 0 <= n < level <= 4
    alpha = 4 ** (b + level - n)
    keys = [(r, f) for f in (0, 1) for r in range(1-f, b)]
    mat = [[alpha * int(i == j) for j in keys] for i in keys]
    rhs = [[Fraction(0) for _ in range(level + 1)] for _ in keys]
    for i, (r, f) in enumerate(keys):
        for t, g, j, u in arrows(b, r, f):
            for s in range(1 + min(j, level - f)):
                loss = s + f - g
                if loss > n:
                    continue
                mul_s = u * (-1) ** s * comb(j, s) * 2 ** (j-s)
                if not loss and t + g > 0:
                    mat[i][keys.index((t, g))] -= mul_s
                else:
                    row = expansion(b, t, g, level-loss, n-loss)
                    for a, coeff in enumerate(row):
                        rhs[i][a] += mul_s * coeff
    out = [[Fraction(0) for _ in range(level + 1)] for _ in keys]
    for a in range(level, -1, -1):
        v = [[row[a] - alpha * sum(comb(j, a) * result[j]
                                   for j in range(a+1, level+1))]
             for row, result in zip(rhs, out)]
        for dest, value in zip(out, solve(mat, v)):
            dest[a] = value[0]
    return dict(zip(keys, out))


def expansion(b, r, f, level, n):
    if r >= b:
        return ()
    if r + f <= 0:
        return base(b, r, f, level)[n]
    return solve_level(b, level, n)[r, f]


def correction(k, n):
    """Polynomial in m for the term h^n xi^k in S_m(xi/h)."""
    b = 6 - k
    out = [Fraction(0) for _ in range(5)]
    for i in range(5):
        for f in (0, 1):
            u = Fraction(comb(4, i) * (-1) ** i * (6-i if f else 4), b * 2 ** i)
            for a, x in enumerate(expansion(b, k-i, f, 4, n)):
                out[a] += u * x
    return tuple(out)


def check_spectrum():
    # On the nonzero parity of each block the weighted column sum is exact.
    for b in range(2, 15):
        for f in (0, 1):
            active = range(1-f, b)
            v = {r: 2 ** (r+f-1) if (b-r) % 2 == 0 else 0 for r in active}
            left = dict.fromkeys(active, 0)
            for r in active:
                for t, g, i, a in arrows(b, r, f):
                    if g == f and t in active:
                        assert (b-t) % 2 == 0
                        left[t] += v[r] * 2 ** i * a
            assert left == {r: 4 ** (b+f-1) * v[r] for r in active}


def check_corrections():
    q = Fraction
    leading = [q(174752,492567075), -q(14384317,10508097600),
               q(7192631,4849891200), -q(40427,101039400), q(1133,146966400)]
    for k in range(5):
        assert correction(k, 0)[0] == leading[k]
        for n in range(4):
            assert not any(correction(k, n)[n+1:])
    assert correction(0, 1)[:2] == (q(81017476,193806199125), -q(5528,2525985))
    assert correction(4, 3)[:3] == (q(280193,16329600), -q(82679,5598720),
                                    q(403,124416))
    # Finite comparisons only. The asymptotic proof is in FastReturnTrace.md.
    for m in (12, 17, 24):
        for k, u in enumerate(trace(m)):
            v = sum(a * q(m ** i, 4 ** (m*n))
                    for n in range(4)
                    for i, a in enumerate(correction(k, n)))
            assert abs(u * 4 ** (k*m) - v) < q(m ** 4, 4 ** (4*m))


def exterior_series(cap):
    """Coefficients of C(1/t) in ReturnGenerator, up to t^(cap-1)."""
    p, j = (1,), (1,)
    out = [Fraction(0) for _ in range(cap)]
    out[1] = Fraction(1)
    for ell in range(cap-2):
        d = 2 ** ell
        next_p = list(mul(p, p, cap))
        if 2*d-1 < cap:
            next_p += [0] * (2*d-len(next_p))
            next_p[2*d-1] += 1
        q = tuple((2*d-1-2*i)*x for i, x in enumerate(p))
        num = mul(mul(j, j, cap), q, cap)
        den = mul(p, next_p, cap)
        for i, x in enumerate(divide_at_zero(num, den, cap-ell-2)):
            out[i+ell+2] += Fraction(4*x, (-8) ** (ell+1))
        j, p = tuple(2*x for x in mul(j, p, cap)), tuple(next_p)
    return out


def check_generator():
    limit = 28
    coeff = exterior_series(limit+1)
    assert coeff[:3] == [0, 1, Fraction(-1, 2)]
    jets = list(forward((-2, 1), limit, 5))
    d, a, j2 = (0,), 0, 0
    for m in range(1, limit+1):
        p, j = jets[m]
        der = derivative(p)
        previous_j2 = j2
        j2 = mul(j, j, 5)[4] if len(j) >= 3 else 0
        w = mul(mul(jets[m-1][1], jets[m-1][1], 4), der, 4)
        u = mul((16, -8), d, 4)
        d = tuple((u[i] if i < len(u) else 0)
                  + (4*w[i] if i < len(w) else 0) for i in range(4))
        exterior = -sum(coeff[i] * Fraction(comb(m-i, 3), (-2) ** i)
                        for i in range(1, m-2)) * Fraction(1, 8)
        previous_a, a = a, d[3] + 16 ** m * exterior
        q = Fraction(j2, 8) - 4*previous_j2 + a/16 - 6*previous_a
        assert q == 4 ** (10*m) * coefficient(m, 4)


def check_lift():
    # Sample rational fixed points for the scalar lift at finite depth.
    for beta in (Fraction(5, 2), Fraction(3), Fraction(13, 6)):
        c = beta - beta**2
        sigma = beta + c
        lam = -8*c
        p, j, v = c, 1, 1
        d = 0
        accum = (2*beta - 3) / ((2*beta - 1)*sigma)
        for ell in range(7):
            l = (p*v + beta/(2*beta-1))/(p*p - beta**2)
            assert accum == (j*j*l - d)/lam**ell
            h = (p*v + (beta-1)/(2*beta-1))/(p*p + sigma)
            accum += 4*sigma*j*j*(l-h)/lam**(ell+1)
            d = lam*d + 4*j*j*(2*p*v+1)
            j, p, v = 2*p*j, p*p+c, 2*p*v+1


if __name__ == "__main__":
    check_small()
    check_spectrum()
    check_corrections()
    check_generator()
    check_lift()
    print("Exact Newton, transfer, spectral, asymptotic, generator and lift checks passed.")
