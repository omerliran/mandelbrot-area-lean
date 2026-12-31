"""Finite exact examples for TreeHeights.md and TreeArea.md. Python 3.10+."""

from fractions import Fraction as F
from math import comb


def catalan(i):
    return comb(2 * i, i) // (i + 1)


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def small():
    # At argument 4c, H and Q have integer coefficients.
    p = [0, 1]
    q = [1]
    for n in range(1, 10):
        d = 2 ** (n - 1)
        h = [j * p[j] for j in range(1, d + 1)]
        surv = [F(p[j], catalan(j - 1)) for j in range(1, d + 1)] + [0]
        probs = [surv[j] - surv[j + 1] for j in range(d)]
        assert sum(probs) == 1
        for j, prob in enumerate(probs):
            assert (prob > 0 if j >= n - 1 else prob == 0)
            hnext = h[j + 1] if j + 1 < d else 0
            assert 2 * q[j] == 2 * (2 * j + 1) * h[j] - (j + 1) * hnext
            assert q[j] == prob * (2 * j + 1) * comb(2 * j, j)
        pq, hq = mul(p, q), mul(h, q)
        q = [2 * a for a in pq]
        for j, v in enumerate(hq, 1):
            assert 4 * v % j == 0
            q[j] += 4 * v // j
        p = mul(p, p)
        p[1] += 1
    print("Exact Q, H, Catalan ratios, positivity and mass at heights 0 through 8")


def top(d, width):
    # Reverse each p and keep only the required coefficients.
    t = [1]
    degree = 1
    while degree < d:
        degree *= 2
        t = mul(t, t)[:width]
        if degree <= width:
            assert len(t) == degree - 1
            t.append(1)
    assert degree == d and len(t) == width
    return t


def check(d):
    k, s = 7 * d // 8, d // 1000
    u = comb(k + s, s)
    base = catalan(k - 1)
    dt = {}
    for r in range(s + 1):
        value = F(2 * u * (-1) ** r * comb(s, r) * catalan(k + r - 1), base)
        assert value.denominator == 1 and value.numerator % 2 == 0
        dt[k + r] = value.numerator
    assert dt[k] == 2 * u
    t = top(d, d - k + 2)
    prev = top(d // 2, d - k + 2)
    dw = []
    for j in range(k, k + s + 2):
        a, b = dt.get(j - 1, 0), dt.get(j, 0)
        delta = F(a, catalan(j - 2)) - F(b, catalan(j - 1))
        dw.append(delta)
        r = j - k
        assert base * delta == -2 * u * (-1) ** r * comb(s + 1, r)
        dj = (4 * j - 6) * t[d - j + 1] - j * t[d - j]
        ddj = (4 * j - 6) * a - j * b
        assert (j - 1) * dj >= d * (2 * d - 2) * prev[d - j + 1] > 0
        # 2^ceil(d/32) > exp(0.02d)
        assert abs(ddj) << ((d + 31) // 32) < dj
    for power in range(s + 2):
        change = sum(delta * (k - 2 + i) ** power for i, delta in enumerate(dw))
        assert (change == 0) == (power <= s)
    print(f"Degree {d} preserved moments 0 through {s} and changed {s + 1}")


if __name__ == "__main__":
    small()
    for degree in (1024, 2048, 4096):
        check(degree)
