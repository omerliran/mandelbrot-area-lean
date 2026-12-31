"""Exact rational checks of the reflected trace in PhaseTimes.md.

Compare the complete fixed-point polynomial with the critical orbit
series. All test multipliers are real. No area estimates are involved.
"""

from fractions import Fraction as Q
from sys import argv


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(a, b, sign=1):
    out = list(a) + [Q(0)] * max(0, len(b) - len(a))
    for j, x in enumerate(b):
        out[j] += sign * x
    return trim(out)


def mul(a, b):
    out = [Q(0)] * (len(a) + len(b))
    for j, x in enumerate(a):
        if x:
            for k, y in enumerate(b):
                if y:
                    out[j + k] += x * y
    return trim(out)


def divide(a, b):
    assert b and b[-1]
    a = list(a)
    q = [Q(0)] * (len(a) - len(b) + 1)
    while len(a) >= len(b):
        j = len(a) - len(b)
        u = a[-1] / b[-1]
        q[j] = u
        for k, y in enumerate(b):
            a[j + k] -= u * y
        trim(a)
    return q, a


def invert(a, mod):
    r, s = mod, divide(a, mod)[1]
    u, v = [], [Q(1)]
    while s:
        q, t = divide(r, s)
        r, s = s, t
        u, v = v, add(u, mul(q, v), -1)
    assert len(r) == 1
    out = [x / r[0] for x in u]
    assert divide(mul(out, a), mod)[1] == [Q(1)]
    return out


def fixed_trace(iterate, p, lam, n):
    fixed = add(iterate, [Q(0), Q(1)], -1)
    mu = [k * x for k, x in enumerate(iterate)][1:]
    hit = p and n % p == 0
    if hit and lam == 0:
        # Remove the orbit of 0 before inverting the multiplier.
        factor = [Q(0), Q(1)] if p == 1 else [Q(0), Q(1), Q(1)]
        fixed, rem = divide(fixed, factor)
        assert not rem
        mu = mul(mu, factor)
    # Lagrange interpolation gives the sum of 1/(mu*(mu-1)).
    # After removal, mu-1 is the derivative of fixed times the removed factor.
    inv = invert(mu, fixed)
    total = inv[-1] if len(inv) == len(fixed) - 1 else Q(0)
    if hit and lam:
        a = lam ** (n // p)
        total -= p / (a * (a - 1))
        total += p * a * a / (1 - a)
    return total / n


def orbit_series(c, p, lam, n):
    terms = [Q(1)]
    x, derivative = c, Q(1)
    stop = p - 1 if p and not lam else n
    for _ in range(stop):
        derivative *= 2 * x
        terms.append(1 / derivative)
        x = x * x + c
    if p:
        # At a center use U(t,b) = B_b(t) (1-t^p/2) by OrbitPhase (8).
        factors = [Q(1), 1 / lam] if lam else [Q(1, 2)]
        for f in factors:
            terms = add(terms, [Q(0)] * p + mul(terms, [-f]))
    terms += [Q(0)] * (n + 1 - len(terms))
    logs = [Q(0)]
    for k in range(1, n + 1):
        logs.append(terms[k] - sum((j * logs[j] * terms[k-j]
                                    for j in range(1, k)), Q(0)) / k)
    return logs


def check(c, p, lam, n):
    h = orbit_series(c, p, lam, n)
    iterate = [Q(0), Q(1)]
    for j in range(1, n + 1):
        iterate = add(mul(iterate, iterate), [c])
        predicted = -h[j]
        if p and j % p == 0:
            k = j // p
            a = lam ** k
            predicted += (a + a * a) / ((1 - a) * k)
        actual = fixed_trace(iterate, p, lam, j)
        assert isinstance(actual, Q) and isinstance(predicted, Q)
        assert actual == predicted, (c, p, j, actual, predicted)
    print("c =", c, "  period =", p or "escape", "  checked through", n)


if __name__ == "__main__":
    depth = int(argv[1]) if len(argv) > 1 else 5
    for m in (Q(0), Q(1, 2), Q(-1, 3)):
        check(m / 2 - m * m / 4, 1, m, depth)
        check(-1 + m / 4, 2, m, depth)
    check(Q(1), 0, None, depth)
