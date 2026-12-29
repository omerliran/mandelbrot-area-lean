"""Exact checks for Orders and ChangingSlope.

Run with Python 3.10+ and python-flint, without -O.
No orbit depth or Fourier cutoff is used in either infinite pairing.
"""

from functools import cache

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx
from flint import fmpq_poly as Poly

P = Poly([0, 1])


@cache
def weight(j):
    """(-1)^j binomial(P/2, j)."""
    if j == 0:
        return Poly([1])
    return weight(j - 1) * (j - 1 - P / 2) / j


def step(q, r, offset, lower):
    """Equation (5) except for the self transition."""
    result = Poly([])
    for j in range(q + 1):
        for k in range((j - offset) % 2, r + 1, 2):
            if j == k == offset == 0:
                continue
            tail = lower(q - j, r - k, (offset - j + k) // 2)
            result += weight(j) * weight(k)(P - 2 * offset) * tail(P / 2 - j)
    return 2 * result


@cache
def form(q, r, offset):
    if q + r == 0:
        return -P if offset == 0 else Poly([])
    result = step(q, r, offset, form)
    if offset:
        return result
    assert result[0] == result[1] == 0
    ans = Poly(
        [0, 0]
        + [
            result[i] * 2 ** (i - 1) / (2 ** (i - 1) - 1)
            for i in range(2, result.degree() + 1)
        ]
    )
    assert ans - 2 * ans(P / 2) == result
    return ans


def pair(q, r):
    assert q > 0 and r > 0
    if (q - r) % 2:
        return Q(0)
    return form(q, r, (q - r) // 2)(q + 1) / ((q + 1) * (r + 1))


# Independent version with two free exponents. Pair the unweighted
# coefficients (A) and those weighted by twice the first shift (B).
ctx = fmpq_mpoly_ctx.get(("x", "y"))
x, y = ctx.gens()


@cache
def mark(j, d):
    if not j:
        return x * 0 + 1
    return mark(j - 1, d) * (j - 1 - (x if d == 0 else y) / 2) / j


@cache
def ab(q, r, h):
    if not (q + r):
        return (x * 0 + int(h == 0), x * 0)
    if (q == 0 and h >= 0) or (r == 0 and h <= 0):
        return x * 0, x * 0
    A = B = x * 0
    for j in range(q + 1):
        for k in range(r + 1):
            if (h - j + k) % 2:
                continue
            if j == k == h == 0:
                continue
            a, b = ab(q - j, r - k, (h - j + k) // 2)
            if not (a or b):
                continue
            f = mark(j, 0) * mark(k, 1)
            u, v = x / 2 - j, y / 2 - k
            a = a.compose(u, v)
            A += f * a
            B += f * (2 * j * a + 2 * b.compose(u, v))
    if h:
        return A, B
    assert all(sum(t) > 1 for t in B.to_dict())
    return tuple(
        ctx.from_dict(
            {
                p: v * 2 ** (sum(p) - e) / (2 ** (sum(p) - e) - 1)
                for p, v in t.to_dict().items()
            }
        )
        for e, t in enumerate((A, B))
    )


def check_constant():
    for q in range(1, 8):
        for r in range(1, 8):
            if (q - r) % 2:
                continue
            m = (q - r) // 2
            a, b = ab(q, r, m)
            # Verify the entire polynomial identity at more points than its degree.
            for p in range(q + r + 2):
                assert form(q, r, m)(p) == b(p, p - 2 * m) - p * a(p, p - 2 * m)
            assert pair(q, r) == pair(r, q)
    assert pair(1, 1) == Q(1, 3)
    assert pair(1, 3) == -Q(1, 7)
    assert pair(2, 2) == Q(41, 105)
    assert pair(3, 3) == Q(1203, 1085)
    assert pair(2, 4) == -Q(212882129, 373309440)
    coefficients = [sum(pair(q, k - q) for q in range(1, k)) for k in (2, 4, 6)]
    assert coefficients == [Q(1, 3), Q(11, 105), Q(47178067, 559964160)]
    print("constant-slope orders 2, 4, 6:", *coefficients)


def changed(alpha, delta, order, extra_levels=0):
    """Compute B(alpha(t), delta(t)) modulo t^(order+1)."""
    assert alpha[0] == delta[0] == 0
    mod = order + 1
    inputs = []
    power = alpha
    while power:
        inputs.append((delta + power).truncate(mod))
        power = (power * power * alpha).truncate(mod)
    inputs.extend([delta] * extra_levels)

    @cache
    def block(i, q, r, m, p):
        if i == len(inputs):
            return (delta ** (q + r)).truncate(mod) * form(q, r, m)(p)
        out = Poly([])
        for j in range(q + 1):
            for k in range((m - j) % 2, r + 1, 2):
                scale = 2 * weight(j)(p) * weight(k)(p - 2 * m)
                if scale:
                    out += (
                        inputs[i] ** (j + k)
                        * scale
                        * block(i + 1, q - j, r - k, (m - j + k) // 2, p / 2 - j)
                    )
        return out.truncate(mod)

    out = Poly([])
    for q in range(1, mod):
        for r in range(1, mod - q):
            if (q - r) % 2 == 0:
                out += block(0, q, r, (q - r) // 2, Q(q + 1)) / ((q + 1) * (r + 1))
    return out


def check_changed():
    # All tests compare formal polynomials. No smallness of epsilon needed.
    t = P
    alpha = t * (1 + t) / 2
    order = 6
    # u=exp(1-1/sqrt(1-t)), so (log u)_k = -binomial(2k,k)/4^k.
    from math import comb

    u = Poly([1])
    for j in range(1, order):
        u[j] = -sum(k * Q(comb(2 * k, k), 4**k) * u[j - k] for k in range(1, j + 1)) / j
    delta = t * u
    val = changed(alpha, delta, order)
    assert val[2] == Q(1, 3)
    assert val == changed(alpha, delta, order, extra_levels=1)
    assert changed(Poly([]), delta, order) == (
        delta**2 / 3 + delta**4 * Q(11, 105) + delta**6 * Q(47178067, 559964160)
    ).truncate(order + 1)
    assert changed(alpha, Poly([]), order) == (alpha**4 / 64 + alpha**6 / 8).truncate(
        order + 1
    )
    print("variable inputs and constant tail checked through order", order)


if __name__ == "__main__":
    check_constant()
    check_changed()
