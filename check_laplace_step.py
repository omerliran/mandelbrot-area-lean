"""Exact checks for LaplaceStep. Only the Python standard library is needed."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def mul(a, b, limit=None):
    length = len(a) + len(b) - 1
    if limit is not None:
        length = min(length, limit + 1)
    result = [0] * length
    for j, x in enumerate(a[:length]):
        if x:
            for k, y in enumerate(b[: length - j]):
                result[j + k] += x * y
    return result


def successor(h):
    """The entries in h are in ascending u order and descending c order."""
    hh = mul(h, h)
    hh[-2] += 1
    return hh


def power_coeff(h, alpha, n):
    """Use h C' = alpha h' C for C=h^alpha at h(0)=1."""
    assert h[0] == 1
    c = [Q(1)]
    p, q = alpha.numerator, alpha.denominator
    for k in range(1, n + 1):
        c.append(sum((((p + q) * i - q * k) * h[i] * c[k - i]
                      for i in range(1, min(k + 1, len(h)))), Q(0)) / (k * q))
    return c[n]


def inverse(h, m):
    d = len(h) - 1
    return -power_coeff(h, Q(m, d), m + 1) / m


def next_inverse(h, m):
    d = len(h) - 1
    alpha = Q(m, 2 * d)
    coeff, value = Q(1), Q(0)
    for j in range((m + 1) // (2 * d - 1) + 1):
        value += coeff * power_coeff(h, 2 * (alpha - j), m + 1 - (2 * d - 1) * j)
        coeff *= (alpha - j) / (j + 1)
    return -value / m


def check_shift(h, m):
    d = len(h) - 1
    a = h[::-1]
    alpha = Q(m, d)
    row = [power_coeff(h, alpha, m + 1 + j) for j in range(d - 1)]
    higher = [power_coeff(h, alpha + 1, m + d + j + 1) for j in range(d - 1)]
    for j in range(d - 1):
        rem = [0] * j + a
        q = [0] * (j + 2)
        for k in reversed(range(j + 2)):
            q[k] = Q(rem[d - 1 + k], d)
            for i in range(1, d + 1):
                rem[i - 1 + k] -= q[k] * i * a[i]
        assert not any(rem[d - 1:])
        u = sum(i * q[i] * higher[i - 1] for i in range(1, len(q)))
        v = sum(rem[i] * row[i] for i in range(d - 1))
        assert higher[j] + d * u / (m + d) == v


def faber(b):
    """Recover monic P from b_0 through b_{d-1} by Faber polynomials."""
    polys = [[1], [1, -b[0]]]
    for k in range(2, len(b) + 1):
        f = mul([1, -b[0]], polys[-1])
        for j in range(1, k - 1):
            for i, x in enumerate(polys[k - 1 - j]):
                f[i + 1 + j] -= b[j] * x
        f[k] -= k * b[k - 1]
        polys.append(f)
    return polys[-1]


def trace_extension(b, d):
    """[w^(-d)] X(w)^k vanishes by the polynomial Newton sum over all branches."""
    k = len(b) + 1 - d
    f = [1] + b
    p = f
    for _ in range(1, k):
        p = mul(p, f, d + k)
    return Q(-1, k) * (p[d + k] if d + k < len(p) else 0)


def recover(d, squares):
    """Exact search using normalized absolute coefficients, with b_0 translated away."""
    from math import isqrt

    def sqrt_q(x):
        y = Q(isqrt(x.numerator), isqrt(x.denominator))
        assert y * y == x
        return y

    choices = [[0]]
    for j in range(1, d):
        x = sqrt_q(squares[j])
        if j <= 2 or not x:
            choices.append([x if j != 2 else -x])
        else:
            choices.append([x, -x])

    candidates = [list(b) for b in product(*choices)]
    counts = [(d - 1, len(candidates))]
    for m in range(d, len(squares)):
        if len(candidates) == 1:
            break
        filtered = []
        for b in candidates:
            next_b = trace_extension(b, d)
            if next_b**2 == squares[m]:
                filtered.append(b + [next_b])
        if len(filtered) != len(candidates):
            counts.append((m, len(filtered)))
        candidates = filtered
    assert len(candidates) == 1
    chosen = candidates[0][:d]
    chosen[0] = Q(-1, 2)
    return faber(chosen), counts


def check_bessel(h):
    # For P_1, I_1(t) / (Gamma(3/2)t^(-1/2)) =
    # exp(-t/32) I_0^Bessel(t/32). Compare exact rational coefficients.
    ratio = Q(2)
    for k in range(1, 17):
        m = 2 * k - 1
        lhs = -m * inverse(h, m)**2 * ratio
        rhs = sum(Q((-1)**k * comb(k, 2 * j) * comb(2 * j, j),
                    4**j * 32**k * factorial(k)) for j in range(k // 2 + 1))
        assert lhs == rhs
        ratio /= Q(-m, 2)


def square_algebra(squares):
    """Sparse squarefree basis encoded by bit masks. No square roots."""
    basis = [1]
    for s in squares:
        basis += [s * b for b in basis]

    class Element:
        def __init__(self, value):
            if isinstance(value, dict):
                self.terms = {i: q for i, q in value.items() if q}
            else:
                self.terms = {0: Q(value)} if value else {}

        def __neg__(self):
            return Element({i: -q for i, q in self.terms.items()})

        def __add__(self, other):
            if not isinstance(other, Element):
                other = Element(other)
            result = self.terms.copy()
            for i, q in other.terms.items():
                result[i] = result.get(i, 0) + q
            return Element(result)

        __radd__ = __add__

        def __mul__(self, other):
            if not isinstance(other, Element):
                other = Element(other)
            result = {}
            for i, p in self.terms.items():
                for j, q in other.terms.items():
                    mask = i ^ j
                    result[mask] = result.get(mask, 0) + p * q * basis[i & j]
            return Element(result)

        __rmul__ = __mul__

        def trace(self):
            return len(basis) * self.terms.get(0, Q(0))

    return Element, len(basis)


def pure_update(d, squares, last):
    # Construct the sign algebra. b_0, b_1, b_2 are fixed by normalization.
    unknowns = [i for i in range(3, d) if squares[i]]
    element, dim = square_algebra([squares[i] for i in unknowns])
    b = [element(0) for _ in range(d)]
    b[:min(d, 3)] = list(map(element, [Q(-1, 2), Q(1, 8), Q(-1, 4)][:d]))
    for k, j in enumerate(unknowns):
        b[j] = element({1 << k: Q(1)})

    g = element(0)
    for m in range(d, d + 3):
        b.append(trace_extension(b, d))
        diff = b[m] * b[m] + (-squares[m])
        g = g + diff * diff

    # Characteristic polynomial using Newton's identities on traces.
    traces = [dim]
    ch = [Q(1)]
    power = element(1)
    for i in range(1, dim + 1):
        power = power * g
        traces.append(power.trace())
        ch.append(-sum(ch[i - k] * traces[k] for k in range(1, i + 1)) / i)
    assert ch[-1] == 0 and ch[-2] != 0
    projector = element(0)
    for coeff in ch[:-1]:
        projector = projector * g + coeff
    projector = projector * (1 / ch[-2])
    assert projector.trace() == 1 and not (projector * g).terms
    assert (projector * projector).terms == projector.terms

    # Projection commutes with all subsequent operations in the selected factor.
    projected = [(projector * v).trace() for v in b]
    for m in range(len(projected), last + 1):
        projected.append(trace_extension(projected, d))
    f = [1] + projected
    powers = [f]
    for _ in range((last + 1) // (2 * d - 1)):
        powers.append(mul(powers[-1], f))
    for m in range(1, last + 1):
        alpha = Q(m, 2 * d)
        coeff, value = Q(1), Q(0)
        for j in range((m + 1) // (2 * d - 1) + 1):
            i = m + 1 - (2 * d - 1) * j
            value += coeff * Q(m - 2 * d * j, m * (j + 1)) * powers[j][i]
            coeff *= (alpha - j) / (j + 1)
        yield value**2


def main():
    h = [1, 0]
    for n in range(1, 5):
        h = successor(h)
        d = 2**n
        if n == 1:
            check_bessel(h)
        squares = [None] + [inverse(h, m)**2 for m in range(1, 2 * d + 6)]
        recovered, counts = recover(d, squares)
        assert recovered == h
        print("degree", d, "remaining candidates (last index, count)", counts)
        if d <= 8:
            out = list(pure_update(d, squares[:d+3], 4 * d + 2))
            assert out == [inverse(successor(h), m)**2 for m in range(1, 4 * d + 3)]
        for m in range(1, 4 * d + 3):
            b = next_inverse(recovered, m)
            assert b == inverse(successor(h), m)
            if m <= 2 * d - 3:
                assert b == inverse(h, m)
        for m in (1, d - 1, d, d + 2):
            check_shift(h, m)
    for h in ([1, 3, 2, 4], [1, -1, 1, 0, -5, 5]):
        d = len(h) - 1
        b = [-Q(h[1], d)] + [inverse(h, m) for m in range(1, d)]
        assert faber(b) == list(h)
        for m in range(d, 3 * d):
            check_shift(h, m)
            b.append(trace_extension(b, d))
            assert b[m] == inverse(h, m)
    print("All exact tests passed.")


if __name__ == "__main__":
    main()
