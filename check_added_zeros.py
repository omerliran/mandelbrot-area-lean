"""Exact checks for AddedZeros.md using Python 3.10+ and python-flint 0.9.0."""

from flint import fmpq as Q
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("Please enable assertions.")

C = Poly([0, 1])


def power_sums(poly, length):
    """Ordinary root power sums from the Newton identities."""
    degree = poly.degree()
    a = [poly[degree - j] / poly[degree] for j in range(degree + 1)]
    sums = [Q(degree)]
    for j in range(1, length + 1):
        rhs = -j * a[j] if j <= degree else Q(0)
        for i in range(1, min(j - 1, degree) + 1):
            rhs -= a[i] * sums[j - i]
        sums.append(rhs)
    return sums


def euler(poly, k):
    return C * poly.derivative() + k * poly


def test_power_shift(poly, k, limit):
    d = poly.degree()
    q = euler(poly, k)
    roots = power_sums(poly, limit)
    # The logarithmic derivative of the normalized quotient gives
    # the difference of ordinary power sums with the opposite sign.
    g = Poly([1] + [v / (d + k) for v in roots[1:]])
    delta = Poly([a - b for a, b in zip(roots, power_sums(q, limit), strict=True)])
    assert (g * delta - C * g.derivative()).truncate(limit + 1) == 0


def main():
    p = C
    for n in range(9):
        d = 1 << n
        k = 1 << ((3 * n + 3) // 4)
        assert p.degree() == d and p[0] == 0 and p[1] == 1
        p_next = p * p + C
        for weight in (1, k, 2 * k):
            q = euler(p, weight)
            assert q.degree() == d and q[d] == d + weight
            assert (C**weight * p).derivative() == C ** (weight - 1) * q
            assert euler(p_next, 2 * weight) == 2 * p * q + (2 * weight + 1) * C
            test_power_shift(p, weight, 40)
        # Exact cancellation of the scalar parameter in a signed special case.
        assert euler(p_next, -1) == 2 * p * euler(p, Q(-1, 2))
        limit = min(2 * d - 2, 40)
        before = power_sums(p, limit)
        assert power_sums(p_next, limit) == [2 * x for x in before]
        p = p_next
    print(
        "Exact derivative, recurrence and Newton identities passed through degree 256."
    )


if __name__ == "__main__":
    main()
