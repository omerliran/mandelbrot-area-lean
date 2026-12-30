"""Check the one-iterate obstruction of SimpleTwo.md over finite fields.

Requires python-flint. No numerical roots, area approximations, or external data.
The independent input is each irreducible polynomial of exact degree d over F_2.
Its conjugates give the same ranks and orders.
"""

from collections import Counter

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

F2 = fmpz_mod_poly_ctx(2)


def test_one(modulus, n, sharp=False):
    d = modulus.degree()
    field = fq_default_ctx(modulus=modulus, var="a")
    alpha = field.gen()
    polynomials = fq_default_poly_ctx(field)
    u = polynomials.gen()
    xi = u + alpha
    c = xi**2 + xi
    N = 2**n
    if sharp:
        assert d >= 3 and n < d and N >= d
    else:
        assert n % 2 == 1 and N > 2 * d + 2

    # The actual orbit and the forced recursion if g(c) were zero.
    x = c
    p = polynomials(0)
    for j in range(1, n):
        p = x * p + x**2
        x = x**2 + c
    assert x == xi**N + xi
    assert p.degree() <= N if sharp else p.degree() < N

    # The limiting cycle in phase n. Solve the affine recurrence on it.
    first = xi + alpha**N
    assert x - first == u**N
    a = first
    A = polynomials(1)
    Q = polynomials(0)
    for j in range(d):
        assert a[0].is_zero() == ((n + j) % d == 0)
        Q = a * Q + a**2
        A = a * A
        a = a**2 + c
    assert a == first
    assert A.degree() == d and A[d] == field(1) and A[0].is_zero()
    assert Q.degree() == d + 1 and Q[d + 1] == field(1)

    # The denominator A-1 is a unit at u=0. The order of the discrepancy
    # detects the order of g(c) mod 2 after subtracting the earlier returns.
    error = p * (A - 1) - Q
    order = next(k for k in range(error.degree() + 1) if not error[k].is_zero())
    assert order < (N if sharp else N - 1)
    result = order - (n - 1) // d
    assert result >= 1
    return result


def check(max_period):
    X = F2.gen()
    seen = {}
    for d in range(1, max_period + 1):
        n = 1
        while 2**n <= 2 * d + 2:
            n += 2
        results = Counter()
        _, factors = (X ** (2**d) + X).factor()
        for m, exponent in factors:
            assert exponent == 1
            if m.degree() == d:
                order = test_one(m, n)
                if d >= 3:
                    assert test_one(m, (d - 1).bit_length(), sharp=True) == order
                results[order] += d
        seen[d] = sum(results.values())
        assert sum(seen[j] for j in seen if d % j == 0) == 2**d
        # alpha and alpha+1 give the same parameter. The orders count alpha.
        print(f"d={d:2d}  n={n}  orders={dict(sorted(results.items()))}", flush=True)


if __name__ == "__main__":
    check(14)
