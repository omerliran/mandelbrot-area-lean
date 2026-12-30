"""Finite tests for FourthTrace and TiltLevels. Requires python-flint.

These check signs using disjoint root enclosures, and verify Newton-sum
identities in exact arithmetic. No numerical estimate of the area is made.
"""
from flint import ctx, fmpq, fmpq_poly, fmpz_poly


def fourth_moment(mark, polynomial):
    if polynomial.degree() == 0:
        return 0
    roots = polynomial.complex_roots()
    assert sum(m for _, m in roots) == polynomial.degree()
    assert all(m == 1 for _, m in roots)
    return sum(abs(mark(w)) ** 4 * m for w, m in roots)


def fourth_signs():
    """Check the bounded-error correction need not have a fixed sign."""
    ctx.prec = 192
    z = fmpz_poly([0, 1])
    mark = z
    for n, sign in enumerate((-1, -1, 1, -1, -1, -1, -1), start=1):
        orbit = mark * mark + z
        defect = fourth_moment(mark, mark.derivative())
        defect -= fourth_moment(mark, orbit.derivative())
        assert sign * defect > 0, (n, defect)
        mark = orbit
    print("Fourth-moment signs verified through n = 7.")


def trace(poly, test):
    """Trace by the coefficient of 1/z in test times poly'/poly."""
    poly = fmpq_poly(poly)
    rem = (fmpq_poly(test) * poly.derivative()) % poly
    d = poly.degree()
    return rem[d - 1] / poly[d]


def tilted_traces():
    """Compare H-s, H-2s and opposite targets exactly, including collisions."""
    z = fmpz_poly([0, 1])
    orbit = z * z + z
    for n in range(2, 9):
        orbit = orbit * orbit + z
        H = orbit.derivative()
        D = 2**n
        T = 2**((n + 1) // 2)
        assert H.degree() == D - 1
        for s in (1, T):
            # Newton traces agree through D-2; the next changes by (D-1)s/D.
            for k in range(D - 1):
                assert trace(H - s, z**k) == trace(H - 2*s, z**k)
            jump = trace(H - 2*s, z**(D-1)) - trace(H - s, z**(D-1))
            assert jump == fmpq((D-1)*s, D)
            # For the holomorphic test zP, the opposite-target response is tiny.
            response = trace(H - s, z*orbit) - trace(H + s, z*orbit)
            assert response == -fmpq(s, 2*D)
    print("Exact unweighted and mixed holomorphic traces verified for 2 ≤ n ≤ 8.")


if __name__ == "__main__":
    fourth_signs()
    tilted_traces()
