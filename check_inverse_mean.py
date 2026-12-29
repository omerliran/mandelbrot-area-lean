"""Finite rational checks of the coefficient identities in InverseMean.

Uses python-flint. No estimate of the area is computed.
"""

from flint import ctx, fmpq, fmpq_poly, fmpq_series


def check_depth(m):
    d = 2**m
    ell = d - 1
    ctx.cap = 4 * ell + 5
    c = fmpq_poly([0, 1])
    p = c
    for _ in range(m):
        p = p**2 + c
    deriv = p.derivative()
    D = fmpq_series(deriv.coeffs()[::-1]) / d

    # Compute S and T from the inverse of the orbit two levels later.
    later = (p**2 + c) ** 2 + c
    log_phi = fmpq_series(later.coeffs()[::-1]).log() / (4 * d)
    terms = [(k * log_phi).exp()[k + 1] for k in range(1, ctx.cap - 1)]
    S = fmpq_series([1, 0] + terms)
    T = fmpq_series([1, fmpq(-1, 2)] + [-a / k for k, a in enumerate(terms, 1)])
    log_s = S.log()
    log_D = D.log()
    correction = T - S / d
    B = {}
    for k in range(1, 4 * ell + 1):
        q = fmpq(k, ell)
        B[k] = (q * log_D).exp()[k + 1]
        X = ((1 - q) * log_s).exp()
        expected = X[k + 1]
        if k >= 2 * ell:
            expected += (q / 2) * (correction * X)[k - 2 * ell]
        assert B[k] == expected
    assert B[ell] == B[2 * ell] == 0
    assert (-log_s).exp()[2 * ell + 1] == fmpq(-ell, d)

    def check_increment(h):
        # h is g'. Compare using the independent, perturbed orbit derivative.
        perturbed = deriv + d * h
        log_Dg = (fmpq_series(perturbed.coeffs()[::-1]) / d).log()

        def transform(poly):
            r = poly.degree()
            # x^r poly(Psi(1/x)) is holomorphic at 0.
            return r, sum(
                poly[i] * T**i * fmpq_series([0, 1]) ** (r - i)
                for i in range(r + 1)
                if poly[i]
            )

        def extract(j, u, data):
            degree, series = data
            if j + 1 + degree < 0:
                return 0
            return (series * (u * log_s).exp())[j + 1 + degree]

        linear, quadratic = transform(h), transform(h * h)
        for k in range(1, 3 * (ell - h.degree()) - 1):
            q = fmpq(k, ell)
            U = q * extract(k - ell, 2 - q, linear)
            V = q * (q - 1) / 2 * extract(k - 2 * ell, 3 - q, quadratic)
            assert (q * log_Dg).exp()[k + 1] == B[k] + U + V

    for h in [fmpq_poly([2]), fmpq_poly([1, -2, 3])]:
        check_increment(h)
    print("passed at d =", d)


for m in range(3, 7):
    check_depth(m)
