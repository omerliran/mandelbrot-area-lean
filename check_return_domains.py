"""Exact algebra checks for ReturnDomains sections 1, 3 and 4.

Use Python 3.10+ and python-flint 0.9.0 from this directory.
Work in the quotient by the full exact-period polynomial of each period.
Analytic inequalities and limits are outside these tests.
"""

from check_clock_sheets import Jets, X, centers, one, zero

if not __debug__:
    raise RuntimeError("Please enable assertions.")


def check_period(p, modulus, laps=4, count=7):
    jets = Jets(modulus)
    inv = jets.inv

    def scale(a, factor):
        return [v * factor % modulus for v in a]

    def add(a, b):
        assert len(a) == len(b)
        return [x+y for x, y in zip(a, b)]

    def mul(a, b):
        return jets.product(a, b, min(len(a), len(b)))

    def diff(a):
        return [i*v for i, v in enumerate(a) if i]

    # Direct parameter jets in h=c-b and spatial products.
    c = jets.translate(X, count)
    x = [[zero]*count]
    d = [[one] + [zero]*(count-1)]
    for _ in range((laps+1)*p):
        x.append(add(mul(x[-1], x[-1]), c))
        d.append(mul(d[-1], scale(x[-1], 2)))

    D, A = d[p-1][0], x[p][1]
    invD, invA = inv(D), inv(A)
    tau = [zero]
    for j in range(1, p+1):
        tau.append(tau[-1] + inv(d[j-1][0]))
    assert (D*tau[p] - A) % modulus == 0

    v = [zero, D*D % modulus]+[zero]*(count-2)
    W = [zero]*count
    B = [one]+[zero]*(count-1)
    deriv = [zero]*(count-1)
    for m in range(laps+1):
        # Discrepancies via (4), including the residual partial block.
        w2 = mul(W, W)
        e = w2
        errors = [None]
        for j in range(1, p+1):
            if j > 1:
                coeff = d[j-2][0]*inv(2*x[j-1][0])*invD**2
                e = add(e, scale(mul(e, e), coeff))
            e = add(e, scale(v, inv(d[j-1][0])))
            errors.append(add(add(e, scale(w2, -1)), scale(v, -tau[j])))
            dj = d[j-1][0]
            y = scale(e, dj*invD**2)
            y[0] += x[j][0]
            assert y == x[m*p+j]

        # Partial derivatives with the incoming w held fixed.
        Fw = [one]+[zero]*(count-1)
        Fu = [zero]*count
        for i in range(m*p, (m+1)*p):
            factor = scale(x[i], 2)
            Fw = mul(factor, Fw)
            Fu = mul(factor, Fu)
            Fu[0] += invA
        if m:
            B = mul(B, Fw)
        assert mul(B, d[p-1]) == d[(m+1)*p-1]
        deriv = add(mul(Fw, deriv), Fu[:-1])
        W = e
        assert W == scale(x[(m+1)*p], D)
        assert deriv == scale(diff(W), invA*invD)

        # Formula (12) before taking bounds on the errors.
        for j in range(1, p+1):
            y = x[m*p+j]
            N = D*invA*inv(d[j-1][0])
            remainder = add(errors[j], scale(errors[p], -1))
            rhs = add(deriv, scale(diff(remainder), invD*invA))
            rhs[0] += (tau[j]*D*invA - one) % modulus
            assert rhs == scale(diff(y), N)
            assert add(mul(c, rhs), scale(y[:-1], N)) == scale(diff(mul(c, y)), N)


if __name__ == "__main__":
    for p, modulus in centers(6).items():
        if p > 1:
            check_period(p, modulus)
    print("Checked all exact periods 2 through 6, four returns and every residual phase.")
