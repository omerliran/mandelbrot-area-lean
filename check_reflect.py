"""Exact checks for Reflect.md. Requires python-flint."""
from flint import fmpz_poly as Poly, fmpz_mat as Mat, fmpq as Rat


def fractional_series(p, a, length):
    """x^(-a*deg p) p(x)^a as a series in 1/x."""
    d = p.degree()
    assert p[d] == 1
    y = [Rat(1)]
    for k in range(1, length):
        y.append(sum(((a + 1)*i - k)*p[d - i]*y[k - i]
                     for i in range(1, min(k, d) + 1))/k)
    return y


def check(m):
    x = Poly([0, 1])
    p = x
    basis = [Poly([1])]
    for _ in range(m):
        basis.extend([p*b for b in basis])
        p = p*p + x
    d = p.degree()
    cols = Mat([[b[i] for b in basis] for i in range(d)])
    inverse = cols.inv(integer=True)

    # Equation (1). Constant coefficients at infinity by monic division.
    for i, b in enumerate(basis):
        for j in range(i, d):
            assert ((basis[j]*b)//p)[0] == int(i + j == d)

    # Equations (5) and (6) from parameter residues.
    means = [Rat(0)]*d
    source = [Rat(0)]*d
    means[0] = 1
    source[1] = Rat(1, 4)
    for j in range(1, m + 1):
        h = 2**j
        means[h - 1] = Rat(1, h) - 1
        if j > 1:
            source[h - 2] = means[h - 1]
            source[h - 1] = 1 - Rat(1, 2*h)

    pp = p*p + x
    deriv = x*pp.derivative()
    for k, b in enumerate(basis):
        assert ((b*deriv)//pp)[0] == (2*d)*means[k]
        assert (((2*x + 1)*b*deriv)//pp)[0] == (4*d)*source[k]

    # Equation (7), independent comparison to Lagrange inversion.
    for n in range(1, d):
        terms = fractional_series(pp, Rat(n, 2*d), n + 2)
        coords = [sum(inverse[k, j]*terms[n - j]
                      for j in range(k, n + 1)) for k in range(n + 1)]
        assert n*sum(source[k]*coords[k] for k in range(n + 1)) == -(n + 1)*terms[n + 1]
    print("Verified depth", m)


if __name__ == "__main__":
    for depth in range(1, 8):
        check(depth)
