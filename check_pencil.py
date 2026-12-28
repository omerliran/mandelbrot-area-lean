"""Exact interpolation check for BinaryPencil.md. Requires python-flint."""
from flint import fmpz_mat as Matrix, fmpz_poly as Polynomial


def pencil(p, t):
    d = 2**(p - 1)
    r = Matrix(d, d)
    a = Matrix(d, d)
    for i in range(d):
        u = 2
        while (i + 1) % u == 0:
            r[i + 1 - u, i] = 1
            u *= 2
        if i:
            a[i, i - 1] += 1
        ell = (2*d // (2*i + 1)).bit_length() - 1
        a[i, 2**ell * (2*i + 1) - d - 1] -= t**(ell + 1)
    a[0, d - 1] += t
    assert (r*r).is_zero()
    return a - r*a


def fixed(p, c):
    z = Polynomial([0, 1])
    f = z*z + c
    g = z
    for _ in range(p):
        g = g*g + c
    d = 2**p
    # Compute z Q(z^2+c) in the monomial basis modulo g-z.
    columns = [z]
    for _ in range(1, d):
        columns.append((columns[-1]*f) % (g - z))
    return Matrix([[x[i] for x in columns] for i in range(d)]).charpoly()


def check(p):
    d = 2**(p - 1)
    sign = -1 if p == 2 else 1
    fixed_char = [fixed(p, c) for c in range(d + 1)]
    for t in range(2*d + 1):
        char = pencil(p, t).charpoly()
        assert char.degree() == d
        for c in range(d + 1):
            assert char(c) == sign * fixed_char[c](t), (p, c, t)
    print("Verified period", p)


if __name__ == "__main__":
    for n in range(1, 8):
        check(n)
