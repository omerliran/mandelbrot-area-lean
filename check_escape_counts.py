"""Exact checks for EscapeCounts §§7–9. Python 3.10+, python-flint 0.9.0."""

from math import gcd

from flint import fmpz_poly as Poly

if not __debug__:
    raise RuntimeError("Please enable assertions.")

C = Poly([0, 1])


def orbit(z, horizon):
    out = [Poly([z])]
    for _ in range(horizon):
        out.append(out[-1] ** 2 + C)
    return out


def test_centers(x, r):
    for p in range(r + 2):
        h = gcd(r, p)
        a = x[r] + x[p]
        # For a zero of the sum, the critical orbit is periodic from
        # zero precisely when x_r also vanishes there.
        assert a.gcd(x[r]) == x[h]
        assert x[h].degree() == 2 ** (h - 1)
        assert x[h].gcd(a.derivative()) == 1

    if r >= 2:
        for a in [x[r] - x[r + 1], x[r] + x[1]]:
            assert a(-2) == 0 and a.derivative()(-2) != 0
        assert (x[r + 1] + x[r])(-2) != 0


def test_product(x, marked, z, r):
    a = Poly([z]) - C
    for j in range(r):
        a *= marked[j] + x[j + 1]
    assert a == marked[r] - x[r + 1]
    assert a.degree() == (1 << r)


def test_grid(x, marked, z, r):
    ell = 2 * r
    big = 2 ** (r * r)
    y = marked[r]
    for k in range(2 * r + 1):
        top = k if k >= r else ell
        for j in range(top + 1):
            if k >= r:
                q = x[r + 1] ** j * (x[r + 1] + x[r]) ** (k - j) + big * z * z * y ** (
                    ell - 1
                )
            else:
                q = y**j * (y + x[1]) ** (ell - j) + big * z * z * x[r + 1] ** k
            assert q.degree() == max(k, r) * (1 << r)
            assert q[q.degree()] == 1
            if z == 0:
                mult = 0
                while q(-2) == 0:
                    q, rem = divmod(q, C + 2)
                    assert rem == 0
                    mult += 1
                assert mult == (0 if k >= r else ell - j)


def test_exceptional_marks():
    # For z=±i, the first iterate is -1+c.
    y = C - 1
    beta = 1 - C - C**2
    assert (beta**2 + C - beta).truncate(3) == 0
    for n in range(2, 40):
        y = (y**2 + C).truncate(3)
        assert (y - beta) == (1 << (n - 1)) * C**2


def main():
    n = 8
    x = orbit(0, n + 1)
    for r in range(1, n + 1):
        test_centers(x, r)
    for z in (0, 1, 2):
        marked = orbit(z, n)
        for r in range(1, n + 1):
            test_product(x, marked, z, r)
            if 2 <= r <= 4:
                test_grid(x, marked, z, r)
    test_exceptional_marks()
    print("Passed center and factor checks to r=8, grid to r=4, Taylor series to n=39.")


if __name__ == "__main__":
    main()
