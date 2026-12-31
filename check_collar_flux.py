"""Exact finite checks of the cancellation in CollarFlux.md.

Run with Python 3 and SymPy. No estimate of the Mandelbrot area is used.
"""

from fractions import Fraction as Q

from sympy import ZZ, Poly, symbols


def area_correction(b, k, rho):
    """Mixed terms of the area integral, by radial integration in Section 3."""
    t = rho**k
    error = Q(0)
    for i in b:
        for j in b:
            if i >= j or (j - i) % k:
                continue
            ell = (j - i) // k
            if i > 0:
                error += (
                    t**ell
                    * b[i]
                    * b[j]
                    * (i * rho ** (2 * i) - j * (1 - rho ** (2 * i)))
                )
            elif i == -1:
                error += (
                    t**ell * b[-1] * b[j] * (-(rho ** (-2)) + j * (rho ** (-2) - 1))
                )
    return error


def by_stokes(b, k, rho):
    """Integrate the same difference by parts on the two annuli.

    The unit-circle term comes from t/(t-u^k) on the outside.
    The jump at rho contributes minus the mean flux.
    Each pole on that circle contributes the flux divided by k.
    The roots-of-unity filter computes the last sum exactly.
    """
    outer = sum(
        -i * b[i] * b[j] * rho ** (i - j)
        for i in b
        for j in b
        if i > j and (i - j) % k == 0
    )
    mean = sum(i * b[i] ** 2 * rho ** (2 * i) for i in b)
    poles = sum(
        i * b[i] * b[j] * rho ** (i + j) for i in b for j in b if (i - j) % k == 0
    )
    return outer - mean + poles


def check_flux():
    # Polarize over pairs. Include a constant term and the simple pole.
    for k in range(1, 10):
        for rho in (Q(1, 3), Q(4, 5)):
            for i in range(-1 if k >= 3 else 0, 23):
                for j in range(i, 24):
                    b = {i: Q(3, 5), j: Q(-7, 11)}
                    assert area_correction(b, k, rho) == by_stokes(b, k, rho)


def check_targets():
    # Work with each entire polynomial without solving for its roots.
    c = symbols("c")
    parameter = Poly(c, c, domain=ZZ)
    orbit = parameter
    spatial = Poly(1, c, domain=ZZ)
    for n in range(1, 9):
        spatial = 2 * spatial * orbit
        orbit = orbit * orbit + parameter
        assert spatial.degree() == 2**n - 1
        assert spatial.LC() == 2**n
        if n >= 2:
            for poly in ((n + 1) ** 8 * spatial - 1, spatial - 8**n):
                assert poly.gcd(poly.diff()).degree() == 0


if __name__ == "__main__":
    check_flux()
    check_targets()
    print("Disk and exterior flux identities and polynomial simplicity checks passed.")
