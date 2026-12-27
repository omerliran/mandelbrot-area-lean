"""Exact rational Taylor checks for ChartDeterminant.md with python-flint 0.9.0.

The tests include periods through four and use no floating point.
Run without Python's optimization flag so that every assertion is checked.
"""

from math import factorial, prod

from flint import fmpq as Q, fmpq_mat as Matrix, fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("Use Python without optimization for the exact checks.")

X = Poly([0, 1])
ONE = Poly([1])


def inverse(value, modulus):
    common, left, _ = value.xgcd(modulus)
    assert common == 1
    return left % modulus


def multiply(left, right, modulus):
    """Truncated series in w, coefficients in Q[X] modulo modulus."""
    return [sum(left[i] * right[j-i] for i in range(j+1)) % modulus
            for j in range(len(left))]


def cycle(c, z, period, modulus):
    current = z
    derivative = [ONE] + [Poly() for _ in z[1:]]
    for _ in range(period):
        derivative = multiply(derivative, [2*u for u in current], modulus)
        current = [u+v for u, v in zip(multiply(current, current, modulus), c)]
    return current, derivative


def jets(period, orbit, modulus, order):
    """Solution of f_c^p(z)=z and (f_c^p)'(z)=w at a marked center."""
    c = [X % modulus] + [Poly() for _ in range(order)]
    z = [Poly() for _ in c]
    inverse_p = inverse(orbit[-1].derivative(), modulus)
    inverse_l = inverse(2**period * prod(orbit[:-1], start=ONE), modulus)
    for j in range(1, order+1):
        ret, lam = cycle(c[:j+1], z[:j+1], period, modulus)
        z[j] = (inverse_l * (int(j == 1)-lam[j])) % modulus
        c[j] = (inverse_p * (z[j]-ret[j])) % modulus
    ret, lam = cycle(c, z, period, modulus)
    assert ret == z and lam == [0, 1] + [0]*(order-1)
    if period == 3:
        c2 = multiply(c, c, modulus)
        c3 = multiply(c2, c, modulus)
        for j in range(order+1):
            value = c3[j] + 2*c2[j] + c[j] + int(j == 0)
            if j:
                value -= (c[j-1] + 2*int(j == 1))/8
            assert value + Q(int(j == 2), 64) == 0
    return c


def binary_basis(orbit, n):
    return [prod((polynomial for bit, polynomial in enumerate(orbit[:-1])
                  if (j >> bit) & 1), start=ONE) for j in range(n)]


def columns(polynomials):
    return Matrix([[v[i] for v in polynomials] for i in range(len(polynomials))])


def gram_series(orbit, modulus, c):
    """Return V^-1 (K entrywise-multiplied by Q) V^-* as a series."""
    n = modulus.degree()
    order = len(c)-1
    basis = binary_basis(orbit, n)
    change = columns(basis)
    assert change.det() == 1
    back = change.inv()
    identity = back * change
    matrices = [identity] + [Matrix(n, n) for _ in range(order)]
    for k in range(1, order+1):
        action = back * columns([(v*c[k]) % modulus for v in basis])
        previous = matrices[:]
        power = identity
        for r in range(1, order+1):
            power = power * action
            if r < k:
                continue
            weight = Q(k**r, factorial(r))
            for j in range(r, order+1):
                matrices[j] = (matrices[j]
                               + weight * power * previous[j-r] * power.transpose())
    matrices[0] = Matrix(n, n)
    return matrices


def convolve(left, right):
    return [sum(left[i] * right[j-i] for i in range(j+1))
            for j in range(len(left))]


def determinant(matrices, n):
    """Newton identities for det(I-t B) over the truncated series ring."""
    order = len(matrices)-1
    power = matrices
    traces = []
    coeffs = [[Q(1)] + [Q(0)]*order]
    for ell in range(1, n+1):
        traces.append([sum(a[i, i] for i in range(n)) for a in power])
        terms = [convolve(traces[i], coeffs[ell-i-1]) for i in range(ell)]
        coeffs.append([-sum(row)/ell for row in zip(*terms)])
        if ell < n:
            power = [sum((power[i] * matrices[j-i] for i in range(ell, j)),
                         Matrix(n, n)) for j in range(order+1)]
    return [(-1)**n * value for value in coeffs[n]]


def coefficients(order):
    """Return m! [z^m]G for 0 <= m <= order."""
    if order < 1:
        raise ValueError("The order must be a positive integer.")
    series = [Q(1)] + [Q(0)]*order
    orbit = []
    centers = [ONE]
    period = 1
    while period == 1 or 2**(period-2) <= order:
        orbit.append(orbit[-1]**2 + X if orbit else X)
        proper = prod((centers[i] for i in range(1, period) if period % i == 0),
                      start=ONE)
        modulus, rest = divmod(orbit[-1], proper)
        assert rest == 0
        centers.append(modulus)
        n = modulus.degree()
        if n <= order:
            c = jets(period, orbit, modulus, order-n+1)
            matrices = gram_series(orbit, modulus, c)
            matrices.extend(Matrix(n, n) for _ in range(n-1))
            det = determinant(matrices, n)
            assert all(value >= 0 for value in det)
            assert not any(det[:n]) and det[n] == matrices[1].det() > 0
            scale = factorial(n) * 5**(n*(n-1).bit_length())
            factor = [Q(1)] + [value/scale for value in det[1:]]
            if period == 1:
                for j in range(1, order+1):
                    assert factorial(j)*factor[j] == Q(3, 8)**j - j*Q(1, 8)*Q(1, 4)**(j-1)
            if period == 2:
                for j in range(1, order+1):
                    assert factorial(j)*factor[j] == Q(1, 16)**j
            series = convolve(series, factor)
        period += 1
    return [factorial(j)*value for j, value in enumerate(series)]


if __name__ == "__main__":
    result = coefficients(8)
    assert result[:6] == coefficients(5)
    assert result[:3] == [1, Q(5, 16), Q(29, 256)]
    # Disc(c^3+2c^2+c+1)=-23 and the product of the three (c_i+2) is 1.
    first_norm = Q(1, 8**3 * 23)
    assert result[3] == (Q(7, 16)**3 - Q(3, 8)*Q(5, 16)**2
                         + first_norm**2/5**6)
    assert all(value > 0 for value in result)
    print("Exact determinant checks passed.")
