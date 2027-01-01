"""Exact finite checks for OrbitSeam, SeamArea and SeamLimit.

Check formal inverse coefficients, the center derivative and the two lattices.
All tests use rational arithmetic or polynomial identities. No area estimates.
"""
from fractions import Fraction as Q
from math import comb


def choose(a, k):
    b = Q(1)
    for j in range(1, k + 1):
        b *= Q(a + 1 - j, j)
    return b


def square(a):
    return [sum(a[i] * a[j-i] for i in range(j+1)) for j in range(len(a))]


def equation(n, coeffs, exterior):
    """Y_n at a power series, or z^d Y_n(C(z)/z) at infinity."""
    y = coeffs[:]
    for k in range(1, n+1):
        y = square(y)
        shift = 2**k - 1 if exterior else 0
        for i in range(shift, len(y)):
            y[i] -= coeffs[i-shift]
    return y


def inverse(n, center, count, exterior):
    d = 2**n
    origin = Q(1) if exterior else Q(2)
    slope = Q(d) if exterior else Q(2*d*d + 1, 3)
    arg = [origin]
    rhs = [origin]
    for k in range(1, count+1):
        arg.append(Q(0))
        rhs.append(Q(center if k == d else 0) if exterior else Q(k == 1))
        arg[k] = (rhs[k] - equation(n, arg, exterior)[k]) / slope
    assert equation(n, arg, exterior) == rhs
    return arg


def test_outer(n):
    d = 2**n
    length = 2*d + 4
    unshifted = inverse(n, 0, length, True)
    assert unshifted[1] == Q(1, 2)
    for center in (Q(2), Q(7, 3)):
        shifted = inverse(n, center, length, True)
        # At R = 1 use the direct inverse and independently expand
        # X^0((w^d + center)^(1/d)). Both are formal germs.
        for i, target in enumerate(shifted):
            exponent = 1-i
            terms = [unshifted[i-d*p] * choose(Q(exponent, d)+p, p)
                     * center**p for p in range(i//d+1)]
            assert target == sum(terms)
            if i < d:
                assert target == unshifted[i]
            if exponent < 0 and exponent % d == 0:
                assert not target
            # d times the simultaneous log-radius derivative, dB/d(log R)=R.
            deriv = exponent*target + d*sum(p*v/center for p, v in enumerate(terms))
            upper = shifted[i-d] if i >= d else Q(0)
            assert deriv == exponent*target + (exponent+d)*upper


def test_inner(n):
    # Shift the real inverse germ about Y_n(2) = 2. First derivative
    # in the center can also be computed by implicit differentiation.
    d = 2**n
    val = inverse(n, 2, 12, False)
    y, derivative = val[:], [Q(1)] + [Q(0)] * 12
    for _ in range(n):
        derivative = [2*sum(y[i]*derivative[j-i] for i in range(j+1))
                      for j in range(len(y))]
        derivative[0] -= 1
        y = [a-b for a, b in zip(square(y), val)]
    assert derivative[0] == Q(2*d*d + 1, 3)
    shift = [j*val[j]+(j+1)*val[j+1] for j in range(12)]
    assert [sum(derivative[i]*shift[j-i] for i in range(j+1))
            for j in range(12)] == [1, 1]+[0]*10


def test_lattices(d):
    # Verify the squared trigonometric factors in the group ring
    # Q[z]/(z^N-1). Each nonconstant component has multiplier 1.
    for N in (d-1, d+1):
        counts = [0] * N
        for k in range(1-d, d):
            counts[k % N] += d-abs(k)
        correction = (d*d-1)//N
        assert counts == [correction+1]+[correction]*(N-1)
        assert d-correction == N-d


def test_moment_identities():
    # C_k(1), C_{2k}(0), and C_{2k+1}(0)/pi via the sech recurrences.
    c, even, odd = Q(2), Q(1), Q(1, 2)
    for k in range(1, 50):
        central = comb(2*k, k)
        assert c == Q(4**k, k*central)
        assert even**2/(2*k) == c*c/(8*k)
        odd *= Q(2*k-1, 2*k)
        assert odd == Q(central, 2*4**k)
        c *= Q(2*k, 2*k+1)
        even *= Q(2*k, 2*k+1)
    i2 = [9*16*Q(1, 2), -9*16*Q(7, 8)]
    i0 = [i2[0]/8+9, i2[1]/8]
    assert [4*u-v for u, v in zip(i0, i2)] == [0, 63]


if __name__ == "__main__":
    for depth in range(1, 5):
        test_outer(depth)
        test_inner(depth)
        test_lattices(2**depth)
    test_moment_identities()
    print("Inverse coefficients, center variation, sampling lattices and moment factors passed.")
