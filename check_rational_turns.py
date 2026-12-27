"""Finite checks for RationalTurns.md. Python standard library, exact arithmetic."""
from fractions import Fraction as Q
from math import gcd, lcm


def odd_part(m):
    while m % 2 == 0:
        m //= 2
    return m


def euler_phi(m):
    return sum(gcd(k, m) == 1 for k in range(1, m+1))


def portrait_test(alpha):
    q = odd_part(alpha.denominator)
    assert q > 1
    t = (alpha.denominator // q).bit_length()-1
    v = euler_phi(q)
    step = lcm(q, v)
    h = 1
    while h < t or 2**h < 128*q*q:
        h += step
    d = 2**h
    u = int(-q*d*alpha) % q
    if u % 2 == 0:
        u += q
    theta = Q(u, q*(d-1))
    assert 0 < theta < Q(1, 8*q) and gcd(u, q) == 1
    assert (d*(theta+alpha)-theta).denominator == 1
    assert (d-1)*theta % 1 != 0
    bound = h*v
    # Compute the order of theta algebraically first.
    period = h
    while (pow(2, period, q)-1) % q:
        period += h
    assert bound % period == 0 and (2*period) % q
    assert pow(2, period, theta.denominator) == 1
    assert theta > Q(1, 2**(2*h)-1)
    if period <= 2500:
        x = theta
        for k in range(1, period):
            x = 2*x % 1
            assert x == 2*theta if k == 1 else x > 2*theta
        assert (2*x) % 1 == theta
    return h,period


def quarter():
    a = [Q(1), -Q(1,8), -Q(17,128)]
    assert [sum(a[j]*a[i-j] for j in range(i+1)) for i in range(3)] == [
        1, -Q(1,4), -Q(1,4)]
    s = sum((2*j+1)*x*x for j,x in enumerate(a))/2
    r = Q(7,4)
    assert r*(r-1)**2 < 1
    assert 2+r**-2 < Q(11,7)**2
    k = 2*r**3*(3*r*r-4*r+1)/(64*23*Q(11,7))
    assert s+k > Q(291,500) > Q(239397,2**17)/Q(314,100)
    # Discriminant of z^3+B z^2+C z+E.
    B,C,E = 2,1,1
    assert B*B*C*C -4*C**3-4*B**3*E-27*E*E+18*B*C*E == -23


if __name__ == "__main__":
    quarter()
    inputs = [Q(a,b) for b in range(3,42) for a in range(1,b)
              if gcd(a,b) == 1 and odd_part(b) > 1]
    for x in inputs:
        portrait_test(x)
    print("Exact angle checks for", len(inputs), "reduced rational turns.")
    print("Quarter-turn comparison verified.")
