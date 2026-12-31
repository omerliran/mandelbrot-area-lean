"""Exact identities for RootLoop, OneSpeed and OrbitDistance. Python 3, python-flint."""

from fractions import Fraction
from math import prod

from flint import fmpz_mpoly_ctx


ring = fmpz_mpoly_ctx.get(("c", "z", "v", "w"))
c, z, v, w = ring.gens()


def primitive(poly):
    assert not poly.is_zero()
    divisor = poly.content()
    if poly.leading_coefficient() < 0:
        divisor = -divisor
    return poly // divisor


def check_polynomials(max_n):
    charts = {}
    orbit = z
    for n in range(1, max_n + 1):
        orbit = orbit**2 + c
        Q = (orbit - z).resultant(orbit.derivative("z") - v, "z")
        assert Q.degrees()[0] == n * 2**(n - 1)
        assert Q.subs({"v": 0}) == 2**(n * 2**n) * orbit.subs({"z": 0})**n
        # The holomorphic Newton sums through order n-1 are target independent.
        assert (Q - Q.subs({"v": 0})).degrees()[0] <= Q.degrees()[0] - n

        factors = {int(p): primitive(factor)
                   for factor, p in Q.factor_squarefree()[1]}
        assert set(factors) == {p for p in range(1, n + 1) if n % p == 0}
        P = prod(factors.values())
        charts[n] = factors[n].compose(c, z, w, w)
        assert P.gcd(P.derivative("c")).is_constant()

        P_half = P.resultant(2*v-1, "v")
        assert P_half.degrees()[0] == P.degrees()[0]
        assert P_half.gcd(P_half.derivative("c")).is_constant()
        Pc, Pv = P.derivative("c"), P.derivative("v")
        for p, part in factors.items():
            q = n // p
            G = charts[p]
            assert primitive(G.resultant(w**q - v, "w")) == part
            # Differentiate the simple root after v = w^q.
            left = q*w**(q-1) * Pv.compose(c, z, w**q, w) * G.derivative("c")
            right = Pc.compose(c, z, w**q, w) * G.derivative("w")
            assert ((left - right) % G).is_zero()

        # At v=1 the two slopes have ratio -1/d at a d-fold satellite.
        one = {"v": 1}
        base = P.subs(one)
        collisions = primitive(base.gcd(Pc.subs(one)))
        Pcc = Pc.derivative("c").subs(one)
        Pcv = Pc.derivative("v").subs(one)
        Pvv = Pv.derivative("v").subs(one)
        assert collisions.gcd(Pcc * Pvv).is_constant()
        assert (Pv.subs(one) % collisions).is_zero()
        found = c*0 + 1
        for p, parent in factors.items():
            for h, child in factors.items():
                if h <= p:
                    continue
                joint = primitive(parent.subs(one).gcd(child.subs(one)))
                if joint.is_constant():
                    continue
                assert h % p == 0
                d = h // p
                found *= joint
                test = 4*d*Pcv**2 + (d-1)**2*Pcc*Pvv
                assert (test % joint).is_zero()
        assert found == collisions
        print("marked resultant, speeds and contacts verified for iterate", n)


def check_block(coefficients, expected):
    """Exact cyclic Fourier calculations for the first two components."""
    degree = len(coefficients) - 1
    for q in range(1, 26):
        data = [sum(coefficients[j::q]) for j in range(q)]
        slopes = [sum(i*coefficients[i] for i in range(j, degree+1, q))
                  for j in range(q)]
        first = sum(j*t*t for j, t in enumerate(data))
        contact = sum(t*t for t in slopes) / q
        chord = sum(j*Fraction(q-j, q)*t*t for j, t in enumerate(data))
        # Coefficients of the divided difference reduced modulo each qth power.
        table = {}
        for i in range(1, degree + 1):
            for j in range(i):
                key = (j % q, (i-j-1) % q)
                table[key] = table.get(key, 0) + coefficients[i]
        assert chord + contact == sum(t*t for t in table.values())
        if q > degree:
            assert first == expected == chord + contact
        if q > 2 * degree:
            for sign in [-1, 1]:
                projected = sum(j*(data[j]+sign*data[q-j])**2
                                for j in range(1, (q+1)//2))
                assert projected == expected


def check_reciprocal():
    # The reciprocal-coordinate derivative changes only at quadratic order.
    A = z
    derivative_numerator = 2*w*(w+A) - w**2
    assert derivative_numerator == (w+A)**2 - A**2
    # Parameter -2 has fixed points 2 and -1, both real. For a nonconstant
    # cycle work in the cubic field containing 2 cos(2 pi/7), without floats.
    G = z**3 + z**2 - 2*z - 1
    orbit = [z]
    for _ in range(3):
        orbit.append((orbit[-1]**2 - 2) % G)
    assert orbit[-1] == z
    W = []
    for i in range(3):
        total = c*0
        D = c*0 + 1
        for j in range(3):
            x = orbit[(i+j) % 3]
            reciprocal = (x*x+x-2) % G
            assert (x*reciprocal) % G == 1
            total = (total + (D*reciprocal)**2) % G
            D = (D*2*x) % G
        assert D == 8
        W.append(total)
    for i, x in enumerate(orbit[:3]):
        assert (x*x*((2*x)**2 * W[(i+1) % 3]-W[i])) % G == 8**2 - 1
    assert prod(orbit[i] + orbit[i+1] for i in range(3)) % G == 1


if __name__ == "__main__":
    check_polynomials(5)
    check_block([Fraction(0), Fraction(1, 2), Fraction(-1, 4)], Fraction(3, 8))
    check_block([Fraction(-1), Fraction(1, 4)], Fraction(1, 16))
    check_reciprocal()
    print("grid projections, divided differences and orbit telescoping verified")
