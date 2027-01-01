"""Exact checks for RieszOrbit, RieszStep and MomentLift, using rational arithmetic.

Run from the research repository with python3 -B check_riesz_orbit.py.
No approximation of the area or evaluation of an oscillatory integral is used.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial

from check_laplace_step import inverse, mul, successor


def nonzero(terms):
    return {k: v for k, v in terms.items() if v}


def reflect(p):
    # Descending list, substitution c -> -1-c.
    return [sum(a * comb(k, j) * (-1) ** k
                for k, a in enumerate(p[::-1]) if k >= j)
            for j in range(len(p))][::-1]


def v2(x):
    if not x:
        raise ValueError("zero has no finite valuation")
    n, d = abs(x.numerator), x.denominator
    return (n & -n).bit_length() - (d & -d).bit_length()


def reflection_check(p):
    r = reflect(p)
    d = len(p) - 1
    m = 2 * d - 2
    q, s = successor(p), successor(r)
    assert reflect(r) == p
    assert inverse(p, 2) == -F(1, 4) == -inverse(r, 2)
    for j in range(1, m):
        assert inverse(q, j) == inverse(p, j) == (-1) ** (j + 1) * inverse(s, j)
    a, b, old = inverse(q, m), inverse(s, m), inverse(p, m)
    assert (a, b) == (old - F(1, 2*d), -old - F(1, 2*d))
    k = (2*d - 1) // 3
    assert v2(a) == -1 - k - v2(factorial(k))
    assert a*a != b*b
    if d == 4:
        assert (a, b) == (-F(1, 16), -F(3, 16))


def relations(q):
    """Ascending list q is for the unshifted square.

    Monomials have the form (input degree, time degree).
    Top terms have been divided out so the outputs are the replacements.
    """
    d = len(q) - 1
    assert q[-1] == 1
    qp, h = defaultdict(F), defaultdict(F)
    for k, a in enumerate(q):
        h[k, 0] += (k - d) * a
        if k:
            qp[k-1, 0] += k * a
            h[k-1, 0] += F(k, 2) * a
    qp[0, 1] += 1
    h[1, 1] += 1 - d
    h[0, 1] += F(1, 2)
    assert qp.pop((d-1, 0)) == d
    assert h.pop((d-2, 0)) == F(d, 4)
    assert all(i < d-2 for i, _ in nonzero(h))
    return ({k: -a/d for k, a in nonzero(qp).items()},
            {k: -4*a/d for k, a in nonzero(h).items()})


def transport(test, d, reduction, small):
    """An entry (i,b,p,k) means c^i times time^b times S(w^p g^(k)).
    Use the holomorphic derivative with the other column held fixed.
    """
    nxt = defaultdict(F)
    for (i, b, p, k), a in test.items():
        if b:
            nxt[i, b-1, p, k] += b*a
        derivs = [(p, k+1, 1)]
        if p:
            derivs.append((p-1, k, p))
        for r, j, x in derivs:
            if i+1 < d - 1 - int(small):
                nxt[i+1, b, r, j] += a*x
            else:
                for (idx, time), h in reduction.items():
                    nxt[idx, b+time, r, j] += a*x*h
        if small and i+1 == d-2:
            # (11) acting on w^p g^(k), with multiplier -4.
            nxt[0, b, p, k] -= 4*a*(p + F(1, d))
            nxt[0, b, p+1, k+1] -= 4*a
    return nonzero(nxt)


def normal_form(test, q, time):
    """Pull back by Q and use only integral of d/dc [c^j g^(k)(Q)] = 0.

    Coefficients can also carry a common antiholomorphic test factor.
    """
    d = len(q) - 1
    q = list(q)
    q[1] += time
    powers = [[F(1)]]
    terms = defaultdict(F)
    for (i, b, p, k), a in test.items():
        while len(powers) <= p:
            powers.append(mul(powers[-1], q))
        for j, h in enumerate(powers[p]):
            if h:
                terms[i+j, k] += a * time**b * h
    for i in range(max(j for j, k in terms), d-2, -1):
        for k in range(1, 1+max(z[3] for z in test)):
            a = terms.pop((i, k), 0)
            if not a:
                continue
            r = i-d+1
            if r:
                terms[r-1, k-1] -= a * F(r, d)
            for j in range(1, d):
                if q[j]:
                    terms[r+j-1, k] -= a * F(j, d)*q[j]
    return nonzero(terms)


def compare(p, order):
    q = mul(p, p)[::-1]
    d = len(q)-1
    qp, h = relations(q)
    for i in {0, 1, (d-3)//2, d-3}:
        left = right = {(i, 0, 0, 0): F(1)}
        for k in range(1, order+1):
            left = transport(left, d, h, True)
            right = transport(right, d, qp, False)
            direct = {(i+k, 0, 0, k): F(1)}
            for t in (F(0), F(1), F(-2, 3)):
                wanted = normal_form(direct, q, t)
                assert normal_form(left, q, t) == wanted
                assert normal_form(right, q, t) == wanted
    print("degree", d, "both transports and direct shift agree through order", order)


def scalar_checks(d):
    # The surviving powers of the model square have odd k.
    # Normalize the Gamma factor to its first value.
    beta = F(1, d)
    b = beta / 2
    coeff, beta_ratio, rhs = F(1), F(1), F(1)
    for k in range(1, 42):
        coeff *= (k-1-beta) / k
        if k % 2 == 0:
            continue
        m, j = d*k-1, (k-1)//2
        if j:
            beta_ratio *= F(2*j-1, 2) / (F(2*j+1, 2) - b)
            rhs *= (j-b)/j
        assert m * coeff * k * beta_ratio == -(1-beta) * rhs

    # RieszOrbit (13). Step within a residue class and compare (11)
    # after radial integration with the Gamma recurrence.
    for r in range(1, d-1):
        ratio, predicted = F(1), F(1)
        for j in range(8):
            x = j + r*beta
            ratio *= (x+1)/x * (x+1+beta)/(x+beta) * ((x+beta)/(1+x))**2
            predicted *= (x+beta)*(x+1+beta)/(x*(1+x))
            assert ratio == predicted


def main():
    p = [1, 0]
    for n in range(1, 6):
        p = successor(p)
        if n >= 2:
            reflection_check(p)
        if n <= 4:
            compare(p, 10 if n <= 2 else 6)
    for d in range(2, 35):
        scalar_checks(d)
    print("All rational checks passed.")


if __name__ == "__main__":
    main()
