"""Verify the exact polynomial for R(-1), including isolation and degree.

Run with Python 3 and SymPy. See NoiseContacts.md, section 3.1.
"""
import sympy as d
u, r, y = d.symbols('u r y')
C, R = 4+5*u, 1/(4*r)
S2, U2, E = 1-u*C, 1-16*(1+u)/C**2, 1/(r*C)-r*C
T = R**2+1+u

def num(x):
    return d.cancel(x).as_numer_denom()[0]

A = num(E**2-S2*U2)
B = num(E*(R+T)-S2*(r+r**2+u/C))
H = num(y-r**2*S2+2*r*E*T-U2*T**2)
P = d.cancel(d.resultant(A,B,r) / (9*(u+1)**2*(5*u-1)**2*C**4))
assert d.Poly(P,u,domain='ZZ').degree() == 16
ra, rb = [d.resultant(P,d.resultant(F,H,r),u) for F in (A,B)]
p = d.Poly(d.gcd(ra,rb),y).primitive()[1]
q = d.Poly(p.sqf_part(), y, domain='ZZ')
assert p == q**2
assert q.all_coeffs() == [
    131072000000000000000,
    -561281761280000000000,
    2549951776581222400000,
    384756416086630465536,
    719101083360975257600,
    177156562374332907520,
    138855259870434335744,
    -1911318648187495424,
    2688593226971549
]
print("Elimination and primitive polynomial verified.")
q16 = d.Poly(q.as_expr().subs(y,y**2), y)
g = q16.set_modulus(13).monic()

assert g.degree() == 16
assert g == d.Poly(y**16-y**14+6*y**12+5*y**10+3*y**8-4*y**6+5*y**4-y**2+2, y, modulus=13)


def frob(f):
    return (f**13) % g

x = d.Poly(y, y, modulus=13)
v = x
for k in range(1,17):
    v = frob(v)
    if k == 8:
        assert (v-x).gcd(g).degree() == 0
assert v == x
t = d.Poly(d.cancel((1+y)**8*q.as_expr().subs(y,y/(144*(1+y)))),y)
assert [d.sign(c) for c in t.all_coeffs()] == [-1]*7+[1]*2
print("Degree 16 by reduction mod 13. Unique root in (0,1/12).")
