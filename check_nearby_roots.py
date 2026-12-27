"""Exact checks of the symmetric extrapolation weights in NearbyRoots.md."""
from fractions import Fraction as Q
from math import factorial
from itertools import chain

def basis(nodes):
    for x in nodes:
        coef=Q(1)
        for y in nodes:
            if y != x: coef *= Q(y*y,y*y-x*x)
        yield coef

def test(nodes,w):
    assert sum(w)==1
    for k in range(1,len(nodes)):
        assert sum(b*x**(2*k) for x,b in zip(nodes,w))==0

def verify(h):
    nodes=list(range(1,h+1))
    w=list(basis(nodes))
    test(nodes,w)
    for j,b in zip(nodes,w):
        assert b==Q((-1)**(j+1)*2*factorial(h)**2,
                    factorial(h+j)*factorial(h-j))
    if h==4: assert w==[Q(n,35) for n in (56,-28,8,-1)]
    nodes=[1]+[2*x for x in nodes]
    v=list(basis(nodes))
    test(nodes,v)
    for j,b in enumerate(w,1):
        assert v[j]==-b/(4*j*j-1)
    assert sum(map(abs,v))<3

for h in chain(range(1,20),(32,50,64,100)): verify(h)
print("Exact weights, even moments and total variation checked.")
