from fractions import Fraction as Q
from math import comb

# Coefficients of the polynomial y^4 f(y), with f switching from 0 at
# a to 1 at b by a quintic smoothstep. Endpoints may be reversed.
def step(a, b):
    return [sum(Q(c) * comb(k,i) * (-a)**(k-i) / (b-a)**k
                for k,c in [(3,10),(4,-15),(5,6)] if i<=k)
            for i in range(6)]

# S_k(t) = sum_{i=0}^{t-1} (2i+1)^k via the difference equation
# S_k(t+1)-S_k(t)=(2t+1)^k and S_k(0)=0.
def odd_power(k):
    s=[Q(0)]*(k+2)
    for i in range(k,-1,-1):
        s[i+1]=(Q(comb(k,i)*2**i)-sum(comb(j,i)*s[j] for j in range(i+2,k+2)))/(i+1)
    return s

a,b,c,d=Q(7,8),Q(1),Q(19,16),Q(5,4)
pieces=[(a,b,step(a,b)),(b,c,[Q(1)]),(c,d,step(d,c))]
def below(y):
    return next((sum(v*y**(4+i) for i,v in enumerate(P)) for l,r,P in pieces if l<=y<r),Q(0))

answer=sum(Q(1,16**j)*below(Q(q,2**j)) for j in range(5) for q in range(1,2**(j+1),2))
assert answer == Q(8593772133,8589934592)
for l,r,P in pieces:
    for i,v in enumerate(P):
        k=i+4
        for h,w in enumerate(odd_power(k)):
            rate=Q(1,2**(4+k-h))
            answer+=v*w*((r/2)**h-(l/2)**h)*rate**5/(1-rate)
assert answer == Q(251700218540629095,251586093139361792)
print("Rational multiplier of C^2:", answer)
print("Rational multiplier of pi^4:", answer*Q(9,64))
