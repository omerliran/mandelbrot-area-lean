# How many Laplace coefficients distinguish the signs?

31 December 2026. Informal supplement to [LaplaceStep](LaplaceStep.md). Write $P_0=c$, $P_{n+1}=P_n^2+c$, $d=2^n$. For any real monic $P$ of degree $d$, put
$$
    P(X(w))=w^d,\qquad X(w)=w+b_0+\sum_{m\ge1} b_m(P)w^{-m}.
$$
At degree $32$ the normalized polynomials $P_5$ and
$$
                  Q=P_5-P_2'/16
$$
have simple critical points and distinct nonzero critical values with no ratio a root of unity. They agree in $b_0,b_1,b_2$ and in **all** squared coefficients $b_m^2$ through $m=34$. They disagree at $m=35$. Thus the same short prefix of the scalar Laplace transform can lead to different next transforms even at an actual critical-orbit input. The coefficient at index $35$ of the next level preserves the discrepancy by stabilization under $P\mapsto P^2+c$.

## 1. A family surviving a growing number of extra tests

Let $t=2^\ell\ge4$, $n=2\ell+1$, $d=2t^2$ and define
$$
   p_s=4^{-s}\binom{2s}s,\qquad B=-\frac{p_t}{2(2t-1)(2t-3)},\qquad
   A=\frac{2dB}t,\qquad Q=P_n+A P_\ell'.
$$
We show that $b_{d-t}(P_n)=B$, $b_{d-t}(Q)=-B$, all other coefficients through $d+t-2$ agree, and the **first** discrepancy of squares is at $d+t-1$. The general statement tests only the signs. We impose critical separation on the competitor in the degree $32$ example below.

First use $-m b_m(P)=[c^{-1}]P^{m/d}$ for $m=d-t$. Expand $P_n^{m/d}$ down to powers of $P_\ell$ by selecting $c$ a total of $a_i$ times at step $\ell+i$ in the descending binomial expansions. A term is a constant times $c^L P_\ell^v$, with
$$
      L=\sum_i a_i,\qquad v=2t-1-\sum_i 2^i a_i .
$$
A residue needs $v=-r$ negative odd, and $rt-1\le L\le t+(r-1)/2$. Hence $r=1$. For $L=t$, all selections are at $i=1$ and the contribution is $-t p_t/2$ by $[c^{t-1}]P_\ell=t/2$. For $L=t-1$ the only possibility is $a_2=1,a_1=t-2$ with contribution $(2t-1)p_{t-2}/4$. The sum is $t p_t/(2(2t-3))$, proving the value of $B$.

At positive index $m$ the linear correction in $A$ to $b_m$ is
$$
 -\frac A d[c^{-1}]P_n^{(m-d)/d}P_\ell'
   =-\frac A d(d-m)[w^{d-m}]P_\ell(X_n(w)).
$$
Here $P_n(X_n(w))=w^d$. The substitution in a residue brings in $X_n'$. By taking the successive square roots downward,
$$
           P_\ell(X_n(w))=w^t-\tfrac12 w^{1-t}+O(w^{-t}).
$$
Indeed the step from $\ell+1$ to $\ell$ subtracts $X_n(w)=w+O(1)$ before taking the square root and all earlier corrections from higher levels are smaller. A term of order $j\ge2$ starts no earlier than $m=j(d-t+1)-1>d+t-1$ by degree. This gives precisely the claimed sign change, with all three initial normalizations preserved.

At $m=d+t-1$ the change is $-(t-1)B/t$. Its valuation is $-2t-\ell$ since $v_2(p_t)=1-2t$. For any odd $m$, expand $P_n^{m/d}$ down to $P_0$. With $k_j$ the number of selections at step $j$, each binomial has upper argument an odd integer divided by $2^j$, so the residue contributions have
$$
     \sum_{j=1}^n (2^j-1)k_j=m+1,\qquad
     v_2=-\sum_{j=1}^n\left(j k_j+v_2(k_j!)\right).
$$
The unique minimum is the term $k_1=m+1$, since $2^j-1>j$ for $j\ge2$ and the product of the factorials divides $(m+1)!$. At this $m$, $d+t$ has two binary ones and $v_2(b_m)=2-2(d+t)$. The change is neither zero nor $-2 b_m$, proving disagreement.

A related consequence holds along **all** sufficiently large $n$. For any fixed $L\ge0$, the number of different normalized sign choices surviving the square tests through $d+L$ tends to infinity. Take any finite set of powers $t=2^\ell\ge\max(4,L+2)$, now fixed independently of $d$. By [Valuations](Valuations.md), $b_{d-t}(P_n)$ is nonzero eventually for each of them, since $v_2(d-t)=\ell$ is fixed and the coefficients are stabilized. Simultaneously add
$$
      \sum_{t\in E}\frac{2d b_{d-t}(P_n)}{t}P_{\log_2 t}'
$$
for any subset $E$. The same degree test with the largest $t$ bounds all mixed terms. The linear corrections change exactly the selected signs on the prefix and give a different polynomial for every subset.

## 2. Critical separation for both inputs at degree 32

Here $t=4$, $B=-1/256$, $A=-1/16$. The first polynomial has the separation by [Distinct](Distinct.md). For the competitor, scale to $16Q$. Modulo $157$ the monic version $g$ of its derivative has degree $31$, no linear factor, and divides $x^{157^{31}}-x$. Hence it is irreducible, as is the rational derivative. The remainder of $16Q$ modulo $g$ has degree $30$. These are [finite polynomial checks](check_laplace_jumps.py).

At any critical point the critical value therefore belongs to a field of prime degree $31$ and is not rational. All critical values are distinct and nonzero, forming one orbit. The equivalence classes for ratios that are roots of unity have equal size by transitivity. One class of size $31$ is impossible. The signs of $Q'$ at $-2,-3/2,-1,0$ are respectively $-,+,-,+$ by direct substitution. Thus at least three distinct real values occur, whereas at most two could be in the same class.

This lower bound on the tested prefix concerns recovery within a normalized polynomial class. Knowing the entire quadratic recurrence and its seed already specifies the input. The example does not constrain rules which make essential use of those data.
