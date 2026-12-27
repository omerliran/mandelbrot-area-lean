# A test for the root sum with both lists squarefree

Informal argument for review, 27 December 2026. In the [unit resultant comparison](UnitPair.md) the extra factors in §4 introduced repeated centers. Here is a way to remove **all** centers on the numerator side, keeping both lists simple. It leads to an alternative involving the ordinary multiplier charts.

Put $a=|M|/\pi$, $f_c(z)=z^2+c$, $P_j=f_c^j(c)$, $J(Q)=\sum_{Q(z)=0}|z|^2$ counting multiplicities. Write $g_H$ for the inverse multiplier on a component $H$ of period $p_H$, and put
$$
  T_n=\sum_{p_H\mid n}\int_0^1|g_H(\exp(2\pi i x))|^2\,dx ,
  \qquad V_n=2T_n-T_{n+1}.
$$
A PCF parameter is one at which the critical orbit is finite. Consider sequences of pairs $A,B$ satisfying the following tests.

1. They are squarefree monic integer polynomials of equal degree, with all the roots of $A$ strictly preperiodic parameters and all the roots of $B$ centers.
2. $|\operatorname{Res}(A,B)|=1$, $A(0)=2$, $B(0)=1$.
3. $A/B$ is eventually equal to $2$ at **every** fixed PCF parameter, and $A/B=1+O(c^{-b})$ at infinity with $b\to\infty$.

Here are the conclusions.

* The Cesàro mean of $V_n$ is $-2a\log2$.
* If $V_n$ is not eventually periodic, the tests permit $|J(A)-J(B)|\to\infty$, in contrast with the [actual limit](UnitPair.md) $2a\log2$.
* Thus if the tests even imply boundedness for each such sequence, for an integer $L\ge1$ and **all sufficiently large** $n$ there is the finite formula
$$
 \boxed{\displaystyle
        2L a\log 2=T_{n+L}-T_n-\sum_{j=n}^{n+L-1}T_j .}               \tag{1}
$$
This last conclusion is conditional. We do not establish an eventual period or give values of $n,L$ for (1). Each $T_j$ is a finite sum of algebraic curve integrals, which would still require evaluation in the permitted functions. There is no claim of a converse from eventual periodicity to boundedness for arbitrary pairs.

## 1. Why use the boundary second moments?

Use normalized area $dm=dA/\pi$, $W$ the second absolute moment of harmonic probability from infinity for $M$, and
$$
 E(Q)=J(Q)-(\deg Q)W,\quad
 I_p=\frac1p\sum_{p_H=p}\int_H\log|\lambda|\,dm,\quad I=\sum_{p\ge1} I_p .
$$
Here $\lambda$ is the attracting multiplier. If $g_H=\sum_{j\ge0}b_j z^j$, the contribution to $p I_p$ is $-\tfrac12\sum_{j\ge1}|b_j|^2$, by the multiplier change of variables. Adding the constant term gives
$$
 R_n:=\tfrac12(T_n-2^{n-1} W)
   =\tfrac12 E(P_{n-1})-\sum_{p\mid n}p I_p .                        \tag{2}
$$
The roots of $P_{n-1}$ are precisely the centers of periods dividing $n$, all simple. Also $\sum p|I_p|\le a/2$ by the area calculation in the multiplier disks. See [the fixed product calculation, §6](CycleTest.md#6-the-exact-terms-in-the-root-sum).

By [the collision formula and its fixed-gap version](CollisionRoots.md#7-the-root-statistic-and-a-local-version), as used in [CycleTest (8)](CycleTest.md#6-the-exact-terms-in-the-root-sum),
$$
 \frac1{2N}\sum_{n=1}^N E(P_{n-1})\longrightarrow I-a\log 2,\qquad
 \frac1N\sum_{n=1}^N\sum_{p\mid n}p I_p\longrightarrow I .
$$
Also $E(P_{n-1})/n\to0$. For example subtract the consecutive product partial sums and use the first limit. Thus $R_n=o(n)$ and its mean is $-a\log2$. The assertion for $V_n=4R_n-2R_{n+1}$ follows. In particular if $R_n$ is eventually periodic, averaging $V_n$ proves (1). In fact eventual periodicity of $V_n$ is equivalent to that of $R_n$, since the recurrence for the difference of $R$ at two indices a period apart would double that difference at every step.

## 2. A block with a prescribed discrepancy

Fix an integer $b\ge2$. We will build an extra pair $X,Y$ with value $1$ on PCF orbits of preperiod and period at most $b$, and no effect on the first $b$ Laurent terms. In choosing the block let $s,t$ be integers with
$$
 s\mid t,\quad b<s<t,\qquad t\equiv s\bmod L_b,\qquad
                      L_b=\operatorname{lcm}(1,\ldots,b).
$$
For the block we obtain, with an unbounded integer parameter $l$,
$$
                \lim \frac{J(X)-J(Y)}{2l}=R_s-R_t .                 \tag{3}
$$
It has all the factor and resultant properties of tests 1 and 2, except that both constant terms are one. Its numerator roots have preperiod greater than $b$ and its denominator roots have period greater than $b$.

Let $C_p$ be the monic polynomial of exact period-$p$ centers, $w_p=\deg C_p$, and write
$$
  \mathcal P=\{p:p\mid t,\ p\nmid s\},\qquad
  Q=P_{t-1}/P_{s-1}=\prod_{p\in\mathcal P} C_p,\qquad
  G=\deg Q .
$$
All $p\in\mathcal P$ exceed $b$. On the specified PCF parameters $Q=1$. At centers giving $0/0$, this is the identity $P_{t-1}\equiv P_{s-1}\bmod P_{s-1}^2$ from [strong divisibility](UnitPair.md#1-arithmetic-in-any-characteristic). For a strictly preperiodic orbit it is ordinary equality of the two positive-time marks.

For $p>1$ put
$$
  D_{k,p}=\prod_{d\mid p}(P_{k+d}+P_k)^{\mu(p/d)}
    =\frac{\Phi_p(c,P_{k+1})}{\Phi_p(c,P_k)},\qquad
  \Phi_p(c,z)=\prod_{d\mid p}(f_c^d(z)-z)^{\mu(p/d)}
$$
with the arithmetic Möbius function $\mu$. These are the [exact portrait polynomials](CycleTest.md#1-a-rational-classification) specialized at the critical marks. Here $D_{k,p}$ is monic integral of degree $2^k d_p$, $d_p=2w_p$. Its strictly preperiodic roots have exact preperiod $k+2$ from zero and exact eventual period $p$. They are simple by [collision transversality](CollisionRoots.md#4-transversality-from-a-polynomial-on-an-outer-circle). Indeed a noncentral zero of $P_{k+d}+P_k$ enters its cycle at the next mark and occurs for exactly the multiples of its eventual period. At a center the same sum vanishes precisely when the period divides $k+1$ and $d$, with order one by strong divisibility. Thus the entire central factor of $D_{k,p}$ is $C_p$ if $p\mid k+1$, and one otherwise. This also proves integrality by monic division.

Choose $i>t^2+b$ fixed. Take
$$
       X_0=\prod_{p\in\mathcal P}\prod_{k=i}^{i+lp-1}D_{k,p},
                    \qquad X_1=X_0/Q^l.                            \tag{4}
$$
**The length is proportional to $p$.** Each $C_p$ therefore occurs exactly $l$ times in $X_0$. After division the numerator is strictly preperiodic and squarefree. The telescoping quotients show $X_0=1$ at the required PCF parameters whenever $l$ is a multiple of $L_b$. Indeed $\Phi_p$ is nonzero there at the periodic mark $P_i$. For a period-$v$ point with $v<p$ this follows by direct cancellation if $v\nmid p$. If $v\mid p$, take the ratio of the simple linear terms for the multiples of $v$ in the product. The multiplier is zero or repelling, so none of these linear terms vanish and the orders sum to zero. In arbitrary characteristic the same argument works at a center of period $v<p$ since the multiplier is zero.

## 3. Matching the degrees with simple roots

For a positive integer $u$ write $B(u)=\{j:\text{bit }j\text{ of }u\text{ is one}\}$, starting at zero. Define
$$
  Y=\prod_{p\in\mathcal P}\prod_{j\in B(d_p)}
                  \frac{P_{i+j+lp}}{P_{i+j}} .                        \tag{5}
$$
Here $j\le p\le t$ and $\deg Y=\deg X_0$ by binary expansion. Let $F=2t(i+t+1)$ and require $F!\mid l$. Each ratio is polynomial and has value one at the specified PCF parameters, including the removable cases by strong divisibility. In any characteristic every root of $Y$ has period greater than $F$, since an order of vanishing at any shorter period agrees above and below the fraction bar.

To check squarefreeness, put $m=i+j+1$ in one factor and $m'=i+j'+1$ in another indexed by $p',j'$. The common period of any shared center must divide
$$
      p'(m+lp)-p(m'+lp')=p'm-pm'.
$$
The right side has absolute value at most $F$ and is nonzero. For different $p,p'$ the term $(p'-p)(i+1)$ dominates $p'j-pj'$ by choice of $i$. This proves the claim using simplicity of the $P_k$ in characteristic zero. Using the bits avoids imposing a repeated center even when $d_p$ is not a power of two.

There remains the gap $lG$ in numerator degree. Choose a fixed prime $r>F$, $r\equiv1\bmod L_b$, as large as necessary below. Such primes exist even by the elementary cyclotomic argument. At a large multiple of $L_b$ and all primes to be avoided, the $L_b$-th cyclotomic polynomial has absolute value greater than one and is coprime to that multiple. Each prime dividing the value gives multiplicative order $L_b$ by separability. Put
$$
 M_0=F!\,r^2,\quad W_0=2^{r^2}-2^r,\quad
 l=M_0 W_0\,2^T,\qquad
 X=X_1\prod_{j\in B(M_0 G)}D_{T+j,r^2}.                              \tag{6}
$$
Take $T\to\infty$ through multiples of $r^2$. We require $\max B(M_0G)+1<r^2$, possible since $F,G$ were fixed first. The new factors have no central zeros and have a different eventual period from every old numerator root. Their total degree is $lG$, as $d_{r^2}=W_0$. At each specified PCF parameter they take value one by
$$
             D_{k,r^2}=\frac{P_{k+r^2}+P_k}{P_{k+r}+P_k}.
$$
For the periodic mark $P_k$ the two sums agree. If the denominator vanished, the period would divide $r$, hence would be one and the fixed point would be zero. At zero the two sums have the same linear term. This also gives value one at any center of period at most $b$ in any characteristic. Indeed the period would still divide $r$ and a center of period one is zero, where the integral polynomial has constant term one.

The resultant has absolute value one. In any characteristic a root of $Y$ cannot be a root of $X_0$, since a collision in one of the defining sums would force its center period to divide an integer at most $t$. It cannot be a root of a new factor either, since its period divides some $i+j+1+lp$, coprime to $r$ by (6). Reduction of the exact polynomial divisions is legitimate because the polynomials are monic.

For the assertion at infinity use the formal expansion of the parameter map $\Phi$,
$$
          P_j=\Phi^{2^j}\big(1+O(c^{-2^j})\big)
$$
from [the orbit comparison](OrbitSamples.md). Each $D_{k,p}$ has leading power $\Phi^{2^k d_p}$ with relative error $O(c^{-2^k})$, by its product formula. The relative error for $Q$ is $O(c^{-2^{s-1}})$. Thus $X/Y=1+O(c^{-b})$ by degree equality. This is a statement about the order at infinity for each polynomial pair, with no uniform bound on the implied constant required.

## 4. The unscaled effect and a finite alternative

At fixed $p>1$ the [fixed-gap identity](CycleTest.md#6-the-exact-terms-in-the-root-sum) gives
$$
          \frac{1}{2h}\sum_{k=i}^{i+h-1}E(D_{k,p})
                         \longrightarrow I_p .
$$
The fixed starting shift is immaterial by telescoping with $\Phi_p$. Thus $E(X_0)/(2l)\to\sum_{p\in\mathcal P}pI_p$. In (5), $E(Y)/l\to0$ by $E(P_j)=o(j)$ and the finite list of bits. In (6) the extra numerator factors together give $O_{r,i,s,t}(T+1)$ in $E$ by the [centered logarithm bounds](CollisionRoots.md#6-uniform-integrability) for the differences of iterates and the factorization of the sums by those differences. Therefore
$$
     \frac{J(X)-J(Y)}{2l}\longrightarrow
     \sum_{p\in\mathcal P}pI_p-\frac{E(Q)}2=R_s-R_t ,
$$
proving (3).

Suppose $R_n$ is not eventually periodic. For every fixed $b$ there are $s,t$ as in §2 with $R_s\ne R_t$. Otherwise any two integers $s,s'>b$ congruent modulo $L_b$ would have equal values, by comparison with an arbitrarily large common multiple $t$ in the same residue class. The congruences are compatible since $\gcd(\operatorname{lcm}(s,s'),L_b)=\gcd(s,L_b)$.

Start with any individual pair $A_*,B_*$ from [UnitPair (1)](UnitPair.md) and choose $b$ larger than both orbit indices there plus two. Multiply the pair by $X,Y$ respectively. There are no repeated roots by the period and preperiod bounds. At every center root of $B_*$ in every characteristic, $X_0$ and the extra factors in (6) take value one, so $X$ is nonzero. No root of $Y$ can be a root of $A_*$ even in positive characteristic by the gap bound on a center collision. Thus the combined resultant is also a unit. The values at zero persist. Take $T$ sufficiently large to make the absolute root difference of the combined pair greater than $b$. Starting from successive actual pairs with indices tending to infinity and gaps eventually divisible by every fixed integer proves all assertions about the counterexamples. Eventual evaluation on PCF parameters allows the stage after which each one has the prescribed value to depend on that parameter.

This proves the stated alternative. In particular the use of sufficiently many PCF values and the unit resultant as a shortcut would have a testable consequence for the sequence $T_n$. No claim is made that the two cases exhaust the ways of computing the **original** root difference.

[Exact checks](check_squarefree_pairs.py) include a small example with the agreement at zero, the portrait factors and two checks of the degree and divisibility schedule without expanding the polynomials of high degree. They do not check the limiting analytic arguments.
