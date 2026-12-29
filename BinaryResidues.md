# A binary residue cancellation at the actual parameter

Informal mathematics, December 29, 2026. Write $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $\Phi$ for the parameter exterior coordinate and $\Psi(w)=w-1/2+\sum_{n\ge1} b_n w^{-n}$ for its inverse. Let $[c^{-1}]$ mean the Laurent coefficient at infinity. For a rational function this is the sum of the finite residues.

Consider the vector $\alpha_1(w)=-\sum_{h\ge1}2^{-h}w^{2-2^h}$ from [Orders §2](Orders.md#2-a-polynomial-recurrence). With the Dirichlet inner product on negative Laurent modes, let
$$
 S_1=\langle\alpha_1,\Psi\rangle
        =-\sum_{h\ge2}(1-2^{1-h})b_{2^h-2}.
$$
The series is absolutely convergent by Cauchy–Schwarz since $\|\alpha_1\|^2=1/3$ and $\|\Psi_{\rm neg}\|^2=1-|M|/\pi$. We compute a portion of this projection exactly. In the expansion below all mixed selections without a repeated level give zero. The single-factor terms and the entire family with exactly two factors give
$$
                              \frac13+\frac1{30}=\frac{11}{30}.
$$
The remaining terms admit both signs. This is a subtotal for $S_1$, not a bound or a value for the area.

## 1. A sparse matrix

For the binary digits $n_i$ of $n\ge0$ put
$$
  B_n=\prod_{i:n_i=1}P_i,\qquad C_h=B_{2^h-1},\qquad
  \Omega_h=\lim_{l\to\infty}\frac{\prod_{h\le i<l}P_i}{P_l}.
$$
All limits in the algebra below are at infinity. We have $\Omega_h\sim c^{-2^h}$ and
$$
 H_h=P_h\Omega_h
     =\prod_{i>h}(1-c/P_i)=1-c\sum_{i>h}\Omega_i
     =1+O(c^{1-2^{h+1}}).
$$
These follow by telescoping $P_j^2=P_{j+1}-c$ and $H_j=H_{j+1}-c\Omega_{j+1}$, first with a finite terminal index.

For all $m,n\ge0$ the residue matrix is
$$
 [c^{-1}]\, B_n\frac{\Omega_0}{B_m}
    =\mathbf1_{n=m}
      -\mathbf1_{\{n=m+2^j-1,\ 2^j\mid m\text{ for some } j\ge1\}} .   \tag{1}
$$
When $n\le m$ this follows by degree. Otherwise let $r$ be the highest differing bit, so $n_r=1$ and $m_r=0$. Then
$$
 B_n\Omega_0/B_m=H_r L,\qquad
       L=\prod_{0\le i<r}P_i^{1+n_i-m_i}.
$$
Here $L$ is a monic polynomial of degree at most $2^{r+1}-2$. The only possible contribution uses the highest term of $L$ and the leading term $-c^{1-2^{r+1}}$ of $H_r-1$. This requires $n_i=1$ and $m_i=0$ throughout $0\le i<r$, which proves (1).

Write $\Lambda(G)=[c^{-1}]G\Omega_0$. In particular $\Lambda(1)=1$, $\Lambda(C_j)=-1$ for $j\ge1$ and $\Lambda(B_n)=0$ at every other index. We will also need
$$
       \Lambda(c C_s)=
       \begin{cases}
       -1&s=0,\\
        1&s=1,\\
        2&s\ge2.
       \end{cases}                                                   \tag{2}
$$
For $s\ge1$ perform the binary carry,
$$
 c C_s=P_s-c\sum_{j=1}^s\prod_{i=j}^{s-1}P_i .
$$
This is repeated use of $P_i^2=P_{i+1}-c$. The first term has zero $\Lambda$. In the sum only $j=1$ and $j=s$ survive, each contributing one with the outer minus sign. They coincide when $s=1$.

## 2. Passing to the exterior coordinate

The recurrence gives $P_h=c^{2^h}\prod_{1\le i\le h}(1-c/P_i)^{-2^{h-i}}$. Consequently
$$
 \Phi=c\prod_{i\ge1}(1-c/P_i)^{-2^{-i}},\qquad
 \Phi^n=B_n\prod_{i\ge1}(1-c/P_i)^{-\{n/2^i\}}\quad (n\ge0),            \tag{3}
$$
where braces denote the fractional part. Indeed the contribution of the bits at indices at least $i$ to the exponent in $B_n$ is $-\lfloor n/2^i\rfloor$. Each infinite product is well defined coefficient by coefficient. Changing variables $c=\Psi(w)$ gives
$$
 [c^{-1}]\Phi^n=[w^{-1}]w^n\Psi'(w)=-n b_n\quad (n\ge1).
$$
Put $D=2^h$. By (3), $P_h-\Phi^D=O(c^{1-D})$. Hence for $h\ge2$
$$
 S_1=\sum_{h\ge2}2^{-h}[c^{-1}]P_h\Phi^{-2},\qquad
       \Phi^{-2}=\frac{\Omega_0}{c}
              \prod_{i\ge2}(1-c/P_i)^{-w_i},\qquad w_i=1-2^{1-i}.      \tag{4}
$$
The last identity uses $H_0=c\Omega_0$. The factor at $i=1$ has exponent zero.

## 3. The exact cutoff

Expand (4) for each $h$ separately. A tuple of nonnegative integers $j_i$ on $i\ge2$, with finite support, has
$$
 m=\sum_i j_i,\qquad N=\sum_i 2^i j_i,\qquad
 W(j)=\prod_i\frac{(w_i)_{j_i}}{j_i!},\qquad
 R_h(j)=[c^{-1}]\,P_h c^{m-1}\Omega_0\prod_i P_i^{-j_i}.
$$
Here $(w)_j$ is the rising factorial. The summand is $2^{-h}W(j)R_h(j)$. By degree, $N\le 2^h+m-1$ is necessary, so every row is finite.

For $m=0$ the residue vanishes by (1) with denominator $B_1=c$. For $m=1$ it is one if the selected index is $h$, zero otherwise, again by (1). These terms sum to $\sum_{h\ge2}2^{-h}w_h=1/3$.

For $m\ge2$ let $J$ be the last occupied index. Since $N\ge 2^J+4(m-1)$, only $h>J$ can contribute. We have
$$
             R_h(j)=[c^{-1}]\frac{c^{m-1}C_h}{\prod_i P_i^{j_i}}.        \tag{5}
$$
Indeed $P_h\Omega_0=C_h H_h$, and the error from dropping $H_h-1$ has degree at most $m-1+(2^h-1)-N+1-2^{h+1}<-1$. In particular, every selection without a repeated index vanishes by polynomial divisibility.

At the actual parameter $P_i=f_c^{i+1}(0)$ with $f_c(z)=z^2+c$. It is squarefree because it is monic integral with derivative $1$ modulo two. Each root occurs at those indices for which its exact return period $p$ divides $i+1$. Therefore
$$
          R_h(j)=0\qquad\text{if}\quad
             h\ge \max_{p\ge1}\ p\sum_{p\mid i+1}j_i.                   \tag{6}
$$
In this range the numerator contains each root with multiplicity at least $\lfloor h/p\rfloor$, enough to clear its denominator.

## 4. All pairs

By (5) only $j_{p-1}=2$ alone can matter, with $p\ge3$. By (6) the row must be $h=p+s$ with $0\le s<p$. Put $G=P_{p-1}$. Since $P_p=G^2+c$ we have $P_{p+l}\equiv P_l\bmod G^2$ for all $l\ge0$. Cancelling one $G$ and using this congruence gives
$$
  R_{p+s}=[c^{-1}]\,\frac{c C_{p-1} C_s}{G}
         =[c^{-1}]\,c C_s\frac{\Omega_0}{H_{p-1}}
         =\Lambda(c C_s).
$$
For the last step the error has degree at most $2^s-2^p<-1$. Using (2) gives the complete pair contribution
$$
 \begin{aligned}
  \sum_{p\ge3}2^{-p}(1-6\cdot2^{-p}+8\cdot4^{-p})
                   \left(-1+\frac12+2\sum_{s=2}^{p-1} 2^{-s}\right)
   &=\sum_{p\ge3}\left(2^{-p-1}-7\cdot4^{-p}+28\cdot8^{-p}-32\cdot16^{-p}\right)\\
   &=\frac1{30}.
 \end{aligned}                                                        \tag{7}
$$
The selected terms are absolutely summable. Thus their subtraction from (4) is valid without any interchange of the remaining terms.

## 5. Keeping the multiplicities together

There is a way to keep the infinitely many repetitions coupled. The following estimate sums the absolute values **after** the multiplicities at a given set of modified sites have been combined, but before summing over those sets or over $h$. It treats every spatial term of the actual $S_1$.

Put $Z_i=1-c/P_i=P_{i-1}^2/P_i$, $\alpha_i=2^{1-i}$, $L_i=Z_i^{\alpha_i}-1$ on the exterior, using the branch at infinity. For a finite subset $S\subseteq\{2,3,\dots\}$ define
$$
 E_{h,S}=[c^{-1}]\frac{P_h}{P_1}\prod_{i\in S} L_i .
$$
As $L_i=O(c^{1-2^i})$, this is zero for $\max S>h$. Then for **every** $0<r<2$,
$$
 \boxed{\qquad
   \sum_{h\ge2} 2^{-h}\sum_S r^{\sum_{i\in S} i}\, |E_{h,S}|<\infty,
   \qquad
   S_1=\frac13+\sum_{S\ne\varnothing}\sum_{h\ge2}2^{-h}E_{h,S}.
       \qquad}                                                       \tag{8}
$$
To see the relationship to the original selections, let $t_i$ be arbitrary separate formal scalars. Then
$$
 \frac1{P_1}\prod_{i\ge2}(1+t_i L_i)
     =\frac{\Omega_0}{c}
       \prod_{i\ge2}\left((1-t_i) Z_i^{-1}
                                 +t_i Z_i^{-w_i}\right).             \tag{9}
$$
This follows from $c\Omega_0=\prod_{i\ge1}Z_i$, $Z_1=c^2/P_1$. On the right a selection of $j_i$ copies has weight
$1+t_i((w_i)_{j_i}/j_i!-1)$ at that site. Taking the coefficient of $\prod_{i\in S}t_i$ therefore combines **all** multiplicities with the excess over weight one at marked sites and weight one at every unmarked site. At all $t_i=1$ it is the requested $\Phi^{-2}$. At all $t_i=0$ the $h$-th residue is $[c^{-1}]P_h/P_1$, one when $h$ is even and zero otherwise, from the poles $0,-1$. The constant subtotal is therefore $1/3$. The linear subtotal in §3 has the same value, although it collects different terms.

**Uniform analytic bound.** Write $g_i(w)=\log Z_i(\Psi(w))$, vanishing at infinity. This is a single-valued analytic logarithm since the function has neither zeros nor poles in the exterior disk and takes value one at infinity. We have
$$
    |\Re g_i(w)|\le C i,\qquad
    \|g_i\|_{L^p(|w|=R)}\le C p i,\qquad
    \|L_i(\Psi(w))\|_{L^p(|w|=R)}\le C p i\,2^{-i}                     \tag{10}
$$
uniformly over $1<R<\infty$, $p\ge1$, with normalized angular measure.

In fact $|P_i(c)|\ge 5^{-i}/4$ outside $M$. If $|P_i|\le1$ then $|c|\le2$ and all the earlier orbit points have modulus at most two. If $0<\delta=|P_i|<5^{-i}/4$, the disk $|z|\le2\delta$ is carried into itself by $f_c^{i+1}$. The first error is $|z|^2$, and every subsequent error grows by at most five while below one, so the final difference from $P_i$ is less than $\delta$. This would put $c$ in $M$. The case $P_i=0$ is periodic and already belongs to $M$. Using $Z_i=1-c/P_i$ and $Z_i^{-1}=1+c/P_{i-1}^2$ gives the claimed real-part bound for $|c|\le2$. For $|c|>2$, $|P_j|\ge|c|$ for all $j$, giving uniform bounds there as well. To control the imaginary part, average $\Re\cos(g_i/(2Ci))$ on the circle. Its mean is one, and pointwise it is at least $\cos(1/2)\cosh(\Im g_i/(2Ci))$. This gives the $L^p$ estimate without requiring a uniform pointwise argument bound. Finally $|e^{\alpha_i g_i}-1|\le \alpha_i|g_i|\exp(Ci\alpha_i)$ proves the third estimate.

At $D=2^h$ use the residue circle $R=\exp(1/D)$. There $|P_h(\Psi(w))|\le C$ by the escape estimate. Explicitly $|\Psi(w)|$ is bounded for $1<R\le e^{1/4}$. If $|P_h|>2\max(1,\sqrt{|c|})$ then each subsequent iterate has modulus at least half the previous squared, so $1=D\log R\ge\log(|P_h|/2)$. Also $|P_1|$ is bounded below, and the area theorem gives $\|\Psi'\|_2\le C\sqrt D$ since $\sup_{n\ge1} n R^{-2n}\le C D$. Choose $p_i=C_0 i^2$ with $\sum_{i\ge2}1/p_i\le1/2$. Changing variables and then using Hölder and (10) yields the individual estimate
$$
       2^{-h}|E_{h,S}|\le C\,2^{-h/2}
                             \prod_{i\in S}(C i^3 2^{-i}) .
$$
Summing gives (8) by the convergent product $\prod_{i\ge2}(1+C i^3(r/2)^i)$. Thus the signed cancellation of all multiplicities has removed the need for absolute convergence in the individual multiplicities in this grouping.

The same argument gives absolute convergence after replacing $L_i$ with $\log Z_i$ times $\alpha_i$ at finitely many sites. It does **not** make the remaining fixed-$S$ sum over $h$ a finite algebraic calculation. At one site $P_1^{-1}L_i$ is generally branched at the centers of $P_i$ and $P_{i-1}$. Unlike rational poles, such a branch cannot simply be evaluated from finitely many derivatives at those centers.

The two decompositions in §§3 and 5 have different summands. The [complete three-factor contribution](ThreeFactors.md) and [an algebraic family with arbitrarily many factors](RepeatedLevels.md) use §3. They can be subtracted in row order, with their overlap removed as in RepeatedLevels §4. We have no finite evaluation for the remainder.
