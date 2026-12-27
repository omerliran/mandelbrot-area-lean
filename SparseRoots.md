# A sparse sum over roots of a critical orbit polynomial

Informal proof, 27 December 2026. Write $P_0(c)=c$, $P_{j+1}(c)=P_j(c)^2+c$, $D=2^m$, $dm=dA/\pi$ and $a=m(M)$. The shifted trace in [UnitLogs](UnitLogs.md) is
$$
           \sum_{P_m(x)=D} \frac{D\bar x}{P_m'(x)}\ \longrightarrow\ a .
$$
I obtain a trace with the **same limit** supported on at most $O(D^{1-\eta})$ of these roots for some absolute $\eta>0$. It uses a different weight. The decision to keep a root only tests less than half of its own critical orbit. The retained terms are algebraic numbers. This does not bound the work of identifying them or give a finite evaluation of the limit.

## 1. The rule

Take $N=\lfloor m/8\rfloor\ge2$, and $k$ the largest factorial at most $N$. Form a rational-coefficient polynomial
$$
 H(c)=\frac1{Nc}\sum_{j=N}^{2N-1}
       \left(P_{j+1}(c)-P_j(c)P_{j+k}(c)\right).
$$
Cancel $c$ in every summand. Use the fixed polynomial $g$ and the following polynomial primitive
$$
 \begin{aligned}
 L&=1024,\qquad g(t)=t\left(\frac{L-t}{L-1}\right)^{L-1},\\
 W_m(x,y)&=\int_0^y g\left(H(x)H(v)\right)^m\,dv .
 \end{aligned}
$$
The integral means ordinary rational polynomial integration. Set $\delta=1/2048$ and
$$
       X_m=\{x:P_m(x)=D,\ |H(x)|>\delta\}.
$$
Then
$$
 \boxed{\quad \#X_m=O(D^{1-\eta}),\qquad
           a=\lim_m\sum_{x\in X_m}\frac{D}{P_m'(x)}W_m(x,\bar x).\quad}  \tag{1}
$$
The error in discarding the other terms of this **modified** sum is $O(D^{-3})$. This estimate concerns the deletion only. In particular (1) makes no exponential error claim about the approximation to $a$. The proof of the limit uses [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). The count does not.

Two elementary properties explain the choice. The degree $b$ of $H$ is at most $2^{3N}\le D^{3/8}$. Also $|H|\le24$ on $M$ by the maximum principle, using $|c|\ge1/4$ on its boundary and $|P_j|\le2$ there. On every fixed attracting component, pointwise,
$$
                     H(c)=1+O_c(e^{-\epsilon_c m}).                     \tag{2}
$$
Indeed $p\mid k$ eventually for its period $p$, and $P_j-P_{j+k}$ is exponentially small in $j$ there. Each numerator is $c+P_j(P_j-P_{j+k})$. At zero $H(0)=1$.

For comparison, under harmonic measure from infinity $H$ is exponentially unlikely to be bounded away from **zero**. We prove this first.

## 2. A shift of the exterior angle

Use $\Psi$ for the normalized inverse exterior map of $M$, and $C(\theta)=\Psi(e^{i\theta})$ in radial boundary values. Let $\theta$ be uniform on a full circle. Write $Y_l(\theta)=P_l(C(\theta))$. For $l\ge j\ge1$,
$$
 \left\|Y_l(\theta+\pi 2^{-j}) -
               (-1)^{2^{l-j}}Y_l(\theta)\right\|_2\le C_0\,2^{-j/6}.   \tag{3}
$$
Thus the shift almost changes the sign at time $j$ and almost preserves every later value. Uniformity in $l$ is useful.

For the proof let $d=2^l$. At infinity the inverse dynamical map has expansion
$$
               \psi_c(u)=u+\sum_{r\ge1,\ r\ {\rm odd}} A_r(c)u^{-r}.
$$
The coefficient $A_r$ is a polynomial of degree at most $(r+1)/2$, by $\psi_c(u)^2+c=\psi_c(u^2)$ and the leading normalization. The even coefficients vanish since this germ is odd. For $c\in M$ it is univalent on $|u|>1$, so $|A_r(c)|\le1/\sqrt r$ by the area theorem.

Here are the two Dirichlet estimates we use. For $B$ a polynomial of degree $h$ with $B(\Psi(w))=\sum_l b_l w^l$,
$$
       \sum_{l>0}l|b_{-l}|^2\le\sum_{l>0}l|b_l|^2\le h\|B\|_M^2.
$$
Integrate $|B'|^2$ inside $\Psi(\{|w|=s\})$, then let $s\downarrow1$ and use Parseval. Thus the full sum weighted by $|l|$ is uniformly bounded for $A_r\circ\Psi$. In particular
$$
 \|A_r(C(\theta+\alpha))-A_r(C(\theta))\|_2
                                  \le C_1\sqrt{|\alpha|}.
$$
For $P_l\circ\Psi$ the negative energy is at most $d$, since its only positive term is $w^d$.

Use the formal identity
$$
           P_l(\Psi(w))=w^d+\sum_{r\ge1,\ r\ {\rm odd}}
                                  A_r(\Psi(w))w^{-rd}.
$$
It follows by the dynamical coordinate of the critical value, initially near infinity. The equality of any given Laurent coefficients needs only finitely many terms. Through frequencies of absolute value at most $Rd/2$ one can omit all $r>R$, by the degree bound on $A_r$. Upon rotation by $\alpha=\pi 2^{-j}$ the pure powers all pick up exactly the sign in (3). Projecting the difference onto those frequencies therefore gives norm at most $C_1 R\sqrt\alpha$. The remaining frequencies of the actual two functions contribute $O(R^{-1/2})$ for $R\ge2$ by the negative energy bound. Taking $R$ of order $2^{j/3}$ proves (3). No convergence of a substituted infinite dynamical series on the boundary was used.

## 3. Large deviations on both lists

Take real or imaginary parts, with either sign, of either sequence
$$
                   Y_{j+1},\qquad Y_jY_{j+k}\qquad(N\le j<2N)
$$
and denote the result by $B_j$, so $|B_j|\le4$. I claim that for each fixed $u>0$,
$$
             \Pr\left(\sum_{j=N}^{2N-1}B_j>Nu\right)
                           \le C_u e^{-c_u N}.                         \tag{4}
$$
For the first sequence use the shift at time $j+1$, and for the second the shift at time $j$. By (3) and boundedness, this sends $B_j$ to $-B_j$ with $L^1$ error $O(2^{-N/6})$ and fixes each $B_i$ with $i>j$ up to the same error. Put $S_j=\sum_{i=j}^{2N-1}B_i$. Averaging before and after rotation, using the Lipschitz bound of the exponential on $[-4N,4N]$, gives for $0<t\le1$
$$
 \mathbb E e^{tS_j}
     \le e^{8t^2}\mathbb E e^{tS_{j+1}}
                      + C t N e^{4tN}2^{-N/6}.
$$
Here $\cosh(t B_j)\le e^{8t^2}$. Iterating and taking $t$ small enough that $4t<(\log2)/6$ and $8t<u$ proves (4) by Markov's inequality. This gives
$$
        \Pr(|H(C(\theta))|>\delta/2)\le C_2 e^{-c_2 m},               \tag{5}
$$
using $|C|\ge1/4$, with constants independent of the lag $k$ in the allowed range.

To pass to the actual roots write $w_i=\Psi^{-1}(x_i)$ for $P_m(x_i)=D$. The estimate $|P_m(\Psi(w))-w^D|\le3$ implies that the logarithms of $w_i$ are
$$
               (\log D+2\pi i r)/D+O(D^{-2}),\qquad 0\le r<D,
$$
one per index. For clarity take each logarithm branch of $v$ on $|v-D|\le4$, then $w=\exp((\log v+2\pi i r)/D)$, and apply Rouché to $P_m(\Psi(w))-D$ against $v-D$.

The function $w^{-b}H(\Psi(w))$ is bounded by 24 on the exterior by the maximum principle. For all $1\le p\le m$ and all large $m$, Poisson majorization gives
$$
       D^{-1}\sum_i |H(x_i)|^p\le C_3\,\mathbb E |H(C(\theta))|^p.   \tag{6}
$$
Indeed $\max |w_i|^{bp}$ is bounded since $b\le D^{3/8}$. The average of the Poisson kernels at $1/w_i$ is bounded pointwise. Each is at most a constant times $s/(s^2+u^2)$, where $s=(\log D)/D$ and $u$ is circular distance to its argument. The arguments are separated by at least $1/D$, so summing over intervals of length $s$ proves the bound.

By (5) and (6) the fraction exceeding $\delta$ is at most
$$
     C_3\big(2^{-p}+C_2 e^{-c_2 m}(24/\delta)^p\big).
$$
Take $p$ a sufficiently small fixed positive multiple of $m$ for the count in (1). The same proof works with $D+1$ in the target.

## 4. Restoring the area with a polynomial

Write $U=D/(D-P_m)$, $G$ for the exterior Green function extended by zero, and
$$
              V(c)=W_m(c,\bar c),\qquad
              \bar\partial V(c)=g(|H(c)|^2)^m.
$$
The degree of $V$ is at most $2Lmb+1<D-2$ for large $m$. The residue identity is
$$
        \sum_i\alpha_i V(x_i)=\int_{\mathbb C} U(c)g(|H(c)|^2)^m dm(c),
          \qquad \alpha_i=D/P_m'(x_i).                                \tag{7}
$$
Indeed $\bar\partial U=-\sum_i\alpha_i\delta_{x_i}$ in normalized area units, and the boundary integral of $UV$ at infinity vanishes by the degree bound.

The real interval $[0,L]$ maps under $g$ into $[0,1]$ with maximum one at $1$. For $G\le D^{-1/2}$ we have
$$
                 |H|\le24 e^{b G}\le32
$$
for large $m$. On this region the multiplier of $U$ in (7) therefore lies in $[0,1]$, and by (2) it tends to one a.e. on $M$. Here we use that almost every parameter of $M$ is attracting. Also $U\to\mathbf1_M$ in $L^1$ by [UnitLogs, §§2–3](UnitLogs.md). More explicitly, on $|P_m|\le\sqrt D$ the difference of $U$ from one is $O(D^{-1/2})$, the excess area here outside $M$ tends to zero, the absolute contribution of the next shell up to $D^{3/2}$ tends to zero by (5) of that note, and the rest is small by growth. This proves convergence to $a$ in the indicated region.

For $G>D^{-1/2}$ we have $|U|\le C D e^{-DG}$ and $|g(|H|^2)|^m\le C_L^m e^{2LmbG}$. Thus the product has vanishing integral there by $2Lmb=o(D)$ and $G(c)\ge\log(|c|-3)$ for large $|c|$. In detail one may bound it by $e^{-\sqrt D/4}e^{-DG/4}$ for all large $D$, whose integral tends to zero. This proves the limit for the full sum in (7).

## 5. Deletion

For $|t|\le1/64$ we have
$$
             |g(t)|\le |t|e^{1+|t|}<1/16 .
$$
When $x_i\notin X_m$, the integrand defining $W_m(x_i,\bar x_i)$ thus has absolute value at most $16^{-m}=D^{-4}$ throughout $\{G\le D^{-1/2}\}$ as a function of its integration variable. Both endpoints are inside this set. We can join them there with length $O(D^{1/4})$. Indeed the curve $\Psi(\{|w|=\exp(D^{-1/2})\})$ has at most this length by Cauchy–Schwarz and the area theorem. Writing $\Psi(w)=w+b_0+\sum_{j\ge1}b_j w^{-j}$, use
$$
              \sum_{j\ge1} j^2 |b_j|^2 e^{-2j/\sqrt D}
                       \le C\sqrt D\sum_{j\ge1}j |b_j|^2 .
$$
From each endpoint follow a straight ray until first contact with the curve and then use an arc. Hence $|V(x_i)|\le C D^{-15/4}$ at the discarded roots. By [UnitLogs (6)](UnitLogs.md), $\sum_i|\alpha_i|\le\sqrt D\|\alpha\|_2=O(\sqrt D)$. The absolute discarded sum is $O(D^{-13/4})$. This proves (1).

## 6. What this does to the logarithm formula

With $x_i,y_j,\alpha_i,\beta_j,L_{ij}$ from [UnitLogs](UnitLogs.md), keep $Y_m=\{y_j:|H(y_j)|>\delta\}$ as well. Then
$$
    a=\lim_m -2\sum_{x_i\in X_m,\ y_j\in Y_m}
       \alpha_i\overline{\beta_j}\,g(H(x_i)\overline{H(y_j)})^m L_{ij}.   \tag{8}
$$
Expand $g(t)^m=\sum_r e_r t^r$. The rational functions $U H^r$ and $(D+1)H^r/(D+1-P_m)$ vanish to order at least two at infinity. Apply (8) of UnitLogs to these two functions by their partial fractions and sum with coefficients $e_r$. The full expression equals the integral of
$$
       U\,\overline{(D+1)/(D+1-P_m)}\ g(|H|^2)^m .
$$
The estimates in (7) of UnitLogs give $L^1$ convergence of the first two factors together to $\mathbf1_M$ by the same decomposition. The far exterior is handled as in §4 above. If either index is discarded, the absolute polynomial factor is at most $D^{-4}$. The absolute logarithm matrix has norm at most $CD$ by the row and column bounds there, and both vectors have bounded Euclidean norm. This proves (8).

One can also keep the original single-root weights $\alpha_i$ and modify them by just $H(x_i)^q$ for any **fixed** positive integer $q$. The result is
$$
         \sum_i\alpha_i\bar x_i H(x_i)^q\to a,\qquad
         \sum_i\alpha_i\bar x_i (1-H(x_i)^q)\to0.
$$
Use (7) with $V(c)=\bar c H(c)^q$. The new multiplier is uniformly bounded on the same near region and tends to one a.e. on $M$. In contrast, under uniform counting on the root list the two multipliers converge to zero and one respectively in every finite $L^p$, by (5)–(6) with arbitrary fixed threshold. Thus replacing weights by their typical values under root counting can lose the whole answer.

The filter in (1) is designed to stay bounded on the real diagonal $t=|H|^2$. Its complex values on the retained roots need not be small. The count alone gives no formula for the sum over those roots, and replacing the modified weights by the unmodified ones on the same subset has not been justified.
