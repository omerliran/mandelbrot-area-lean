# A sharp Dirichlet contraction from the negative tip

Informal proof, 29 December 2026. Let $\Phi$ be the parameter Böttcher coordinate with the monic normalization. Define $h(u)=-1/\Phi(-2/u)$, $h(0)=0$, and
$$
         g_k=[u^k]\frac{u h'(u)}{1-h(u)} .
$$
The estimate is
$$
    \boxed{\,g_1=g_2=1/2,\qquad 0<g_k<1/2\quad(k\ge3)\,}.             \tag{1}
$$
In particular $\ell(u)=\log((1-h(u))/\sqrt{1-u})$ has $[u^k]\ell=(1/2-g_k)/k$ for $k\ge1$. Its coefficients are nonnegative, strictly positive from degree three on. This bounds the squared norm of composition by $h$ on the Dirichlet space by exactly $1/2$, with equality only in the limit. The [application to area](JumpMeasure.md) uses the inverse of the resulting positive operator. The proof uses a quantitative exterior expansion in a sector for $k\ge6000$, and an integer certificate rounding each nonnegative coefficient upward through degree 6000. The [reproducible certificate](check_tip_contraction.py) checks the finite range in two ways with integer arithmetic.

## 1. Sector and shift of the fixed point

Put $\tau=1-u$, $t=|\tau|$, $A=2/\sqrt3$. We prove
$$
 \begin{split}
    &0<t\le 1/25,\qquad |\arg\tau|\le 2\pi/3,\\
    &h=e^{-Z},\qquad
      \left|\log\frac{Z}{A\sqrt\tau}\right|
                    \le t(3.85+0.20\log(1/t))<0.18,\\
    &\Re Z\ge 0.30\sqrt t,\qquad |Z|\le1.4\sqrt t.                    \tag{2}
 \end{split}
$$
Square roots of $\tau$ use the principal branch. All finite decimals in estimates are rationals.

Let $X=2/u$, $Y_0=X$, $Y_{j+1}=Y_j^2-X$, so $Y_j=P_j(-X)$ for $j\ge1$. The fixed point near $2$ is $\beta=2+d$, with $d(3+d)=X-2=2\tau/(1-\tau)$. On the indicated disk $|d|\le0.71t$ by continuity from $d=0$, since $0.71(3-0.71/25)>2/(1-1/25)$. Write $p_j=Y_j-\beta$. Then
$$
       p_0=d(2+d)=\frac{4\tau}3\frac{1+d/2}{(1+d/3)(1-\tau)},
 \qquad p_{j+1}=p_j(4+2d+p_j).                                       \tag{3}
$$
Set $p_j=2\cosh Z_j-2$, starting with $Z_0=2\operatorname{arsinh}(\sqrt{p_0}/2)$ where the branch is positive for positive $\tau$. We have
$$
      \left|\log\frac{Z_0}{A\sqrt\tau}\right|\le0.65t,\qquad
              |Z_0|\ge 1.12\sqrt t .                                \tag{4}
$$
For the square root the absolute log correction in (3) is at most
$$
       \tfrac12\left(\frac{0.71}{6(1-0.71/50)}
                          +\frac1{1-1/25}\right)t <0.582t.
$$
For $v=\sqrt{p_0}/2$, $|v|^2\le0.361t$ and integration of $(1+v^2)^{-1/2}$ along a segment gives
$$
       |\operatorname{arsinh}(v)/v-1|
            \le |v|^2/(6(1-|v|^2)^{3/2}).
$$
Thus the absolute log correction here is below $0.064t$. These bounds prove (4).

## 2. A summable bound for the complex increments

Suppose $z=Z_j$ is in the sector $|\Im z|\le3\Re z$, $\Re z>0$. Set $a=\cosh z$. To define $Z_{j+1}$ continue $w(0)=2z$ along the segment from $0$ to $d$ in
$$
       \cosh w(\xi)=2a^2-1+2\xi(a-1).
$$
The two factors for the critical values $\pm1$ are $2(a-1)(a+1+\xi)$ and $2(a^2+\xi(a-1))$. In particular
$$
 \frac{|w'(\xi)|}{2|z|}
 \le \frac{|\tanh(z/2)|}{2|z|\,|a|}
     \left[(1-0.029/|a+1|)
          (1-0.029(1+|a|)/|a|^2)\right]^{-1/2}.                      \tag{5}
$$
The brackets are positive. Here $|\xi|\le0.71/25<0.029$, and $a\ne1$ since $\Re z>0$. The next bound also justifies continuation.

The following table gives upper bounds $D(|z|)$ for (5).
$$
\begin{array}{c|ccccc}
r=|z| &(0,1/2]&(1/2,1]&(1,2]&(2,4]&(4,\infty)\\ \hline
 D(r)&0.33&0.50&1.20&1.00&0.61/r
\end{array}                                                         \tag{6}
$$
Here are details for verification. Write $p=\Re z$, $q=|\Im z|$. Then
$$
       |\cosh z|^2=\sinh^2 p+\cos^2 q\ge17/81 .
$$
For $q\le\sqrt2$ minimize $q^2/9+(1-q^2/2)^2$ and otherwise use $q^2/9$. This applies also to $z/2$, so $|a+1|=2|\cosh(z/2)|^2\ge34/81$. In the first four columns use
$$
       \frac{|\tanh(z/2)|}{2|z|\,|a|}
          \le \frac{\cosh(p/2)}{4|\cosh(z/2)|\,|a|},
$$
by integration of the derivative of $\sinh$. The ratio $\cosh(p/2)/|\cosh(z/2)|$ is at most $32/31,8/7,1/0.54,\sqrt{1+81/17}$ respectively. In the first three columns bound $|\cosh(z/2)|$ from below by $31/32,7/8,0.54$ respectively, using $\cos(1)>0.54$. Lower bounds for $|a|$ in these four columns are $7/8,0.63,\sqrt{17}/9,0.67$. For the second use $p^2+(1-q^2/2)^2\ge r^2/10+(1-9r^2/20)^2\ge0.4025$. For the fourth use $\sinh(2/\sqrt{10})>0.67$. In the last column use $|a|\ge\sinh(4/\sqrt{10})>1.62$ and $|\tanh(z/2)|\le\coth(2/\sqrt{10})<1.8$. Substitution gives (6).

Take $Z_{j+1}=w(d)$. Thus $|Z_{j+1}/(2Z_j)-1|\le |d|D(|Z_j|)$, in particular $|Z_{j+1}|\ge1.93|Z_j|$. For any initial segment on which the sector condition holds, (4) and this growth give
$$
         \sum_j D(|Z_j|)\le 4.22+0.26\log(1/t).                      \tag{7}
$$
Indeed the first column costs at most
$0.33(1+\log(1/(2.24\sqrt t))/\log(1.93))\le0.26\log(1/t)$.
There are at most four terms in $(1/2,4]$, at most three in $(1,4]$, and at most two in $(1,2]$. Their combined bound is $0.50+2(1.20)+1=3.90$. The last column costs at most $(0.61/4)\cdot1.93/0.93<0.32$.

Consequently the sum of the absolute logarithmic errors of $Z_{j+1}/(2Z_j)$ is bounded by
$$
 \frac{0.71t}{1-1.20(0.71/25)} (4.22+0.26\log(1/t))
                      \le t(3.2+0.2\log(1/t)).
$$
Adding (4) gives a total below $0.18$ even at the largest $t$. Since $\pi/3+0.18<\arctan 3$, this proves the sector assumption inductively and justifies the calculation for the entire orbit. The convergent product defines $Z=\lim_j2^{-j} Z_j$ and gives (2), using $\cos(\arctan3)=1/\sqrt{10}$. In particular $\Re Z_j$ tends to infinity, so $-2/u$ is exterior. For positive real $\tau$ the escape formula gives $Z=\log(-\Phi(-2/u))$ because $Y_j=d+2\cosh Z_j$ and $2^{-j}\log Y_j\to Z$. The locally uniform product convergence and the identity theorem give $h=e^{-Z}$ on the sector. This proves (2).

## 3. An explicit coefficient contour

Apply (2) to
$$
   \ell=\log A+\log\frac{Z}{A\sqrt\tau}
             -Z/2+\log\frac{\sinh(Z/2)}{Z/2}.
$$
The identity holds with the normalized logarithms by continuity from the positive real ray. Put $E=\ell-\log A+\sqrt\tau/\sqrt3$. Then
$$
         |E|\le t(5+0.30\log(1/t))                                   \tag{8}
$$
throughout the sector. In detail $|Z-A\sqrt\tau|\le1.4\sqrt t\,|\log(Z/(A\sqrt\tau))|$, and the last logarithm costs less than $0.086t$ by the series of $\sinh$, since $|Z/2|\le0.14$. This proves (8).

Take $r=1.004$. The entire dented disk $|u|\le r$, $|\arg(1-u)|\le2\pi/3$, $u\ne1$, maps to the exterior, with $u=0$ interpreted at infinity. For $|u|\le1$ this follows by escape and the uniqueness of the point $-2$ with modulus two in $M$. For the rest outside (2) use just $P_2$. Put $v=|u|^2-1\in[0,0.0081]$ and $R=|\tau|^2\ge1/625$. Then
$$
 \begin{split}
 P_2(-2/u)&=2(1+7\tau-\tau^2+\tau^3)/u^4,\\
 |1+7\tau-\tau^2+\tau^3|^2-(1+v)^4
 &=R[58+12v+10v^2-(24+16v)R+8R^2]\\
 &\hspace{10mm}-11v-7v^2-5v^3-v^4>0.003 .
 \end{split}
$$
The expansion uses $2\Re\tau=R-v$. The derivative in $R$ is bounded below by $58-(24+16\cdot0.0081)^2/24>0$. At $R=1/625$ use $v\le0.0081$ in all negative terms. Thus $|P_2|/2>1.001$, and $|Y_{j+1}|\ge |Y_j|^2-2$ gives
$$
             \log|\Phi(-2/u)|\ge\tfrac14\operatorname{arcosh}(1.001)>0.01 .
$$
At the points of the outer arc $|u|=r$ covered by (2) we have $t\ge0.004$, so the same lower bound follows from $\Re Z$. Hence $|h|\le e^{-0.01}$ on the full outer arc. There $|E|\le12$, by $1-|h|>0.009$, $|\arg(1-h)|\le\pi/2$, $0.004\le t\le2.004$ and $|\arg\tau|\le2\pi/3$.

Inside the contour, $\ell=\log(1-h)-\frac12\log\tau$ is holomorphic using the principal branches, since $|h|<1$. The two straight edges have $\tau=t e^{\pm2\pi i/3}$, with $t\le 1/25$ until reaching the outer arc. There $|u|=\sqrt{1+t+t^2}\ge e^{t/2}$ by differentiation for $0\le t\le1$. Deform the coefficient integral to the outer arc and these two edges. The small circle about $u=1$ vanishes in the limit by (8). For $k\ge 2$ this gives
$$
   |[u^k]E|\le12r^{-k}
      +\frac4{\pi k^2}\left(5.075+0.30\log(k/2)\right).               \tag{9}
$$
For the edges use (8) and $v=kt/2$, bound $\log(1/t)$ by $\log(k/2)+\log^+(1/v)$, and use $\int_0^1 v\log(1/v)\,dv=1/4$.

The Wallis bound gives
$$
 -[u^k]\frac{\sqrt{1-u}}{\sqrt3}
     =\frac{1}{2\sqrt3 k}\binom{2k-2}{k-1}4^{1-k}
       >\frac{1}{2\sqrt{3\pi}\,k^{3/2}} .
$$
This exceeds (9) for $k\ge6000$. To see the comparison at $6000$, multiply both sides by $k^2$. The leading lower bound exceeds $\sqrt{6000}/7>11$, while the right side is below $0.1+(4/3)(5.075+0.30\cdot9)<11$ using $r^{6000}>e^{23}>5\cdot10^9$. Both terms of (9) times $k^{3/2}$ are decreasing for $k\ge6000$. Therefore $[u^k]\ell>0$ there. In fact the argument gives
$$
      g_k=\frac12-\frac{1}{2\sqrt{3\pi k}}+O(\log k/k).
$$

## 4. A certificate for the remaining finite range

All the formulas here are power-series identities at the origin. For $X,Y_j$ from §1 put $B_j=X/Y_j^2$ and $C_j=(1-B_j)^{-1}$. From the exact recurrence,
$$
 B_0=u/2,\qquad B_{j+1}=\tfrac u2(C_j-1)^2,\qquad
 h=\tfrac u2 \prod_{j\ge0}(1-B_j)^{-1/2^{j+1}} .
$$
The product follows by writing $Y_{j+1}=Y_j^2(1-B_j)$ with monic normalization for the roots at infinity. In particular $B_j$ starts at $2^{j+1}-1$ and all these series are nonnegative. Define
$$
     L=\frac{u h'}h-1=\sum_{j\ge0}2^{-j-1}(u B_j')C_j,\qquad
     h_1=\tfrac12,\qquad
     h_{k+1}=\frac1k\sum_{i=1}^{k}L_i h_{k+1-i}.
$$
Finally $g_k=k h_k+\sum_{i=1}^{k-1}h_i g_{k-i}$ and $k[u^k]\ell=1/2-g_k$.

The following exact integer calculation was run through degree $6000$. It stores an upper bound for each coefficient in units of $1/D$ and rounds upward after each indicated operation. Every operation is monotone on nonnegative entries. In the inverse-series update, if $C_{<r}$ is the true prefix, the exact next block of length $s\le r$ is the first $s$ terms of
$$
         C_{<s}\cdot u^{-r}\,[B C_{<r}]_{[r,r+s)} .
$$
This follows by solving $C=1+BC$ for the tail by multiplication by $C$. It justifies the same operation on upper bounds. Clearing the constant of $C$ before computing $B_{j+1}$ is exact since $C(0)=1$. The packed convolution is ordinary Kronecker substitution, with base $2^{192}$. The checked input bounds give products of coefficients below $2^{176}$ before summing fewer than $2^{13}$ of them, so there is no carry across slots.

The first calculation gives
$$
       6000,\qquad
       18369956994260345422,\qquad
       18446744073709551616.
$$
The last two integers are twice the largest upper numerator on degrees $3$ through $6000$ and the common denominator.

The second calculation uses $D=2^{80}$ with a different increasing triangular recurrence. For each $B=B_j$, $d=2^{j+1}$, let $X=(1-B)^{-1/d}$. Then
$$
 d n X_n=\sum_{i=0}^{n-1}(d i+n-i)X_i B_{n-i}.
$$
This follows by differentiating $X$. It has no subtraction of series. The code solves each lower-triangular system by recursively splitting the indices into two halves and adding the contributions from the solved left half to the right by exact products before rounding, and multiplies the resulting $X$ factors directly for $h$. The final $g$ is computed from $(u h')/(1-h)$ by a series inverse. The result on $3,\ldots,6000$ is
$$
  D=1208925819614629174706176,\quad
  2\max\overline g_k=1203893501573326315190030,\quad
  D-2\max\overline g_k=5032318041302859516146,
$$
where $\overline g_k$ denotes the upper numerator in units $1/D$ and the maximum occurs at $6000$.

Exact equalities at $1,2$ follow immediately from $h_1=1/2$, $h_2=1/8$. This completes (1). These calculations use Python integers. They have not been formalized in Lean.

## 5. Sharp squared norm and strictness

For clarity, let $\|f\|_{\mathcal D}^2=\sum_{n\ge1}n|f_n|^2$ with constant terms removed. Set $T_{kn}=[u^k]h(u)^n$. The entries are nonnegative by §4, $T_{kn}=0$ for $k<n$, and $\sum_kT_{kn}=1$ by (2) and monotone convergence on the positive radius. Moreover $g_k=k\sum_{n\ge1}T_{kn}/n$. Cauchy–Schwarz gives
$$
       k|[u^k]f(h)|^2\le g_k\sum_{n\ge1} n T_{kn}|f_n|^2.
$$
Thus $\|f\circ h\|_{\mathcal D}^2\le\|f\|_{\mathcal D}^2/2$. For nonconstant $f$ the summed inequality is strict. Indeed each column has positive entries in degrees $k\ge\max(n,3)$ by the positive first factor $(1-u/2)^{-1/2}$ in §4.

The factor is sharp, even for the squared essential norm. Take $f_N(u)=\sum_{n=1}^N u^n/n$. Since $h(e^{-1/k})\le\exp(-c/\sqrt k)$ for all $k\ge1$ by (2) and adjustment over finitely many $k$,
$$
      k\sum_{n>N}T_{kn}/n
       \le e k\sum_{n>N}h(e^{-1/k})^n/n=o(1)
$$
uniformly for $1\le k\le N^{2-\epsilon}$ at every fixed $0<\epsilon<1$. For example bound the right side by $C k^{3/2}\exp(-cN/\sqrt k)$. Consequently
$$
     \|f_N\circ h\|_{\mathcal D}^2
          \ge \sum_{k\le N^{2-\epsilon}}\frac{(g_k-o(1))_+^2}{k}
          \ge ((2-\epsilon)/4+o(1))\log N .
$$
Use $g_k\to1/2$ from §3. The squared input norm is $\log N+O(1)$ and the normalized inputs converge weakly to zero by coordinatewise convergence. Letting $\epsilon\downarrow0$ proves both norm claims.
