# The mass below the apparent edge

Informal proof, 1 January 2027. We continue the [critical time calculation](CriticalEdge.md). Its density limit (9) vanishes on an interval where the actual density is positive. On that interval the next term has **no ordinary density**. It consists of countably many atoms of explicitly determined mass on a dense set.

Use the notation there, with
$$
   \kappa=\frac3{8\log4},\qquad
   g(u)=u/2-2\kappa u^2,\quad u_*=\frac1{8\kappa},\qquad
   s_*=g(u_*)=\frac1{32\kappa}.
$$
Let $h=4^{-n}$, $L=\log(1/h)$, $t=2-hL$ and $l=-2-t/2$. Then in vague convergence on $0<s<s_*$,
$$
  \boxed{\displaystyle
       \frac Lh\,\rho_t(l+h^2 Ls)\,ds\ \longrightarrow\
        \frac94\sum_{u<u_*} u^2 m_u\,\delta_{g(u)},\qquad
     u=\frac{\pi^2 q^2}{4^{j+1}},\quad m_u=\frac{4^{-j}}3 .}         \tag{1}
$$
Here $q$ runs over the positive odd integers, $j$ over all integers, and $\delta_b$ denotes a unit atom at $b$. We also describe each individual pulse on a smaller scale.

## 1. The inverse near the real interval

Recall $A(b)=\int (x+b)^{-1}d\sigma_*(x)$ in the translated convention of [CriticalEdge §3](CriticalEdge.md#3-the-logarithm-at-the-transition). Put $\sigma_h(E)=h^{-1}\sigma_*(hE)$. We use [CubicTip (4)](CubicTip.md#2-accounting-for-all-scales),
$$
       \sigma_h\ \longrightarrow\ \sigma=\sum_u m_u\delta_u
                            \quad\text{vaguely on }(0,\infty).
$$
Moreover $\sigma_h([0,R])\le C R$ for all $R>0$. Indeed $A(b)-A(2b)=O(1)$ for $b$ small by the real logarithmic estimate and the difference in the integrands is at least $1/(6b)$ on $[0,b]$. For larger $b$ use finiteness. It follows that
$$
   C_h(z)=A(-hz)-A(h)=\int\left(\frac1{u-z}-\frac1{u+1}\right)d\sigma_h(u)
                     \ \longrightarrow\ C(z)
$$
locally uniformly in $\mathbb H$, with $C$ given by the same integral against $\sigma$. This uses the bounds at zero and summation of $O(u^{-2})$ against the tail on dyadic intervals. On bounded sets $|C_h(z)|\le C_0(1+1/\Im z)$. Write $A(h)=L/(6\log4)+b_h$, with $b_h$ bounded and real.

Put
$$
 g_h(z)=\frac{H_t(-2+hz)-l}{h^2 L},\qquad
 r_h(s)=\frac{\omega_t(l+h^2 Ls)+2}{h}.
$$
Then $r_h$ maps $\mathbb H$ into itself, $g_h(r_h(s))=s$, and
$$
         \frac1h\rho_t(l+h^2 Ls)=\frac{\Im r_h(s)}{\pi t}
                                             \quad(s\in\mathbb R).    \tag{2}
$$
The identities
$$
 \begin{aligned}
 F(-2+hz)+2&=\frac{(3/2)hz}{1-(3/2)hz A(-hz)},\\
 g_h(z)&=\frac z2-\frac{9t}{4L}
                 \frac{z^2 A(-hz)}{1-(3/2)hz A(-hz)}
 \end{aligned}                                                       \tag{3}
$$
follow by substitution. Hence $g_h\to g$ locally uniformly in $\mathbb H$ with
$$
                L(g_h(z)-g(z))=-\tfrac92 z^2(C_h(z)+b_h)+o(1).
$$
Let $r$ be the inverse of $g$ on $\mathbb H$ with values in $\mathbb H$. It uses the smaller real root for real $s<s_*$. On compact subsets of $\mathbb H$, Rouché's theorem at this simple root and uniqueness of the upper half-plane solution for $g_h$ give $r_h\to r$. Along any subsequence with $b_h\to b$,
$$
          L(r_h-r)\longrightarrow
               \frac92\frac{r^2}{g'(r)}\big(C(r)+b\big)              \tag{4}
$$
locally uniformly there.

## 2. Boundary values of the first correction

Fix a compact interval in $(0,s_*)$ and use a small open neighborhood in the real axis with closure in that same interval range. Write $y=\Im s$, with $0<y<y_0$ small. Then $\Im r(s)\asymp y$ and $|g'(r(s))|$ stays bounded below. We claim
$$
                         |L(r_h-r)(s)|\le C y^{-4}.                 \tag{5}
$$
For $y\ge L^{-1/3}$ take the circle of radius $K/(Ly)$ about $r(s)$. Its height is comparable to $y$ for fixed $K$ and large $L$. On it (3) gives $|g_h-g|\le C/(Ly)$, since $A(-hz)=L/(6\log4)+O(1/y)$.
 For $K$ large the lower bound for $|g(z)-s|$ dominates this error. This proves (5) in this range by Rouché. Below that height $L\le y^{-3}$. The half-plane Schwarz–Pick bound gives $|r_h(s)|\le C/y$ because $r_h(i)\to r(i)\in\mathbb H$. This proves (5).

Consequently (4) passes to distributional boundary values on that interval. For clarity, extend any smooth compactly supported test $f(x)$ to positive heights by
$$
      \chi(y)\sum_{k=0}^5 (iy)^k f^{(k)}(x)/k!
$$
with a smooth cutoff equal to one near zero and vanishing near $y_0$. Its $\bar\partial$ is $O(y^5)$. Apply Green's formula against the holomorphic functions on the left of (4) to express the boundary test by the interior integral against this $\bar\partial$. Each $r_h$ is continuous down to the real axis by [CriticalEdge §2](CriticalEdge.md#2-only-one-finite-endpoint-value). Bound (5) allows dominated convergence. The same calculation for the limit, first shifted up a height $\epsilon$ then taking $\epsilon\downarrow0$, identifies the distributional boundary values. The bound for the limit follows also from (5).

On the right side of (4) the real constant $b$ contributes nothing to the boundary imaginary part. For each term of $C$ with $u$ in the range of $r$ on a slightly enlarged interval,
$$
       \frac{r(s)^2}{g'(r(s))}\frac1{u-r(s)}
                   =\frac{u^2}{g(u)-s}+\text{holomorphic remainder}.
$$
The remainder is real on the real axis and locally uniformly bounded in these $u$, by removing the simple pole using $g'(u)>0$. Terms outside this range are analytic across the smaller test interval, using the subtraction in the integral at infinity. The imaginary boundary value of $1/(v-s)$ is $\pi\delta_v$.
 Thus (2) and $t\to2$ give (1) on every such subsequence. Since $b_h$ is bounded the result holds along the whole sequence. Positivity turns convergence on smooth tests into vague convergence, by first bounding the mass on compact intervals with smooth majorants.

## 3. The shape at a single atom

Fix an atom $u<u_*$, put $\lambda=g'(u)>0$, $A_u=(9/2)u^2 m_u$, and take real $v$ with $|v|<2\sqrt{\lambda A_u}$. Then, locally uniformly in this interval,
$$
  \boxed{\displaystyle
       \frac{\sqrt L}h \rho_t\left(l+h^2 L
                  \left(g(u)+\frac v{\sqrt L}\right)\right)
          \longrightarrow \frac{\sqrt{4\lambda A_u-v^2}}{4\pi\lambda}.} \tag{6}
$$
The integral of the right side over its interval is $A_u/2$, the full weight in (1). To see this shape, we need control on shrinking neighborhoods in the original rescaling. In particular vague convergence alone would allow a shift larger than $L^{-1/2}$.

For every fixed neighborhood of $u$ the mass $m_u$ is already realized, up to arbitrarily small losses, within $O(\sqrt h)$ of $u$ in $\sigma_h$. Here and below the constant can depend on the allowed loss and the fixed atom. For $1<u<4$ this follows from [CubicTip §3](CubicTip.md#3-the-conditional-distribution-at-one-atom). More explicitly the selected part of the mass lies at landings $c$ with
$$
                   c+2=\tfrac32 h u+O(h^{3/2}) .
$$
The selected center itself has displacement $\tfrac32 h u+O(h^2 L)$ by the quantitative cosine expansion in [TipMass (13)](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches) and the simple cosine zero.
The angular estimate there gives $c+2=\tfrac32(x+2)+O((x+2)^{3/2})$ in the original real coordinate $x$ of the Cauchy density. Thus $(x+2)/h=u+O(\sqrt h)$. The other $u$ follow by a fixed change of $n$ since both the atom position and its weight scale by four together. There are no atoms at the endpoints of these scaled intervals, since $\pi^2$ is irrational.

For $z$ in a compact subset of $\mathbb H$ it now follows that
$$
                L^{-1/2}C_h(u+z/\sqrt L)\longrightarrow -m_u/z .
$$
Indeed the chosen part gives the claimed limit up to the loss, and the rest in a small fixed neighborhood has arbitrarily small mass as the neighborhood and the loss shrink, by vague convergence. The rescaled kernel is bounded there uniformly. Off this neighborhood the difference kernel costs $O(L^{-1/2})$ in integral by the tail bound. Consequently (3) gives
$$
    \sqrt L\big(g_h(u+z/\sqrt L)-g(u)\big)
                                  \longrightarrow \lambda z+A_u/z.
$$
The upper half-plane solution of $\lambda z+A_u/z=v$ has imaginary part $\sqrt{4\lambda A_u-v^2}/(2\lambda)$. It is simple, hence Rouché and (2) prove (6).

In particular the continuous profiles in (6), taken to be zero outside their intervals, account for all the limiting mass on compact subintervals in (1). One precise formulation is to use any continuous test supported there. Keep a finite set of atoms carrying all but a prescribed small mass on that compact set and shorten their $v$ intervals slightly. The corresponding windows are eventually disjoint. Formula (6) integrates on them, while (1) and positivity bound the omitted contribution. No uniform separation of the countable set of atoms is assumed.

## 4. A uniform bound and every positive higher power

On any compact interval $I\subset(0,s_*)$ write
$$
     p_h(s)=h^{-1}\rho_t(l+h^2 Ls),\qquad z=r_h(s).
$$
Then
$$
               \sup_{s\in I}|z-r(s)|=O_I(L^{-1/2}),\qquad
               \sup_I \sqrt L\,p_h=O_I(1).                          \tag{7}
$$
To verify this, $z$ stays bounded by the compactness argument for [CriticalEdge (9)](CriticalEdge.md#4-density-on-both-sides-of-the-transition). Replacing $\log(1/(hL))$ there by $L$ makes a ratio tending to one. The same argument, bounding $\Re z$ by its value at any fixed $s'>s_*$, shows $\limsup\sup_I\Re z\le u_*$. We have $\Im z>0$ and $Q(-2+hz)=1/t$. Put
$$
       A=A(-hz),\qquad
       T=\frac{\Im A}{\Im z}=\int\frac{d\sigma_h(u)}{|u-z|^2}.
$$
Cauchy–Schwarz applied to the difference kernel for $C_h$ gives $|A|\le C(L+\sqrt T)$ since $\int (1+u)^{-2}d\sigma_h$ is bounded. The first identity in (3) gives
$$
   (1+1/t)\left|1-\tfrac32 hz A\right|^2
                           =\tfrac32+\tfrac94 h|z|^2 T .
$$
Subtract $3/2$ and divide by $h$. With $X=|z|\sqrt T$ this implies
$$
          X^2\le C\big(L+X+h(L^2+X^2)\big)
                     \quad\Longrightarrow\quad X=O(\sqrt L).
$$
Thus $hz A=O(hL)$ and $|z C_h(z)|=O(\sqrt L)$. By (3), $|g(z)-s|=O(L^{-1/2})$. The real-part bound selects the smaller of the two separated roots on $I$, proving (7).

For any fixed real $p\ge1$ this gives vague convergence on the same open interval as (1):
$$
   L^{(p+1)/2}p_h(s)^p\,ds
       \longrightarrow \sum_{u<u_*}
              I_p(\lambda_u,A_u)\,\delta_{g(u)},\qquad
   \lambda_u=g'(u),\quad A_u=\tfrac92 u^2m_u ,
$$
where
$$
      I_p(\lambda,A)=
       \frac{(4\lambda A)^{(p+1)/2}}{(4\pi\lambda)^p}
                \frac{\sqrt\pi\,\Gamma(1+p/2)}{\Gamma((3+p)/2)} .
$$
This follows by integrating (6) on shortened windows. On their complement in a compact set use (7) to bound the tested measure by a constant times $L p_h(s)\,ds$ and use the exhaustion in §3. For $p=1$ we recover $I_1=A/2$. In particular
$$
                         I_3=\frac{3A^2}{32\pi^2\lambda}.
$$

## 5. Testing the area normalization

Project a small part of $M$ to the same real coordinate by $x=2\Re(c+2)/(3h)$. By [TipMass (1)](TipMass.md) and tangency at $-2$, the measure obtained by pushing $h^{-4}\mathbf1_M dm$ to $x$ tends vaguely on $x>0$ to
$$
            \sum_u a\,T_0^2 q^4 4^{-4j}\,\delta_u,\qquad
                              T_0=3\pi^2/8 .
$$
Indeed $3u/2=T_0 q^2 4^{-j}$. Compact positive ranges of $x$ force $|c+2|=O(h)$ by the unique leftmost point and tangency.

Restrict $0<x<u_*$ and map $x$ to $g(x)$. Multiply the limiting cubic density measure instead by $32\pi^2 g'(r(s))/(3r(s)^2)$. Its atom at $g(u)$ has mass
$$
                A_u^2/u^2=\tfrac{81}4 u^2 m_u^2=T_0^2q^4 4^{-4j}.
$$
Thus the area measure limit is **exactly $a$ times** this reweighted cubic limit. For example, for any nonnegative continuous test $f$ of compact support in $(0,s_*)$ which is positive somewhere,
$$
 a=\lim_{n\to\infty}
 \frac{h^{-4}\int_{M,\ 0<x<u_*} f(g(x))\,dm(c)}
      {L^2\int_0^{s_*} f(s)
          \frac{32\pi^2 g'(r(s))}{3r(s)^2}\,p_h(s)^3\,ds}.          \tag{8}
$$
The limiting denominator is positive by density of the odd dyadic grid after squaring. It can be computed independently of $a$. The missing scalar is in the normalization of the area of the small copies, i.e. the numerator.

One can test this distinction with the deformations of [CriticalEdge §5](CriticalEdge.md#5-a-test-with-unchanged-edge-data), taking $r\ge3$ there. Their global areas change, but the leading limits on **both** sides of the comparison stay fixed. Here are details. On $\Re(c+2)\asymp h$ near the tip the change of $c$ is $O(h^r)$ and the derivative is $1+O(h^{r-1})$. The region near the tip is mapped to the corresponding region of the deformed compact set, since the deformation is a local homeomorphism and maps the exterior conformally onto its image, with the same tip and no other preimage there. Thus the pushed area limit is unchanged by a change of variables.
 The leftmost point remains unique, by compactness away from it, smallness of the deformation and the tip tangency near it.

For the reciprocal measure the atom $2/3$ at $-2$ is unchanged, and its remaining boundary density in the original coordinate is $\Im F/(\pi|F+2|^2)$. This follows just as in [CubicTip §1](CubicTip.md#1-the-atom-and-the-other-third), since the deformed inverse stays bounded away from the tip off its original endpoint. On fixed compact positive ranges of the scaled coordinate it changes by a multiplicative $1+O(h^{r-1})$. For the imaginary part, factor the difference between the perturbation at $c$ and at $\bar c$ using its order of vanishing. Thus the same vague limit and the same concentration within $O(\sqrt h)$ hold. The bounds and expansions of §1 persist by (6) of CriticalEdge and the positive measure estimate there. This proves the same limits in §§2–4. For the deformed body the ratio in (8) therefore still gives the **original** $a$. Identification of this number with the global area for the actual quadratic family uses the scaled return law. A further evaluation of that normalization remains open.
