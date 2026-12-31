# Squared relative orbit distance and a logarithmic multiplier bound

31 December 2026. Informal. Fix $c$ in a bounded disk $B$, write $f(z)=z^2+c$, $dm=dA/\pi$, and let
$$
   m_p=\min(1,|f(0)|,\ldots,|f^p(0)|),\qquad L=\log(ep).
$$
For cycles $C$ of exact period $p$ with multiplier $\mu_C$, counted once per cycle, and any fixed $\rho>1$, I obtain the pointwise bound
$$
  \boxed{\displaystyle
   \sum_{p_C=p,\ |\mu_C|\ge\rho}\frac{\log|\mu_C|}{|\mu_C|^2}
        \ \le\ C_{\rho,B}\, L(L+|\log m_p|).}                     \tag{1}
$$
As usual a zero $m_p$ makes the bound vacuous. The estimate is for one period. It is useful when its square sum is concentrated at very large but subexponential multipliers. For many different periods the estimates in [ReturnRadii](ReturnRadii.md) have a different advantage. We do not claim that summing (1) gives that bound.

For example the right side is $O_{\rho,B}(L^2)$ in every fixed finite $L^q(B,dm)$ by [OrbitMinimum](OrbitMinimum.md). In particular the inverse square sum at period $p$ from $\log|\mu_C|\gg L^2$ tends to zero if the ratio to $L^2$ tends to infinity. Section 4 gives a formulation with no multiplier cutoff of this kind.

## 1. A separation test using the whole forward orbit

For a marked point $x$ on one of the indicated cycles put
$$
   x_j=f^j(x),\quad D_j(x)=(f^j)'(x),\quad
   W_x=\sum_{j=0}^{p-1}|D_j(x)/x_j|^2 .
$$
The derivative is spatial, $D_0=1$, and $D_p(x)=\mu_C$. All the $x_j$ are nonzero. Let
$$
    E_x(\delta)=\left\{z:\sum_{j=0}^{p-1}
                   \frac{|f^j(z)-x_j|^2}{|x_j|^2}<\delta\right\}.
$$
These open sets for **all marked points at this period** are disjoint if $\delta$ is sufficiently small depending only on $\rho$. To see this suppose $E_x$ and $E_y$ meet at $z$ for different points. Write $z_j=f^j(z)$. For $\delta<1/100$ each of $x_j,y_j$ is within $2\sqrt\delta |z_j|$ of $z_j$. This gives
$$
        \sum_{j<p}\left|\frac{x_j-y_j}{x_j+y_j}\right|^2\le 8\delta .
$$
But $\prod_{j<p}(x_j+y_j)=1$ by factoring the difference of the two returns. Hence
$$
     |\mu_x\mu_y|
        =\left|\prod_{j<p}\left(1-\frac{(x_j-y_j)^2}{(x_j+y_j)^2}\right)\right|
        \le e^{8\delta},
$$
contradicting $|\mu_x\mu_y|\ge\rho^2$. The same proof works for distinct points fixed by $f^p$ of any exact periods so long as both multipliers **at time $p$** meet the bound.

## 2. How much area does the test admit?

The point is to prove for $0<\delta<1/100$ that
$$
                       m(E_x(\delta))\gtrsim \frac{\delta}{L W_x}.       \tag{2}
$$
There is no distortion assumption on the forward orbit. A round disk guaranteed to lie in the set may be substantially smaller. Use reciprocal coordinates
$$
    A_j=\frac{D_j(x)}{2x_j},\qquad
    w_j=\frac{D_j(x)}{z_j-x_j},\qquad
    w_{j+1}=\frac{w_j^2}{w_j+A_j}.
$$
In particular $z=x+1/w_0$, and the cost in the test is $4\sum_{j<p}|A_j/w_j|^2$. Put
$$
       W=\sum |A_j|^2=W_x/4,\qquad
       H^2=K L W/\delta
$$
for a large absolute $K$. Start with the annulus $H<|w_0|<2H$. Stop at the first time the sum of the squared ratios reaches $\delta/4$. At each time $j$ where the test is still running, its map $w_0\mapsto w_j$ on the surviving set is injective with Jacobian between $1/2$ and $2$. Indeed for $R_A(w)=w^2/(w+A)$,
$$
              R_A'(w)=1-\frac{A^2}{(w+A)^2}.
$$
The accumulated squared ratios control the logarithm of the Jacobian since all ratios so far have modulus below $1/20$. Injectivity of each step on $|A/w|<1/20$ follows from $R_A(w)=R_A(v)$ with $w\ne v$ implying $1+A/w+A/v=0$. The iterates used before stopping never take the value zero. This argument for the Jacobian is the reason for using the reciprocal coordinate.

At every test time, charge the capped cost $\min(\delta/4,|A_j/w_j|^2)$ to points still running, including those stopping at this time. The image of that running domain has measure at most $6H^2$. By the Jacobian bounds and integration of a radial decreasing function over a disk of that area, the total charge at time $j$ in starting area is at most
$$
                    C |A_j|^2\big(1+\log(H^2\delta/|A_j|^2)\big).
$$
With $t_j=|A_j|^2/W$, the inequality $\sum t_j\log(1/t_j)\le\log p$ gives a total at most $C W(1+\log(KL)+\log p)$. Each stopped point has paid at least $\delta/4$. For $K$ sufficiently large this leaves area at least $H^2$ in the starting annulus which never stopped. Inverting that part multiplies area by at least $(2H)^{-4}$. This proves (2). The proof applies to every finite noncritical orbit segment, including nonperiodic ones.

## 3. A telescope around the cycle

Fix $0<\delta<1/100$ small enough for §1. If $|x|\ge r>0$ then $E_x(\delta)$ lies in $r/2<|z|<C_B$. Disjointness and (2) give
$$
       \sum_{x:\ |x|\ge r}\frac1{|x|^2 W_x}
                   \le C_{\rho,B} L\log(C_B/r),                    \tag{3}
$$
where $0<r<1$ and the marked points are as in §1. In fact integrate $|z|^{-2}$ over the disjoint sets and use $|z|\le 2|x|$ there. For $\mu=\mu_C$ the exact shift of the squared derivative sum is
$$
     |2x|^2 W_{f(x)} = W_x+(|\mu|^2-1)|x|^{-2}.
$$
Take logarithms after division by $W_x$, and sum over a cycle. This yields
$$
   2\log|\mu|=\sum_{x\in C}\log\left(1+\frac{|\mu|^2-1}{|x|^2W_x}\right)
              \le (|\mu|^2-1)\sum_{x\in C}\frac1{|x|^2W_x}.        \tag{4}
$$

We can delete the cycles meeting $|x|<r$ at small cost. Assume $m_p>0$ and take $r=c_\rho m_p/p$ with $c_\rho$ sufficiently small. For each such cycle pick one of its points $x$ in the disk. The inverse of $f^p$ fixing $x$ continues univalently to $|z|<m_p$ because all finite critical values are outside. By Koebe distortion, its derivative has modulus at most $(1+O(r/m_p))/|\mu|<1$ on $|z|\le r$. These inverses are distinct, since otherwise two marked points in that convex disk would be fixed by the same strict contraction there. Their images of $|z|<m_p/2$ are disjoint by uniqueness of inverse germs. By distortion each is in $|z|<3r$ when restricted to $|z|<r$, but this alone would only bound the sum of the inverse squares by a constant. Instead use that each inverse omits zero. This gives $|\mu|^{-1}\le C |x|/m_p$ by quarter at $x$. Consequently on the **half disk** the inverse image lies in $|z|\le C r$ by growth, and it contains a disk of radius at least $c m_p/|\mu|$ by quarter. Thus
$$
             \sum_{C:\ \min_{x\in C}|x|<r}|\mu_C|^{-2}
                       \le C r^2/m_p^2 .
$$
Only the indicated repellers are summed here. Since $\log|\mu_C|\le C_B p$, their contribution to (1) is $O_{\rho,B}(1/p)$. Now apply (3)–(4) to the remaining cycles. This proves (1).

## 4. A uniform integrable bound with repetitions

Put
$$
    Z_p(c)=\frac1{p\log^2(ep)}
       \sum_{f^p(x)=x,\ |D_p(x)|>1}
                      \frac{\log|D_p(x)|}{|D_p(x)|^2}.
$$
There is $\tau>0$ depending on $B$ such that
$$
        \int_B\exp(\tau\sup_p Z_p)\,dm<\infty,\qquad
        \left\|\sup_{p\ge P}Z_p\right\|_{L^q(B,dm)}\to0
                      \quad(1\le q<\infty).                        \tag{5}
$$
In fact a cycle of period $d\mid p$ contributes $\log|\mu_C|\,|\mu_C|^{-2p/d}/\log^2(ep)$. For $|\mu_C|\ge\rho$, apply (1) at $d$ with the additional geometric factor $\rho^{-2(p/d-1)}$. [OrbitMinimum (1)](OrbitMinimum.md) gives $|\log m_d|\le C\log(ed)+Y(c)$ for every $d$ at once with $Y$ having a positive exponential moment. This simultaneous version follows by increasing $C$ and summing the probabilities over $d$. For $|c|>2$, $m_d=1$. The sum over the repetition counts is therefore at most $C_{\rho,B}(1+Y)$. Choose $\rho>1$ inside the common multiplier collar. For $1<|\mu_C|<\rho$ use the exponential moment of the count over all periods in [ReturnRadii §6](ReturnRadii.md#6-parameter-integration-weak-multipliers-and-convergence). This proves the first assertion. For the second, at almost every parameter there is escape or attraction by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). At each such parameter the sum over all $p$ and all repelling marked points of $|D_p|^{-2}$ is finite by [OrbitOrders (11)](OrbitOrders.md#4-the-pointwise-logarithm-from-escaping-disks).
Use $\log |D_p|\le C_B p$ and dominated convergence. In particular, at one exact period, even the entire range $|\mu|\ge \exp(\epsilon\log^2(ep))$ for any fixed $\epsilon>0$ has inverse square sum going to zero in all these means, uniformly over the tail.

The argument has two limitations. Disjointness in §1 compares only returns of the same length. Applying (5) to every period in a dyadic interval does not remove its length factor. Also the squared relative error test has logarithmic losses, so even for one period it leaves multipliers growing more slowly than the indicated threshold. A finite evaluation of the attracting area would in any case require further information.
