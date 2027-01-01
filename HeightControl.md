# Holding the determinant and backward growth fixed

Informal argument, 1 January 2027. Use $dm=dA/\pi$, $a=m(M)$, $Y=\max_M\Im c$, $F=\Psi\circ W$, $W+1/W=z$, $|W|>1$, as in [BackwardFlow](BackwardFlow.md). The following simultaneous control concerns two observations in opposite time directions.

Among arbitrarily small real-symmetric univalent perturbations of the exterior map one can vary $a$ **in either direction**, while retaining

* the entire determinant in [FlowDeterminant (1)](FlowDeterminant.md), for every $T>0$,
* both exponential growth rates in [BackwardFlow (1)](BackwardFlow.md), for every $0<u\le1$,
* any fixed finite initial list $h_0,\ldots,h_N$ from [ChordalTime (8)](ChordalTime.md#4-taking-the-height-limit-first), the real endpoints and the leading cusp correction there,
* any chosen finite initial segment of the Laurent coefficients and hence any finite part of the quadratic moment constraints at infinity.

The last qualification is essential. The controls are generally incompatible with the **whole** critical recurrence. They test ways of replacing that recurrence by the observations listed here.

## 1. Admissible changes

Write $b=1/4$, $D=\mathbb C\setminus M$. Use $T(c)=c+R(c)$ for rational functions $R$ with real coefficients, poles strictly inside $M$, $R=O(c^{-L})$ at infinity with $L\ge2$, and zeros of order at least $r\ge3$ at $-2$ and $b$. We use finite-dimensional spaces of these functions and sufficiently small coefficients. The functions are Lipschitz on $\overline D$ by factoring pole differences, so $T$ is bi-Lipschitz there, preserving the sign of the imaginary part by comparison with conjugates. It is holomorphic and univalent on a neighborhood of this closed exterior, including infinity, after making the coefficients small. The resulting exterior map is $T\circ\Psi$ and the new compact set is the complement of $T(D)$.

The real rays have unchanged endpoints. The first $L-1$ negative Laurent coefficients are fixed and $L$ is free to be large. In particular $m_0=7/8$ is unchanged. The proofs of the positive kernel and determinant continue to apply, since the boundary measure ball bounds are preserved by a bi-Lipschitz change. The growth argument of BackwardFlow §4 applies with the new maximum height. Indeed an extension of $T\circ F$ through an open part of the cut would give an extension of $F$ by the local inverse of $T$. One can restrict to a small half-disk there since the inverse is defined on a neighborhood of the transformed boundary.

Let
$$
           J_j(R)=\int_{|x|>2}(\log (T\circ F)'(x))^j\,dx,
                              \qquad 1\le j\le N .
$$
As in [ChordalTime §5](ChordalTime.md#5-what-would-have-to-be-evaluated), the slice laws continue to hold. Only the local exterior inverse near each real point and the fixed endpoints are needed. Thus preserving these integrals suffices for the $h_j$. In each fixed finite-dimensional family they are smooth near zero by the same integrable bounds, and
$$
   J_j'(0)[R]=j\int_{|x|>2}
                      (\log F'(x))^{j-1}R'(F(x))\,dx .                \tag{1}
$$
Their differentials have full rank already on the smaller space $R(c)=S(1/c)P(1/c)$ where
$$
               S(u)=u^L(u+1/2)^r(u-4)^r
$$
and $P$ ranges over real polynomials, by ChordalTime §5. Fix correction directions $E_1,\ldots,E_N$ giving the identity response matrix. Empty lists are allowed.

The directional derivative of the normalized area is
$$
              \mathcal L(R)=-2\Re\int_D R'(c)\,dm(c).                \tag{2}
$$
For example truncate $D$ at a large circle and use the area Jacobian of $T$. The outer image encloses area differing from that of the circle by $O(R_0^{1-L})$ at radius $R_0$, tending to zero. The new area therefore equals $a+\mathcal L(R)-\int_D |R'|^2dm$ exactly.

## 2. A uniform direction at the top

Write $A=\{c\in\partial M:\Im c\ge Y-\eta\}$ with $0<\eta<Y/2$. We can find a fixed admissible direction $B$ with
$$
           J_j'(0)[B]=0,\qquad \Im B(c)\ge1\quad(c\in A).            \tag{3}
$$
To see this, in the $u=1/c$ plane the image of $A$ lies in a compact rectangle in the lower half-plane disjoint from $I=[-1/2,4]$ and its conjugate rectangle. In fact $|\Im u|\ge(Y-\eta)/4$ there. Choose an additional thin closed rectangle around $I$, disjoint from both. Approximate the functions $2i/S(u)$ on the lower rectangle, its reflected conjugate on the upper rectangle and zero on the middle rectangle, simultaneously by a polynomial. This is the polynomial case of Runge's theorem, since the complement is connected and the function is analytic on a neighborhood of the union. Symmetrize to obtain a real polynomial. By the Cauchy derivative estimate on $I$, the corresponding direction $S(1/c)P(1/c)$ has arbitrarily small responses in (1), while its imaginary part on $A$ is uniformly close to two. Subtract the fixed corrections times the respective responses to obtain (3).

## 3. An unbounded variation at the cusp

Put $w=c-b=x+iy$. In a sufficiently small neighborhood of $b$, exterior points satisfy $x>0$ and $|y|\le C x^{3/2}$. Indeed the fixed multiplier $1-2\sqrt{-w}$ with $\Re\sqrt{-w}\ge0$ has modulus at least one outside the main cardioid. This yields $|w|-x\le2|w|^2$ and hence the claim. Conversely for every sufficiently small $x>0$ the interval $|y|\le c_0 x^{3/2}$ lies in the exterior by [the real escape estimate](MarkedStability.md#a-real-cusp-supplies-a-lower-bound).

For $0<\delta\le\delta_0$ small take
$$
        R_\delta(c)=S_*(c)\frac{w^r}{(w+\delta)^{r+L}},
        \qquad S_*(c)=
             \left(\frac{b(c+2)}{c(b+2)}\right)^r .
$$
Both poles are in the interior and $S_*(b)=1$. The values on $A$ and all the responses in (1) are bounded uniformly in $\delta$. For the only issue in (1), near $F(2+)=b$ use $|R_\delta'(b+x)|\le C x^{-L-1}$ and
$$
           F(2+t)-b\sim(\pi\log4)^2/\log^2(1/t)
$$
from [the real cusp calculation](ChordalTime.md#4-taking-the-height-limit-first), with $\log F'(2+t)=O(\log(1/t))$. This gives an integrable power of a logarithm. Elsewhere uniform bounds follow directly from the rational expression and decay at infinity.

We claim $\mathcal L(R_\delta)$ is unbounded above. Integrate (2) in $\delta$ against $\delta^{L-5/2}\,d\delta$ from $\epsilon$ to $\delta_0$. This weight has finite total mass down to zero.
Off a fixed cusp neighborhood the result stays bounded. In the cusp the complete integral is
$$
       \int_0^\infty \delta^{L-5/2}
                         \frac{w^r}{(w+\delta)^{r+L}}\,d\delta
          = C_{r,L}w^{-3/2},\qquad
       C_{r,L}=\int_0^\infty\frac{t^{L-5/2}}{(1+t)^{r+L}}\,dt>0 .
$$
This follows by scaling on the positive ray and analyticity for $\Re w>0$. After multiplication by $S_*$ and differentiation in $c$, its real part is
$$
              -\tfrac32 C_{r,L} x^{-5/2}(1+o(1))
$$
uniformly in the cusp. On $\epsilon\le x\le x_0$ its negative integrates over the exterior to at least $c_1\log(x_0/\epsilon)$ for small fixed $x_0$, by the lower width bound.

For the truncation error on that range, the part $\delta\ge\delta_0$ has bounded derivative there. The contribution from $0<\delta<\epsilon$ has derivative $O(\epsilon^{L-3/2}x^{-L-1})$, with bounded integral using the upper width estimate. On $0<x<\epsilon$ use only the actual $\epsilon<\delta<\delta_0$ integral. Its derivative is $O(x^{r-1}\epsilon^{-r-3/2})$, again with bounded integral. All constants are independent of $\epsilon$. The averaged area response therefore tends to positive infinity. This proves the claim. Subtracting $\sum_j J_j'(0)[R_\delta] E_j$ gives directions $D_\delta$ with zero responses in (1), uniformly bounded values on $A$, and still unbounded positive area response.

## 4. Simultaneous exact constraints

Fix a large-response direction $D_\delta$ and use
$$
      R(\tau,s)=\tau D_\delta+s B+\sum_j \alpha_j(\tau,s) E_j .
$$
Choose $\alpha_j$ by the implicit function theorem to preserve $J_j$ exactly. They are $O_\delta((|\tau|+|s|)^2)$ since both initial directions have zero differentials. It remains to preserve the maximum height. For small perturbations this is
$$
                  \max_{c\in A}\Im(c+R(\tau,s)(c))
$$
by compactness and the fixed gap off $A$. Choose a constant $C$ exceeding $1+\sup_{\delta,c\in A}|D_\delta(c)|$. When $s=C|\tau|$ the height exceeds $Y$, and when $s=-C|\tau|$ it is below $Y$, by (3) and the quadratic error. Thus some $s$ between these values gives height $Y$. No assumption of a unique maximizing point has been made.

Choose $\delta$ so $\mathcal L(D_\delta)>C|\mathcal L(B)|+1$, and then take $\tau$ of either sign with sufficiently small nonzero magnitude. By (2) the change of area is
$$
            \tau\mathcal L(D_\delta)+s\mathcal L(B)+O_\delta(\tau^2).
$$
It has the sign of $\tau$. This proves the assertion for the entire list. A determination from the spectrum would need more than the determinant, the extreme growth rate and finite blocks of the special quadratic data.
