# A fixed target for the character polynomial in the slit coordinate

Informal argument, 1 January 2027. Use $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $d=2^n$, $N=n+1$. In [OrbitCharacter](OrbitCharacter.md) take $\ell=d$ and put $Y=Y_d$. This is one polynomial in the slit variable, of degree $d$ over $\mathbb Q[\pi^2]$.

Let $J$ take the exterior of the closed main cardioid $\overline U$ conformally onto the exterior of the interval $I=[x_*-\pi^2/4,x_*]$, with inverse $F$. In [cardioid coordinates](CardioidPeriod.md),
$$
 \begin{aligned}
    b&=1/4,\qquad x_*=b+\pi^2/12,\qquad p(u)=b-1/(4u^2),\\
    J(p(u))&=X(u)=x_*-\pi^2/(4\sin^2\pi u),\qquad |\Re u|<1/2 .
 \end{aligned}
$$
Here $u$ and $-u$ give the same point. These formulas include infinity by continuation, and the conformal statement follows by reflecting [the upper map](ComponentProjection.md#5-two-explicit-maps). Use polynomial part at infinity and define
$$
                   T=[F Y]_+,\qquad R=T/Y .
$$
Thus $T$ uses only the Laurent expansion of the fixed inverse slit map and the coefficients of $Y$.

**Claim.** At the single prescribed target $1$ the area is
$$
 \boxed{\displaystyle
 a=\lim_{n\to\infty}
     \sum_{Y(X)=1}\overline{T(X)}
                \left(\frac{T'(X)}{Y'(X)}-T(X)\right).}              \tag{1}
$$
Every root in this sum is simple for large $n$. The [two holomorphic traces](CharacterTraces.md) remove both root finding and explicit conjugation. The [shorter formula](CuspCharacter.md) uses coefficients of the original principal part. The point of (1) is to use the actual unscaled character and locate the main cardioid contribution.

## 1. The size of the translated terms

Use the notation of [OrbitCharacter §1](OrbitCharacter.md#1-selecting-one-translate-difference), and put
$$
     b_n=P_n(b),\quad L_n=P_n'(b),\quad
     \gamma=-L_n/(2d^2),\quad A=2H(d).
$$
Writing $q_n=1/2-b_n$ gives $q_{n+1}=q_n-q_n^2$ and $q_n\le1/(n+4)$. From $L_{n+1}=(1-2q_n)L_n+1$ induction gives $N/3\le L_n\le N$.

For $|\delta|\le1/(4N^2)$ the differences $E_j=P_j(b+\delta)-P_j(b)$ satisfy $|E_{j+1}|\le|E_j|+|E_j|^2+|\delta|$. Thus $|E_j|\le2(j+1)|\delta|$ through index $n$ by induction. Cauchy's coefficient estimate and a geometric sum now give
$$
          H(t)=-\frac{L_n}{4t^2}+O(N^3/|t|^4)
                                 \qquad(|t|\ge2N).
$$
In the closed strip $|\Re u|\le1/2$, each $k\ne0$ has $p(u+k)\in\overline U$. Indeed after a possible negation $\Re(u+k)\ge1/2$, so the associated multiplier $1-1/(u+k)$ has modulus at most one. Thus $|H(u+k)|\le3$ there. Use the tail estimate for $|k|>3N$ to get $\sum_{k\ne0}|H(u+k)|=O(N)$, uniformly in the strip.

In (1) of OrbitCharacter the terms other than $k=0,-d$ always have one argument of modulus at least $d/2$. Bound this factor by $O(N/d^2)$ and sum the other. Hence
$$
   \begin{aligned}
    Y(X(u))&=H(u)\big(H(u+d)+H(u-d)\big)+O(N^2/d^2),\\
    H(u+d)+H(u-d)&=\gamma(1+O(N^2/d^2))\qquad(|u|\le2N).
   \end{aligned}                                                    \tag{2}
$$
In the second line the linear terms in the expansion in $u/d$ cancel. For $|u|>2N$ the whole first line is $O(N^2/d^2)$ by the tail bound and $\Re(u\pm d)$ large in modulus. Also $A=\gamma(1+O(N^2/d^2))$ and $A$ is the leading coefficient of $Y$, since $X(u)=p(u)+O(u^2)$ at zero.

## 2. Roots on a moving annulus

Write $\Psi$ for the exterior map of the unit circle onto the exterior of $M$, normalized by $\Psi(w)=w+O(1)$ at infinity. For $Q=Y\circ J$ we get
$$
 \begin{aligned}
   |Q(c)|&\lesssim N^2/d^2 &&(c\in M\setminus U),\\
   |Q(\Psi(w))-\gamma w^d|&\lesssim (N^2/d^2)(1+|\gamma w^d|)
                                                &&(|w|>1).
 \end{aligned}                                                       \tag{3}
$$
For the first assertion take (2) with $P_n$ bounded on $M$, including the boundary traces. For the second, $|P_n(\Psi(w))-w^d|\le3$ in the exterior, for $n\ge1$. Indeed the difference vanishes at infinity by the [Faber expansion](ChordalHeat.md). On circles tending down to one, all cluster points of $\Psi(w)$ lie in $M$, so the limiting upper bound follows from $|P_n|\le2$ there. Apply the maximum principle, then (2). Where $|u|>2N$, also $P_n(p(u))$ is bounded by the tail estimate, hence $|w|^d$ is bounded. This proves (3) without any boundary continuity assumption on $\Psi$.

Fix $0<v_0\le |v|\le v_1<\infty$. Since $J$ has the entire slit as boundary image, (3) implies that for large $n$ all solutions of $Y(X)=v$ correspond to points $c=F(X)$ outside $M$ with
$$
                     v_0/2\le |\gamma||w|^d\le 2v_1.
$$
On this region take the logarithmic variable
$$
    \xi=d\log w+\log|\gamma|,\qquad
    c(\xi)=\Psi(\exp((\xi-\log|\gamma|)/d)),\qquad X(\xi)=J(c(\xi)).
$$
On any fixed bounded interval of real parts and all imaginary parts, (3) and Cauchy's estimate on a slightly wider interval give
$$
           Y(X(\xi))=-e^\xi+O(N^2/d^2),\qquad
           \frac{dY(X(\xi))}{d\xi}=-e^\xi+O(N^2/d^2).              \tag{4}
$$
The period is $2\pi i d$. Thus all the roots are simple. The functions $c(\xi)$ and $c'(\xi)$ are uniformly bounded here, again using Cauchy's estimate.

## 3. Integrability at the poles

In $E=\mathbb C\setminus\overline U$ set $L(c)=v/(v-Q(c))$. For any fixed nonnegative integer $m$,
$$
        \int_E(1+|c|^m)|L(c)-\mathbf1_M(c)|\,dm(c)=o(1)              \tag{5}
$$
uniformly in the target annulus. On $M\setminus U$ convergence is uniform by (3). At each exterior point $L\to0$ uniformly in $v$. Away from the band $v_0/2\le |\gamma||w|^d\le2v_1$, the denominator estimate (3) gives a uniform bound, with integrable weighted decay at infinity for all sufficiently large $n$ since $|w|\gtrsim |c|$ there and $|\gamma|^{-1}=O(d^2)$. Apply dominated convergence with the band removed.

On the band, cover the $\xi$ cylinder by disks of small fixed radius, with doubled disks of bounded overlap inside a fixed enlargement in real parts. On each small disk $Y(X(\xi))$ is injective with derivative bounded above and bounded away from zero. Indeed by (4) and a uniform second derivative bound, the first derivative differs from its central value by at most half the modulus of that value. Integrate on a segment to get the lower Lipschitz bound.

Change variables on each disk to $Y(X(\xi))$, whose range is bounded. Local integrability of $1/|z-v|$ gives a uniform bound for $\int_{\rm disk}|L(c(\xi))|\,dA(\xi)$. The submean inequality for $|c'|^2$ now yields
$$
       \int_{\rm disk}|L(c(\xi))||c'(\xi)|^2\,dA(\xi)
                \lesssim\int_{\rm doubled\ disk}|c'(\xi)|^2\,dA(\xi).
$$
Summing gives at most a constant times the physical area of the enlarged band, since $c$ is injective modulo the period. The band lies in exterior neighborhoods shrinking to $M$, because $\log(1/|\gamma|)/d\to0$. Its area tends to zero by continuity from above. The weights there are bounded. This proves (5).

## 4. The boundary contribution

For any fixed polynomial $f$ in $c,\bar c$, Cauchy–Green on $E$, excluding the simple poles of $L$, gives for large $n$
$$
  \sum_{Y(X)=v}\frac{vF'(X)}{Y'(X)} f(F(X))
      =\int_E L(c)\bar\partial f(c)\,dm(c)
             +\frac1{2\pi i}\oint_{\partial U} L(c)f(c)\,dc.        \tag{6}
$$
Here $f(z)$ abbreviates $f(z,\bar z)$ and the displayed boundary is counterclockwise. Around each pole the deleted circle runs clockwise and the residue of $L$ is $-v F'(X)/Y'(X)$. The outer boundary vanishes in the limit by degree. One may excise a small disk around $b$ first and pass to the limit using bounded continuous traces and finite arclength. Away from the cusp the chart has smooth boundary values from the exterior.

The first term tends to $\int_{M\setminus\overline U}\bar\partial f\,dm$ by (5). Since $L\to1$ uniformly on $\partial U$, the second tends to $\int_U\bar\partial f\,dm$. At $f=\bar c$ this supplies the full $3/8$ from the main cardioid, obtained by integrating $|(1-\lambda)/2|^2$ over the unit multiplier disk with normalized area.

## 5. Replacing the inverse map

The inverse $F$ has bounded one-sided values on $I$ and is bounded at the two endpoints, by its strip formula. Since $FY-T$ vanishes at infinity it is the Cauchy integral of the jump of $FY$ along the slit, up to orientation. Shrink a contour to $I$ and use $\sup_I|Y|=O(N^2/d^2)$ from (3) to get
$$
    |F(X)Y(X)-T(X)|\lesssim
       (N^2/d^2)(1+\log^+(1/\operatorname{dist}(X,I))).
$$
For $x\in I$ the disk function $\zeta\mapsto1/(J(\Psi(1/\zeta))-x)$ is normalized univalent. The growth theorem gives
$$
      \operatorname{dist}(J(\Psi(w)),I)\ge (|w|-1)^2/|w|.
$$
On the fixed real intervals of (4) this is $\gtrsim(\log d/d)^2$. Divide by $Y$ using (4), then use Cauchy's estimate once more. We obtain
$$
      R(X(\xi))=c(\xi)+O(N^3/d^2),\qquad
      \frac{dR(X(\xi))}{d\xi}=c'(\xi)+O(N^3/d^2).
$$
In (6) write $F'/Y'$ as the ratio of derivatives with respect to $\xi$. As $d$ errors of size $O_f(N^3/d^2)$ sum to $o(1)$, we have uniformly
$$
       \lim_{n\to\infty}\sum_{Y(X)=v}\frac{v R'(X)}{Y'(X)}f(R(X))
                     =\int_M\bar\partial f(c)\,dm(c).               \tag{7}
$$
At $v=1$, $f=\bar c$ this proves (1). Taking $f=c^j\bar c^{k+1}/(k+1)$ recovers all mixed area moments. The Laurent coefficients of $F$ needed in $T$ lie in $\mathbb Q[\pi^2]$ by triangular inversion at infinity using $X(u)=p(u)+O(u^2)$.

There is also a derivative-free form. Continue the simple roots along $v=e^s$, $0\le s\le\log 2$. The derivative of the sum of $|R|^2$ is twice the real part of the sum in (7) for $f=\bar c$. Hence
$$
  a=\lim_{n\to\infty}
      \frac{\frac14\sum_{Y(X)=2}|T(X)|^2-\sum_{Y(X)=1}|T(X)|^2}{2\log 2}.
$$
The uniform convergence justifies the integration. The target for $Y$ is fixed, while the corresponding size of $P_n$ grows like $1/|\gamma|$. No statement here substitutes a fixed target for the unscaled critical orbit itself.
