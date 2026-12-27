# A uniform formula for rotated products

Informal argument, December 27, 2026. Use $P_0(c)=c$, $P_{h+1}(c)=P_h(c)^2+c$, $D=2^h$, $h\ge1$. Let $\Psi$ be the parameter inverse on the exterior disk and $Z_c$ the dynamical inverse at infinity. Use $C(s)=s\Psi(1/s)$, $V(s)=\Psi'(1/s)$ and $E(s)=\sqrt{Z_{\Psi(1/s)}'(1/s)}$ as in [the coefficient calculation](HighRows.md). For $c\in M$, $|t|>1$ put
$$
 J_D(c,t)=\log\frac{\prod_{w^D=t}(c-\Psi(w))}{P_h(c)-Z_c(t)} .
$$
The logarithm is well defined, vanishing at infinity. All the $w$'s are exterior and $P_h(c)$ lies in the filled Julia set, so there is no zero or pole of the fraction. There is an exact recursion
$$
                J_{2D}(c,t^2)=J_D(c,t)+J_D(c,-t).                     \tag{1}
$$
Indeed the product splits and $Z_c(-t)=-Z_c(t)$, $Z_c(t^2)=Z_c(t)^2+c$.

Set $s=t^{-2}$ and $\eta=1-|s|$. For $D\eta\ge K\log D$ with sufficiently large absolute $K$ we have the uniform estimate
$$
 \boxed{\displaystyle
 J_D(c,t)=-\kappa_D t^{1-2D}\frac{V(s)E(s)}{C(s)-s c}
             \left(1+O\left(\frac{\log(2/\eta)}{D\eta}\right)\right)}
                      \qquad(c\in M) ,                              \tag{2}
$$
where $\kappa_D=\binom{2D}D/(4^D(2D-1))$. In particular the error in the product has an exactly known first order of vanishing at infinity for each $D$. Its leading profile in the parameter is a single Cauchy kernel. Ratios at $0$ and $-2$ cancel the dynamical derivative. There the only exact factors needed apart from the exterior samples are $-t$ and $-(t-1)^2/t$. The leading error still depends on those samples.

## Exact filtering

Let $F_m$ and $F_m^c$ be the parameter and dynamical Faber polynomials, normalized to the polynomial part of the $m$th power of each direct coordinate. Expanding the logarithms gives
$$
  -J_D(c,t)=\sum_{q\ge1}
       \frac{F_{Dq}(c)-F_q^c(P_h(c))}{q}\ t^{-q}.                     \tag{3}
$$
For example $\log((\Psi(w)-c)/w)$ has coefficients $-F_m(c)/m$ at $w^{-m}$ by the Laurent residue and integration by parts. Multiplication over the $D$ roots of $t$ retains only multiples of $D$. Both Faber polynomials evaluated at the indicated points have absolute value $O(\text{degree})$ with an absolute constant. For the first, $g(s)=1/(\Psi(1/s)-c)$ is normalized univalent on the disk with its only zero at zero. Koebe quarter gives $|g'/g|\le4/(1-|s|)$ when $|s|\ge1/2$. Use the logarithmic derivative of $g(s)/s$ and the coefficient estimate at radius $1-1/(m+1)$. The same reasoning holds on a dynamical fiber.

Write $q$ odd first. In the polynomial difference in (3) the coefficient of $c^m$, $m\ge0$, is precisely $A_{Dq,m}-A^+_{Dq,m}$ of the coefficient calculation. Indeed the terms with $u>0$ of the dynamical expansion of $\phi_c(z)^q$ at $z=P_h(c)$ are the dynamical Faber polynomial. All coefficients vanish for $q<2D-1$. At $q=2D-1+2j$, $0\le j<2D-1$, the difference has degree at most $j$. Summing (5) there with weights $c^m$ gives
$$
 \frac{F_{Dq}(c)-F_q^c(P_h(c))}{q}
     =-[v^j y^{D+j}]\,\frac{V(v)}{C(v)-v c}\sqrt{1-y}\,G(v,y).
                                                                         \tag{4}
$$
The leading coefficient in $c$ is $\kappa_{D+j}$. In particular for $j=0$ the difference is $p_D=4^{-D}\binom{2D}D$ exactly. Whenever $P_h(c)=0$ the odd dynamical Faber polynomial vanishes, so all these statements are then exact evaluations of $F_{Dq}$ on the centers.

The coefficient at even $q=2^k q'$ with $q'$ odd is $2^{-k}$ times the coefficient at $q'$ for $J_{2^kD}$ by (1). Thus the first possible even index is $2(4D-1)$. By the universal size estimates all omitted terms in (3), after division by $\kappa_D t^{1-2D}$, cost at most $O(D^{7/2}|s|^{2D-1})$ for $D\eta\ge1$.

## Uniformity up to the set

To apply the contour argument in (9) of the coefficient calculation replace $U_m(v)$ there by
$$
                   U_c(v)=\frac{V(v)}{C(v)-vc}.
$$
Indeed (4) shows that the normalized odd series agrees with the Taylor truncation of the new contour integral through degree $2D-2$. For all $c\in M$ the factor $1/(C(v)-vc)=g(v)/v$ has absolute value between $(1+|v|)^{-2}$ and $(1-|v|)^{-2}$. Its logarithmic derivative is $O(1/(1-|v|))$ by Koebe as above and a compact disk estimate. These are the only additional bounds needed for (9). This proves (2).

For more precision write $X_D(c,t)=-J_D(c,t)/(\kappa_D t^{1-2D})$. With $\mu_D$ as there, up to an arbitrarily high inverse power of $D$ after increasing $K$,
$$
 X_D(c,t)=\int_1^{1+c_0\eta}
   \frac{V(s/y)G(s/y,y)}{C(s/y)-(s/y)c}\,d\mu_D(y).                    \tag{5}
$$
There is also a uniform comparison of ratios. For $a,b\in M$ put $U(v)=(C(v)-v b)/(C(v)-v a)$. By the same logarithmic derivative bounds,
$$
        \frac{X_D(a,t)}{X_D(b,t)}
       =U(s/r_D)\left(1+O\left(\frac{\log(2/\eta)}{D^2\eta^2}\right)\right),
                   \qquad r_D=\frac{2D}{2D-3}.                        \tag{6}
$$
Indeed on the integration interval $U(s/y)$ is comparable in modulus to $U(s)$ and its first two derivatives in $y$ are bounded by $O(|U(s)|/\eta^k)$ for $k=1,2$. Center the linear term at $r_D$ and apply the moment cancellation from (8) there.
