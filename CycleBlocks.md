# Every derivative block on a continued cycle

Informal proof for review, 30 December 2026. Let $H$ be an attracting component of exact period $p$ with center $b$, inverse multiplier chart $g_H$ and $s_H=|g_H'(0)|$. Write $a_H=m(H)$ with $dm=dA/\pi$. Put $f_c(z)=z^2+c$, $z_j=f_c^j(0)$ and $D_j=\prod_{k=1}^j2z_k$. Use [OrbitMinimum (1) and (2)](OrbitMinimum.md) with $Y(c)$ for the orbit bound and $Y_b$ for the center bound. In particular for some $\beta>0$,
$$
 \int_{|c|\le4}e^{\beta Y(c)}\,dm(c)+\sum_H a_H e^{\beta Y_b}<\infty .
$$
Extend $Y$ by zero on $2<|c|\le4$. Set $L_H=\log(2p)+Y_b$.

There are absolute $R>1,C>0$ with the following property. Continue the attracting cycle on the [common multiplier sheets](MultiplierSheets.md) to $|\lambda|<R$, $c=g_H(\lambda)$. Allow any starting phase $y$ and continuation around $1$, including all limiting markings at $1$. Then
$$
 \boxed{\displaystyle
       |\lambda|\,e^{-C L_H}\le |(f_c^j)'(y)|\le e^{C L_H}
                             \qquad (0\le j\le p).}                  \tag{1}
$$
The derivative is in the dynamical variable. Thus the upper bound for a block is a polynomial in $p$ times a factor with a positive area-weighted moment. A bound of this kind on the whole cycle alone follows from its multiplier. Individual subproducts are the issue. We also record in §5 the corresponding estimates directly on the attracting components. See [the application to the time variable](ClockRadial.md).
## 1. Normalizations and small marks

The center derivative formula and [Cubic](Cubic.md) give
$$
 \begin{aligned}
    s_H^{-1}
    &=2 |D_{p-1}(b)|^2
             \left|\sum_{i=0}^{p-1}1/D_i(b)\right|
       \le C p^4 |D_{p-1}(b)|^2\le e^{C L_H}.
 \end{aligned}                                                     \tag{2}
$$
Here and below $C$ can increase by absolute factors. For $1\le j<p$, $|D_j(b)|\ge (j+1)^{-3}$ and $|D_{j-1}(b)|\le p^C|D_{p-1}(b)|$ by [FirstEntry (2)](FirstEntry.md). All nonzero marked points of the cycle at zero multiplier consequently have modulus at least $e^{-C L_H}$.

Fix $\epsilon>0$ sufficiently small that the lifts, the common growth estimates and the regularity of the multiplier charts hold on $|\lambda|<1+6\epsilon<2$. We can take
$$
         |g_H'(\lambda)|\asymp s_H |1-\lambda|^{e_H},
            \qquad e_H\in\{0,1\},\quad |\lambda|\le1+5\epsilon.
                                                                    \tag{3}
$$
Indeed the normal-family argument of [WeakCycles (2)](WeakCycles.md) works on any smaller closed disk of continuation. There is no derivative zero off $1$ there. At $1$ the order of the map is at most two by univalence on the unit disk.

On the annulus
$$
        \mathcal A=\{1+\epsilon<|\lambda|<1+4\epsilon\}
$$
we have, for every marking, $|y|\ge e^{-C L_H}$. For the proof, every marking here belongs to the cycle obtained by lifting from the attracting disk. Continuation around $1$ permutes the points of that cycle. Indeed returning to the base with $|\lambda|<1$ gives an attracting cycle of the same parameter, which is unique.

In $|\lambda|<1$ each phase is a nonvanishing holomorphic function except the one passing through zero at $\lambda=0$. Divide just this phase by $\lambda$, obtaining value $1/(2D_{p-1}(b))$ there by the multiplier product. The resulting functions are bounded by two, by Schwarz for the divided one. Harnack on the logarithms of four divided by their moduli gives the required lower bound at $-1/2$. All marked points have modulus below three on the continuation region by the [elementary marked-cycle bound](MultiplierSheets.md#from-this-input-to-extended-inverse-multipliers). Apply Harnack again along a chain of bounded length avoiding $0,1$ by a fixed distance from $-1/2$ to any point of $\mathcal A$. This proves the assertion for all phases at once.

## 2. Parameters with no shorter attraction

Fix a multiplier in $\mathcal A$. At $c=g_H(\lambda)$ suppose first that there is no attracting cycle of period at most $p$. Put
$$
       r=\min(1,|z_1|,\ldots,|z_p|,\min_{0\le i<p}|f_c^i(y)|).
$$
At almost every such parameter $\log(1/r)\le C(L_H+Y(c))$ by §1 and OrbitMinimum. This part of the argument only needs a rough version of [ExteriorDisk (6)–(7)](ExteriorDisk.md). For $1\le j\le p$ we have
$$
 \frac1{(f_c^j)'(y)}
       =\sum_{i=0}^{j-1}\frac1{2D_{j-i-1}}
             \sum_{f_c^i(x)=0}
                  \frac{((f_c^i)'(x))^{-2}}{y-x}.                   \tag{4}
$$
This is the partial fraction expansion at the simple precritical points, since zero does not return through time $p$.

For each $i$, all inverse branches over $B(0,r/2)$ exist. Their images are disjoint, avoid $y$ and lie in $|z|<6$ by escape. By quarter they contain the disks of radii $r/(8|(f_c^i)'(x)|)$ about the corresponding preimages. With mass $|(f_c^i)'(x)|^{-2}$ at each such point, the mass of $B(y,u)$ is therefore at most $C\min(u^2,1)/r^2$, using the packing inside $B(y,2u)$ for the first bound. Integrating against $du/u^2$ gives an absolute inner sum at most $C/r^2$. By Cubic the whole expression (4) is at most $Cp^4/r^2$ in modulus. This applies at every starting phase. Applying it to the complementary block gives
$$
                 \log^+ |(f_c^j)'(y)|\le C(L_H+Y(c)).
                                                                    \tag{5}
$$

## 3. When the critical orbit is attracted elsewhere

Suppose now $c$ has an attracting cycle of least period $q\le p$ with multiplier $\mu$. Write $Z(c)=-\log(1-|\mu|)$ on the attracting locus and zero elsewhere. Then for $0<\gamma<1$,
$$
         \int_{|c|\le4} e^{\gamma Z(c)}\,dm(c)<\infty,
$$
by the uniform chart derivative bound $|g'_V|^2\le C a_V$ on the disk for each attracting component $V$. We claim
$$
        \operatorname{dist}(z_i,J_c)
            \ge \exp[-C(\log(2q)+Y(c)+Z(c))]\qquad (i\ge0)          \tag{6}
$$
for almost every such $c$, where $J_c$ is the dynamical Julia set. The exceptional centers may be omitted.

In the immediate basin $U_0$ containing zero take the chart carrying the attracting point to the disk origin. The [return has degree two](SignedCount.md#1-the-coefficients-at-the-moving-poles) and takes the form
$$
         B(w)=e^{i\varphi}w\frac{w-u}{1-\bar u w},\qquad |u|=|\mu|.
$$
The critical point has coordinate $u/(1+\sqrt{1-|u|^2})$. By Schwarz, the coordinates of all $z_{kq}$ have absolute value at most $|\mu|$. Thus the hyperbolic distance of every $z_{kq}$ from zero in $U_0$ is at most $C(1+Z(c))$. By Schwarz–Pick the same bound holds between $z_{kq+i}$ and $z_i$ in $U_i=f_c^i(U_0)$.

Write $\rho_i$ for the conformal radius at $z_i$ in $U_i$. Koebe growth in the chart centered at zero applied to $z_q$ gives $\rho_0\ge |z_q| e^{-C(1+Z(c))}$. In fact pseudohyperbolic distance of $z_q$ from zero is at most $2|\mu|/(1+|\mu|^2)$. Between phases zero and one the proper quadratic map is squaring up to a rotation in charts centered at $0,c$. It follows by comparing quadratic coefficients that $\rho_1=\rho_0^2$ even for $q=1$. The other maps in one circuit are conformal, giving
$$
             \rho_i=|D_{i-1}(c)|\rho_0^2\ge i^{-3}\rho_0^2
                           \qquad(1\le i\le q)
$$
by Cubic, since $i-1<q$. The conformal radius changes by at most a factor $e^{C(1+Z(c))}$ within the indicated hyperbolic distance by distortion. Use quarter at each mark and the OrbitMinimum bound on $|z_q|$ to conclude (6).

Our continued cycle is repelling on $\mathcal A$. Thus it lies in $J_c$. Any disk about a phase with radius half the right side of (6) avoids **all** finite critical values of **every** iterate. The inverse of any block exists on this disk, is bounded by escape and has derivative bounded by Cauchy. Again taking the complementary block proves
$$
          \log^+ |(f_c^j)'(y)|\le C(L_H+Y(c)+Z(c)).                 \tag{7}
$$

## 4. Removing the exceptional factors in the parameter

Fix any $\lambda_0$ of modulus $1+2\epsilon$ and a disk about it of small fixed radius $d$ contained in $\mathcal A$. On that disk take each marked phase analytically. By (3) and $|g_H''|\le C s_H$ on the annulus from Cauchy and the chart growth estimate, we may take $d$ independent of $H,\lambda_0$ with $g_H$ univalent on the disk. Indeed take the derivative variation smaller than half the derivative modulus at the center and integrate on segments. With $\beta'>0$ sufficiently small the average of $\exp(\beta'(Y+Z))\circ g_H$ on that disk is at most $C/s_H^2$ by change of variables and Cauchy–Schwarz. Jensen and (2) bound the average of $(Y+Z)\circ g_H$ by $C L_H$.

Submean applied to the logarithm of the modulus of each product now gives the upper bound in (1) at $\lambda_0$ by (5) and (7). For a fixed length take the maximum over the $p$ starting points. This maximum of log moduli is single-valued and subharmonic on the punctured disk. It is bounded above near $1$ by the crude $p\log 6$ since each point is bounded, so extends subharmonically there. The maximum principle proves the upper bound throughout the disk with $R=1+2\epsilon$. Taking the complementary block proves the other inequality.

## 5. Two consequences inside

First, along the actual critical orbit on any attracting component of period $q$, (6) and Cauchy bound **all** forward derivative blocks. The disk of half that radius about $z_i$ is in the immediate basin, where all iterates are bounded by two. Thus
$$
 \sup_{i,j\ge0}\log^+|(f_c^j)'(z_i)|
               \le C(\log(2q)+Y(c)+Z(c)).
$$
The conformal-radius argument of §3 gives the same estimate if $z_i$ is replaced by any attracting periodic point. The difference between these statements and (1) is the elimination of $Y(c),Z(c)$ and extension past neutral cycles in (1).

Second, on $|\lambda|<1$, write $y_0=\lim_{k\to\infty}z_{kp+1}$ and $y_i=f_c^i(y_0)$. This fixes the marking with $y_{p-1}=0$ at the center. For
$$
             E_i(\lambda)=\prod_{0\le j<i}2y_j,\qquad 0\le i<p
$$
we have the improvement
$$
         e^{-C L_H}\le |E_i(\lambda)|\le e^{C L_H}.                 \tag{8}
$$
Indeed none vanishes even at the center. Apply (1) on circles approaching the unit circle and use the maximum principle for the inverse. For other markings or after continuation across $1$ it is convenient to use $\lambda/E_i$ directly as a complementary product. This avoids any division by marks which might vanish when a branch returns to zero multiplier.

## 6. No phase is too close to constant

Let $y_i$ be any of the $p$ phases, viewed as a function of $\lambda$ on the initial disk. We have
$$
          \max_{|\lambda|\le1/4}|y_i(\lambda)-y_i(0)|
                  \ \ge\ e^{-C L_H}.                               \tag{9}
$$
There are two cases.

If continuation around $1$ changes this phase at $0$, the two center values are separated by at least $e^{-C L_H}$. At the center the immediate basin containing zero has conformal radius $1/|D_{p-1}(b)|$ by comparison of quadratic terms in the return. The other immediate basins have radii at the phases given by the square of this radius times $|D_j(b)|$, $j<p-1$, by the degree-two step and the intervening conformal steps. These radii are all at least $e^{-C L_H}$ by Cubic. The basins are disjoint, so apply quarter.

Follow a fixed loop from zero generating the fundamental group of the punctured multiplier disk. On finitely many overlapping disks along the loop, each continued branch has modulus at most three. If the left side of (9) is $x$, then the change at the end of the loop is at most $C x^\alpha$ for an absolute $\alpha>0$. Indeed use equal small disks whose fourfold enlargements stay in the punctured region. Move the center by at most one radius at each step, using the three-circles inequality at the single, double and quadruple radii for the branch minus its **initial** center value. This proves (9) in the first case.

Otherwise $y_i$ is single-valued on the punctured disk and extends holomorphically through $1$ by boundedness. All its forward phases do too. We claim they remain distinct at $1$. If the least period dropped to $d<p$ there, put $F=f_c^d$, $k=p/d$ and $\nu=F'(y_i)$ at the limiting point. We have $\nu^k=1$ and $\nu\ne1$. Indeed the polynomial quotient $(F^k(z)-z)/(F(z)-z)$ vanishes on the moving exact period $p$ point, whereas at a fixed point with $\nu=1$ the quotient equals $k$. For $\nu\ne1$ the second derivative of $F^k$ at the point vanishes by the chain rule and the geometric sum. But the secant of $f_c^p$ between $y_i$ and $y_{i+d}$ is one on the punctured disk. Since the difference of the points is $O(|\lambda-1|)$ and the second derivative at the limit is zero, that secant is $\lambda+O(|\lambda-1|^2)$. This is a contradiction.

At these distinct points of multiplier one the parameter derivative of $f_c^p$ holding its input fixed is nonzero. To check this, start at the given point $x$, set $x_j=f_c^j(x)$ and $e_j=(f_c^j)'(x)$. The derivative in question is $\sum_{j=0}^{p-1}1/e_j$ since $e_0=e_p=1$. If it vanished, then
$$
         V(z)=\sum_{j=0}^{p-1}\frac1{e_j(z-x_j)}
$$
would satisfy $\mathcal P V=V$ for $\mathcal P V(w)=\sum_{f_c(z)=w} V(z)/(2z)^2$, by the simple-pole formula in [OrbitPhase §2](OrbitPhase.md#2-a-series-that-removes-the-attracting-cycle). Integrating $|V|$ on the disk of radius eight would bound its integral by the one on the disk of radius four. This contradicts its nonzero residue at $x$.

Differentiating the cycle equation at $1$ now gives $g_H'(1)=0$, since the terms involving the moving point cancel. Differentiating the multiplier equation gives
$$
             1=(f_{g_H(1)}^p)''(y_i(1)) y_i'(1).
$$
The second derivative has modulus at most $e^{C L_H}$ by (1). Indeed the second derivative of the iterate is the sum of $p$ terms each twice a squared initial block times a final block. Cauchy's estimate on a small circle about $1$ and three circles between radii $1/4$, $(1+R)/2$ and $R$ about zero give (9).

### Application to ordinary parameter derivatives

Write $P_n=f_c^n(c)$ and $n=mp+\ell$, $0\le\ell<p$. For $m\ge C_0 L_H$ with $C_0$ a sufficiently large absolute constant we obtain
$$
              \int_H \left|\log|P_n'(c)|\right|\,dm(c)
                           \le C a_H L_H .                          \tag{10}
$$
For the proof, $P_n(g_H(\lambda))-y_\ell(\lambda)$ vanishes to order at least $m+1$ at zero. Indeed $c-y_0$ vanishes at zero and each full block contributes the factor $z+z'$ at the phase where both points specialize to zero, by $f_c(z)-f_c(z')=(z-z')(z+z')$. All points in this comparison are bounded by two, so the difference on $|\lambda|\le1/4$ is at most $4\cdot4^{-m-1}$. Thus (9) gives a point of this smaller disk at which the derivative of $P_n\circ g_H$ has modulus at least $e^{-C L_H}$, by integration along a radius.

For $U=P_n\circ g_H$ the Cauchy bound $|U'(\lambda)|\le4/(1-|\lambda|)$ controls the disk integral of $\log^+|U'|$ by an absolute constant. Precompose the function $U'$ with a disk automorphism taking zero to the point just found. Both Jacobians are bounded by absolute constants. By submean the new integral of $\log|U'|$ under this substitution is at least $-C L_H$, proving the absolute logarithm bound for $U'$. The same bound for $g_H'$ follows by (2) and (3). Change variables using $|g_H'|^2\le C a_H$ to conclude (10). The argument also applies to the derivative in $c$ of $y_\ell(\lambda(c))$ without the lower bound on $m$.

Consequently all components with $\lfloor n/p\rfloor\ge C_0 L_H$ together contribute $O(\log(2n))$ to the absolute log integral. This removes their contribution after division by $n$. The estimate does not address a possible loss on the other components or just outside $M$ for the ordinary parameter derivative. It does not give a finite expression for the total area.

## 7. Uniformity when extra roots are prescribed

Use the maximum coefficient norm on polynomials. Take $A,B$ of degree at most $d\ge0$ with $B(0)=0$ and $\max(\|A\|,\|B\|)=1$. Put $F_n=A P_n+B$. Uniformly over such choices,
$$
 \boxed{\displaystyle
       \int_H\left|\log |F_n'(c)|\right|\,dm(c)\le C(d+1)L_H a_H
         \quad\text{if}\quad
                  \lfloor n/p\rfloor\ge C_0 (d+1)L_H.}             \tag{11}
$$
Thus for fixed $d$ these components together cost only $O_d(\log(2n))$. This includes the ordinary derivative and $(cP_n)'$, and more generally $(\prod_{j=1}^d(c-w_j)P_n)'$ after accounting for the constant normalization. The roots may repeat. No exception in their locations is necessary for this part of the integral.

### Two markings of a common parameter

We detail the extra uniformity at $1$. Set $g=g_H$, $s=s_H$. For $y=y_i$ on the initial sheet put $U=(A\circ g)y+B\circ g$ and
$$
                   x=\max_{|\lambda|\le1/4}|U(\lambda)-U(0)|.
$$
The uniform bound for $|U|$ on all the lifted disks in §6 is $C^{d+1}$. The fixed-chain argument used there shows that the oscillation relative to $U(0)$ on the returned sheet in a small fixed disk around zero is at most $C^{d+1}x^\alpha$ for some absolute $\alpha>0$. In the single-valued case the same estimate holds on a fixed small disk around $1$ by three circles.

We claim that in either situation there is a circle of parameters with bounded center and radius $r\ge e^{-C L_H}$ along which two lifted values of $y$ differ by at least $e^{-C L_H}$ and both satisfy the preceding estimate for $U-U(0)$.

* In the case of nontrivial monodromy use the initial and returned markings near zero. They differ at zero by at least $e^{-C L_H}$ by §6. Their derivatives are bounded on a fixed smaller disk by Cauchy, so the separation persists on a disk of radius $e^{-C' L_H}$. The image under $g$ contains a disk of radius $s e^{-C' L_H}/4$ by quarter. Use (2) and take a smaller concentric circle.
* In the single-valued case $g'(1)=0$ and the zero is simple by (3). There is a local coordinate $v$ centered at $1$ with $g(\lambda)=g(1)+s v^2$, in which the inverse $\lambda=\lambda(v)$ exists on a fixed disk and has derivative at zero bounded above and away from zero. Indeed $(g(\lambda)-g(1))/(s(\lambda-1)^2)$ is bounded on a fixed disk, with modulus bounded below at $1$ by (3). On a smaller disk take its square root and multiply by $\lambda-1$. Cauchy bounds give univalence on a fixed smaller disk by comparison with the derivative at $1$, and quarter gives the stated uniform domain. Now $Y(v)=y(\lambda(v))$ is bounded and $|Y'(0)|\ge e^{-C L_H}$ by §6. On $|v|=e^{-C' L_H}$ with $C'$ large enough, Taylor's estimate gives $|Y(v)-Y(-v)|\ge e^{-C'' L_H}$. These two values lie over the same parameter, ranging over the circle of radius $s e^{-2C' L_H}$ around $g(1)$.

### Recovering the polynomial bounds

Subtract the two values of $U$ over the common circle. The $B$ terms cancel, so $\max |A|$ on it is at most $e^{C(d+1)L_H}x^\alpha$. By Cauchy on this circle and binomial translation this is also a bound, increasing $C$, on $\|A\|$. Here the cost of degree $d$ is at most $(C/\min(1,r))^{d+1}$. Use either marking to get the same bound for $B-U(0)$ and then for $\|B\|$ since the constant coefficient of $B$ vanishes. The normalization therefore forces
$$
                         x\ge e^{-C(d+1)L_H}.
$$
This proof permits $A$ to vanish at the cusp and even to be identically zero. Replace the comparison function $y_\ell$ in §6 by $U$ with $i=\ell$. The error for $F_n\circ g$ on $|\lambda|\le1/4$ is now at most $C^{d+1}4^{-m-1}$, and the disk bound is $C^{d+1}$. The argument for (10) with these constants gives (11).

## 8. Whole returns on the critical orbit

For $0<|\lambda|<1$ on $H$, $Z=-\log(1-|\lambda|)$, the following bound is uniform over **all** lengths:
$$
 \left|\log\left|\frac{D_j(c)}{D_i(c)}\right|
     -\left(\left\lfloor\frac{j}{p}\right\rfloor
           -\left\lfloor\frac{i}{p}\right\rfloor\right)\log|\lambda|
           \right|\le C(L_H+Z)\qquad(0\le i\le j).                \tag{12}
$$
Use the [inverse linearization charts](SignedCount.md#1-the-coefficients-at-the-moving-poles) $\psi_1,\ldots,\psi_p$ with $\psi_1(\lambda)=c$, $f_c^p(\psi_1(w))=\psi_1(\lambda w)$ and $\psi_{k+1}=f_c^k\circ\psi_1$ for $0\le k<p$. The charts are univalent in the unit disk. At $j=lp+k$ they give
$$
          \frac{D_j}{\lambda^l}=
                 \frac{\psi_{k+1}'(\lambda^{l+1})}{\psi_1'(\lambda)} .
$$
Koebe distortion compares the two derivatives to their values at zero at total log cost $C(1+Z)$. At zero the ratio is $E_k$ of (8). Apply the same calculation at $i$ to conclude (12). No distortion factor is paid per return.

For example put $\chi=-\log|\lambda|/p$ on attracting components and zero elsewhere. Ignore centers in area integrals. For every fixed $1\le h<\infty$,
$$
 \left\|\max_{0\le i\le j\le n}
   \left|\log^-\left|\frac{D_j}{D_i}\right|-(j-i)\chi\right|
                   \right\|_{L^h(|c|\le4)}=o(\log(2n)).           \tag{13}
$$
For $p\le n$ use (12), with at most one extra $|\log|\lambda||$ for the floors. If there is no attracting cycle of period at most $n$, use (4) with $y=z_{i+1}$, length $j-i$ and $r=\min(1,|z_1|,\ldots,|z_n|)$. All the preimage disks still omit $y$ because the corresponding forward marks have index at most $j$. This gives a negative logarithm bounded by $C(\log(2n)+Y(c))$. On components with $p>n$ the model term is at most $|\log|\lambda||$. The exceptional variables $Y$, $Y_b$, $Z$ and $|\log|\lambda||$ have all finite area moments by the estimates above and the uniform chart bounds. At each escaping parameter the negative logs of all products are bounded since only finitely many factors have modulus below one. At each attracting noncenter the error is bounded for all $n$ by (12). After division by $\log(2n)$ apply [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and dominated convergence.

This gives simultaneous control of the moduli of all the summands $D_n/D_i$ in $P_n'$. The logarithm of their sum still needs a separate argument on the part left over by (11).
