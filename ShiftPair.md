# The area in two vertical shifts

Informal proof for review, December 29, 2026. Write $dm=dA/\pi$ and $a=m(M)$. Put
$$
     P_0(z)=z,\quad P_{m+1}(z)=P_m(z)^2+z,\quad D=2^m,\quad
     W(F)=2\sum_{F(b)=0}(\Im b)^2
$$
with multiplicity. The only roots entering $W$ are the nonreal ones.

## 1. Two real polynomials

For real $t$ and $h>0$ use the monic real polynomial
$$
   Q_t(z)=\frac{(1+it)P_m(z+ih)+(1-it)P_m(z-ih)}2-T .
$$
With $m\to\infty$ choose
$$
 h=2^{-\lfloor m/2\rfloor},\qquad
 T=2^{\lfloor D/\lfloor\sqrt m\rfloor\rfloor},
 \qquad \delta=\frac{\log T}{D}.
$$
In particular $Q_0,Q_1$ have rational coefficients. Then
$$
             \boxed{\displaystyle
             \lim_{m\to\infty}\frac{W(Q_0)-W(Q_1)}{\log 2}=a .}        \tag{1}
$$
There is no root matching, choice of an angular grid or average over the target. The result does not require a boundary-area assumption.

More precisely, let $\Phi$ be the exterior coordinate of $M$ tangent to the identity at infinity, $G=\log|\Phi|$ off $M$ and $G=0$ on $M$. Write $M_\delta=\{G\le\delta\}$. For every fixed real $t$ there is $b>0$ such that
$$
 W(Q_0)-W(Q_t)=
  \log(1+t^2)\,m(M_\delta)+
      O_t\big(\exp(-b\sqrt m/\log m)\big) .                            \tag{2}
$$
The error estimates the difference from the thickened set. Continuity of measure gives (1). For fixed $h>0$ and the same $T$, a phase average measures the full intersection $m((M+ih)\cap(M-ih))$ as shown in §6.

## 2. The real-root range and the test function

Suppose $P$ is any monic real polynomial with all roots in $|z|\le B$. For $h>0$ and $z=x+iy$ with $y>0$, a real root contributes a strictly larger modulus to $P(z+ih)$ than to $P(z-ih)$. For a conjugate pair $u\pm iv$ the difference of the **squared** pair moduli is
$$
       8hy\big((x-u)^2+y^2+h^2-v^2\big).
$$
It is positive if $h\ge |v|$ or $|z|>2B$. Thus every nonreal root of
$$
                 e^{i\theta}P(z+ih)+e^{-i\theta}P(z-ih)
$$
belongs to $|z|\le2B$, and there are none when $h\ge B$. Even if the leading term cancels the polynomial is nonzero, by the next coefficient.

Take $P=P_m-T$. We can take $B=4$, since $|P_m(z)|\ge 2(|z|/2)^D$ for $|z|\ge4$ by induction and $T\le2^D$. Choose a smooth compactly supported function $\varphi$ equal to $2y^2$ on $|z|\le9$, vanishing on the whole real axis, and zero outside $|z|\le10$. Take $\psi=\Delta\varphi/4$. Then $\psi=1$ on $|z|\le9$, $\int\psi\,dm=0$ and
$$
      W(Q_t)=\int\psi(z)\log|Q_t(z)|^2\,dm(z).                       \tag{3}
$$
Indeed $\Delta\log|z|^2=4\pi\delta_0$. The real-root test applies with $\tan\theta=t$. The displacement of real roots, including any very far away, has disappeared.

## 3. Estimates on the exterior annulus

We detail the bounds needed to let $\delta$ decrease. In this proof a bound by a power of $m$ means $C m^C$ for an absolute constant $C$. Constants can be increased on moving between displays. Write $\Psi=\Phi^{-1}$ and
$$
                   B(z)=\frac{\Phi'(z)}{\Phi(z)} .
$$
On $|z|\le 12$ with $G(z)\ge\delta/16$ the distance to $M$ is at least $c\delta^2$, and $|B|,1/|B|$ and any fixed finite list of derivatives of $B$ are bounded by powers of $m$. The same bounds for $B$ and its derivatives hold out to infinity, where $B(z)\sim1/z$ and $B'(z)\sim-1/z^2$.

For the distance bound apply the normalized disk distortion theorem to $1/\Psi(1/w)$. Near the unit circle $|\Psi|$ stays bounded above and away from zero, since $0\in M^\circ$. Thus $|\Psi'(v)|\ge c(|v|-1)$ for $1<|v|<2$. Koebe quarter on an exterior disk and the Cauchy bounds give the claims. We also use
$$
             |P_m(z)-\Phi(z)^D|\le 3\quad (z\notin M).               \tag{4}
$$
This is the [fixed-target comparison](FixedTargetMoments.md#outside-the-mandelbrot-set). In particular $G(z)\le\delta/3$ implies $G(z\pm ih)<\delta/2$ for large $m$. Otherwise a portion of the short segment crosses the intermediate levels, where the gradient has only polynomial growth. The two shifted $P_m$ are then negligible beside $T$, also when a shifted point is in $M$.

We use two elementary consequences of Jensen's formula. Suppose $f$ is analytic for $|w|<e^{-\delta/12}$, $|f|\le m^C$ and $|f(0)|\ge c>0$. For $|w|\le e^{-\delta/5}$ we have
$$
   \log|f(w)|\ge -C_1\delta^{-1}\log m+
                       \sum_{\nu=1}^N\log(|w-w_\nu|/2),\qquad
             N\le C_1\delta^{-1}\log m .                            \tag{5}
$$
Indeed remove all zeros out to an intermediate radius between $e^{-\delta/7}$ and $e^{-\delta/8}$ using its disk Blaschke factors. Jensen on a larger disk bounds their number. Harnack on the zero-free remainder after dividing by its upper bound gives (5), since the value at zero of the remainder has not decreased. Each factor has modulus at least $|w-w_\nu|/2$.

In particular, for any fixed $\epsilon>0$, the set $|f|<D^{-\epsilon}$ in this smaller disk has area
$$
             O_\epsilon(\exp(-b_\epsilon\sqrt m/\log m))             \tag{6}
$$
for some $b_\epsilon>0$. Indeed outside disks of radius $\exp(-c_\epsilon\sqrt m/\log m)$ about the listed zeros the lower bound (5) suffices, by choosing $c_\epsilon$ small. Also in any disk of radius $D^{-3}$ contained in the smaller disk, at least one point satisfies $\log|f|\ge -C_2 m^2$. To see this, discard the $N$ disks of radius $D^{-4}$ and apply (5).

In the parameter plane put
$$
 E=\{z:|z|\le10,\ G(z)>\delta/3\}.
$$
Apply (6) to $f(w)=B'(\Psi(1/w))/w^2$, with value $-1$ at zero. The change $w=1/\Phi(z)$ on $E$ costs only a power of $m$ in area. It follows that
$$
             m\{z\in E:|B'(z)|<D^{-1/64}\}
                      \le C\exp(-b\sqrt m/\log m).                  \tag{7}
$$

On $E$ define the three real heights $G(z+ih),G(z-ih),\delta$. Outside a set $S$ satisfying the same area bound as (7), all three heights are separated by $D^{-3/4}$, and the largest is $\delta$ precisely when $G(z)\le\delta$.

Indeed remove $|G(z)-\delta|\le D^{-1/3}$ first. Its area is bounded by a power of $m$ times $D^{-1/3}$ by the change to the exterior coordinate. This fixes the comparison to the constant height by the gradient bounds. The other two heights differ by
$$
    -2 h\Im B(z)+ O(h^3 m^C).
$$
Thus it suffices to discard $|\Im B|< D^{-1/8}$. Outside (7) cover this last set in a grid of mesh $D^{-1/32}$. On each square that meets the set, a directional derivative of $\Im B$ has fixed sign and magnitude at least $D^{-1/64}/2$ throughout the square by the second derivative bound. Integrating along parallel lines bounds the total area by
$C D^{1/32+1/64-1/8}$. This proves the assertion.

## 4. Controlling close cancellation even at a multiple root

Let
$$
       L(z)=D\max\{G(z+ih),G(z-ih),\delta\}.
$$
We prove for each fixed real $t$ that
$$
        \|\log|Q_t|-L\|_{L^2(E)}\le C_t m^2 .                        \tag{8}
$$
To handle the exceptional boxes simultaneously, use the exact logarithmic derivatives
$$
 U_\pm=P_m(z\pm ih),\qquad v_\pm=\frac{U_\pm'}{D U_\pm},
 \qquad
 \mathcal W=\det
 \begin{pmatrix}
 v_+&v_-\\ v_+^2+v_+'/D&v_-^2+v_-'/D
 \end{pmatrix}.
$$
Then
$$
          f(w)=\frac{\mathcal W(\Psi(1/w))}{h w^4}
$$
satisfies (5), with $f(0)=2i(1-1/D)$. For the value at zero expand $v_\pm=1/z+(\gamma\mp ih)/z^2+O_m(z^{-3})$ at infinity with the same $\gamma$. For the bound on $|w|<e^{-\delta/12}$ the shifted points have $G\ge\delta/16$. Thus on any fixed bounded part (4) and Cauchy on small disks of inverse polynomial radius show that $v_\pm$ and their first two derivatives are bounded by powers of $m$. In detail, $P_m/\Phi^D$ is exponentially close to $1$ on these disks. Its logarithmic derivative, divided by $D$, is the correction to $B$. This also works all along the short segment joining the two shifted points. Subtraction of the columns now bounds $\mathcal W/h$ by a power of $m$. The maximum principle takes care of a fixed disk near $w=0$.

Cover $E$ by squares of side $\rho=D^{-2}$ and pick a point $z_0\in E$ in each occupied square. The disk of radius $D^{-3}$ about $1/\Phi(z_0)$ stays in $|w|\le e^{-\delta/5}$ and maps inside $|z-z_0|<\rho$ by the polynomial bounds. Hence at some $z_*$ there we have
$$
                        |\mathcal W(z_*)|\ge e^{-C m^2}.
$$
Here $|w|$ is bounded away from zero. In the disk of radius $12\rho$ about $z_0$, $L$ varies by $o(1)$ and $|Q_t|e^{-L(z_0)}\le C_t$.

Write $a_\pm=(1\pm it)/2$. The matrix with rows
$$
     (1,1,1),\qquad (v_+,v_-,0),\qquad
           (v_+^2+v_+'/D,v_-^2+v_-'/D,0)
$$
takes $(a_+ U_+,a_- U_-,-T)^t$ to $(Q_t,Q_t'/D,Q_t''/D^2)^t$. Its determinant is $\mathcal W$. At $z_*$ the input has norm at least $c_t e^{L(z_0)}$ by (4), and the inverse matrix has norm at most $\exp(C m^2)$. Hence at least one of the three output entries has absolute value at least $e^{L(z_0)-C_t m^2}$. Cauchy's estimate on a disk of radius $\rho$ at $z_*$ then gives a point $z_{**}$ within $2\rho$ of $z_0$ with
$$
                    \log|Q_t(z_{**})|\ge L(z_0)-C_t' m^2 .
$$
The loss from the disk radius is at most $O(m)$ on this logarithmic scale.

Rescale the disk $|z-z_{**}|\le 9\rho$ to unit size and apply the same disk argument as in (5) to $Q_t e^{-L(z_0)}$. There are $O_t(m^2)$ zeros up to radius $3/4$, and the logarithm of the zero-free remainder has modulus bounded by $C_t m^2$ on radius $1/2$. More explicitly, remove the zeros in a disk of radius between $3/4$ and $4/5$ with no boundary zeros, then apply Harnack after normalization. Each logarithmic distance to a zero has bounded $L^2$ norm there, uniformly in the zero. The half disk covers the original square. Thus the squared error integral in the square is $O_t(\rho^2 m^4)$. Summing proves (8).

## 5. Separating the two terms

Off $S$ the dominant height wins by a factor at least $\exp(D^{1/4})$ in the corresponding term of (4), up to constant factors. In $G\le\delta/3$ the constant term already wins by §3. Thus on the support of $\psi$ outside $S$,
$$
       \log|Q_t|^2-\log|Q_0|^2=
           \mathbf1_{\{G>\delta\}}\log(1+t^2)+O_t(e^{-c D^{1/4}}).
$$
Indeed the shifted coefficients have equal modulus at a given $t$. On $S$, (8) for $t$ and zero and Cauchy–Schwarz bound the integral of the absolute difference by $C_t m^2\sqrt{m(S)}$. As $M_\delta\subset\{|z|\le4\}$, (3) and the zero integral of $\psi$ now prove (2), decreasing $b$ if necessary.

There is an exact cancellation to check against coefficient traces. The second Newton sum of $Q_t$ minus that of $Q_0$ is
$$
                         -D t h + D^2 t^2 h^2                         \tag{9}
$$
for $m\ge2$. Indeed the mean of the zeros of $P_m$ is $-1/2$. The first power sum changes by $Dth$, and the coefficient of $z^{D-2}$ changes by $-(D-1)Dth/2$. Newton's identity gives (9). Subtracting the ordinary second power sum from the sum of squared moduli leaves precisely $W$. Keeping the mixed product after this elementary cancellation is essential.

## 6. The overlap measured by the phase

There is a direct way to see what happens before the roots become real. Keep the target $T$ from §1, now with **fixed** $h>0$. Define
$$
        A=P_m(z+ih)-T,\quad B_*=P_m(z-ih)-T,\qquad
              H_\theta=e^{i\theta}A+e^{-i\theta} B_* .
$$
At every $k\ge1$ we have
$$
 \boxed{\displaystyle
 \lim_{m\to\infty}(-1)^{k+1} k
         \int_0^\pi e^{-2ik\theta}W(H_\theta)\frac{d\theta}{\pi}
              =m\big((M+ih)\cap(M-ih)\big).}                          \tag{10}
$$
The right side is the area common to two translates, also called the covariogram at displacement $2ih$.

In fact at finite $m$ the expression after the limit sign is exactly
$$
            \int\psi(z) r(z)^k dm(z),\qquad
       r=\frac{A\,\overline{B_*}}{\max(|A|,|B_*|)^2}.                \tag{11}
$$
Use any value at the finitely many common zeros. Indeed (3) applies to the whole phase family. Factoring out the larger term in $H_\theta$ and taking the Fourier coefficient of the real logarithm gives (11). The case of equal moduli follows by radial continuity of the logarithm in $L^1$ on the circle. The absolute angular integrals after extracting the log maximum are uniformly bounded by integrability of a logarithm at a single point. The extracted term is locally integrable. This justifies Fubini, including the angle at which the leading coefficient vanishes.

At a point of the overlap, $A/(-T)$ and $B_*/(-T)$ both tend to $1$. At a point with unequal shifted heights, (4) gives $r\to0$. The positive-height ties have zero area. On every connected component of the common positive set, the difference of heights is harmonic. It cannot vanish identically on a bounded component, since the common positive harmonic function would vanish everywhere on its boundary. On the unbounded component the difference has nonzero leading term at infinity. The zero set of each such nonzero harmonic function has area zero. Since $|r|\le1$, and the overlap lies where $\psi=1$, bounded convergence gives (10). The same proof works with any real $T\to+\infty$ with $\log T=o(D)$.

For shifts tending to zero there is a transition at $D h$ of order one. More precisely for $0<h\le 2^{-\lfloor m/2\rfloor}$, take the original $T$ and suppose $D h\to\tau\in[0,\infty]$. Off $M$ put $B=\Phi'/\Phi$. At finite $\tau$ the limit of (11) is
$$
   a+\int_{\mathbb C\setminus M}\psi(z)
              e^{2ik\tau\Re B(z)-2k\tau|\Im B(z)|}dm(z).             \tag{12}
$$
Indeed on $M$ the gradient argument after (4) applies. At every fixed exterior point use (4) and Taylor-expand the difference of the two logarithms of $\Phi$ to first order. For $\tau=\infty$ this gives $a$ alone since $\Im B=0$ has zero area. At $\tau=0$ the answer is zero because $\psi$ has zero mean. The endpoint at infinity therefore cannot be replaced by the value obtained by first setting $h=0$ at each depth.

## 7. What a change of degree cancels

Here is a test using the exact update $P_{m+1}=P_m^2+z$. Write $Q_{m,t}(h,T)$ with all inputs visible. For $h,T$ of §1 put $\epsilon_m=\exp(-b\sqrt m/\log m)$, decreasing $b$ if needed. Then
$$
 \boxed{\displaystyle
 W(Q_{m,t}(2h,T))+W(P_m-T)-W(Q_{m+1,t}(h,T^2))
                 =4Dh^2+O_t(\epsilon_m).}                           \tag{13}
$$
The displayed main term is $4$ for even $m$ and $8$ for odd $m$. At the level of polynomials, writing $P_m(z+ih)=U(z)+iV(z)$ with real polynomials $U,V$ and $Q=Q_{m,t}(h,T)$ gives
$$
         Q_{m+1,t}(h,T^2)=Q^2+2TQ-(1+t^2)V^2+z-th .                \tag{14}
$$
In particular (13) retains the imaginary parts on all three lists. We check separately why the unknown coefficient cancels as well.

Put $F_\delta=\max(G,\delta)$, $a_\delta=m(M_\delta)$ and define
$$
          H_\delta=2\int\psi F_\delta\,dm,\qquad
                   C_\delta=\int\psi\,|\partial_yF_\delta|\,dm .
$$
On any fixed positive compact range of $h\sqrt D$ and $\delta\sqrt m$, with $T=e^{D\delta}$, the full expansion is
$$
 W(Q_{m,t}(h,T))=
    D H_\delta+2D h C_\delta+2Dh^2+
          \log\frac4{1+t^2}\ a_\delta+O_t(\epsilon_m).               \tag{15}
$$
Indeed the three-height estimates in §§3–5 apply on these ranges. They give the last two terms in (15) in addition to
$$
     2D\int\psi(z)\max(F_\delta(z+ih),F_\delta(z-ih))\,dm(z).
$$
Write twice the maximum as the sum plus the absolute difference. The sum contributes $D(H_\delta+2h^2)$ because $\Delta F_\delta/(2\pi)$ is the probability measure of uniform angle on the level $G=\delta$. This follows from the normal derivative on that level under $\Phi$. Integration by parts now translates $\varphi$, which is exactly $2y^2$ near the level.

Compare the absolute difference to $\int_{-h}^h|\partial_y F_\delta(z+iv)|\,dv$. They agree unless the vertical derivative takes both signs on the segment. In that case it meets $G>\delta$, so the segment stays in $G>\delta/3$. The smooth $\partial_y G$ vanishes somewhere on the segment. Thus $|\partial_yG|\le h m^C$ throughout it. By the small-imaginary-part estimate in §3 the relevant starting points have area $O(\epsilon_m)$. The total error after multiplication by $D$ is $O(\epsilon_m)$ after decreasing $b$, since $Dh^2$ is bounded. For the integral of the absolute derivative, translate $\psi$ and integrate it in $v$, obtaining $2h\psi+O(h^3)$ with bounded support. On that support $\partial_y F_\delta$ is bounded by a power of $m$, so the error is again admissible. This proves (15).

For any fixed $\kappa>0$ one has
$$
              W(P_m-\kappa T)=D H_\delta+2\log\kappa\, a_\delta
                                                   +O_\kappa(\epsilon_m).  \tag{16}
$$
To see this use each of the $D$ determinations of $z=\Psi(u^{1/D})$ over $|u-\kappa T|\le4$. By (4) and Rouché each image contains one root of $P_m-\kappa T$. Replacing it by the central image costs $O_\kappa(m^C/(DT))$ in distance. The trapezoid mean for $2(\Im z)^2$ on the level $\delta'=\delta+(\log\kappa)/D$ differs from the uniform angular mean $H_{\delta'}$ by $O(e^{-D\delta'/2})$. Indeed extend the conjugate by using the opposite angle and bound the Fourier coefficients on the strip of width $\delta'/2$. Finally $H_\delta'=2a_\delta$ by differentiation under the integral, and $a_\delta'$ is bounded by a power of $m$ by the exterior change of variables. This proves (16).

The calibration (13) follows by substitution, using $\log(T^2)/(2D)=\delta$ at the new degree. Separately, (15) and (16) give
$$
       2\left(W(Q_{m,0}(h,T))-W(Q_{m,1}(h,T))\right)
            = W(P_m-2T)-W(P_m-T)+O(\epsilon_m).
$$
Thus the whole surviving phase difference agrees to this accuracy with a radial target change. Combining heights to obtain the elementary term in (13) loses the area. Summing that radial change independently remains open.

## 8. Disk control and exact checks

If the input polynomial at degree $D$ is instead $(z/b_0)^D$ with $0<b_0\le2$, then (1) gives $b_0^2$. Indeed the same proof has $\Phi(z)=z/b_0$ and $B(z)=1/z$ on the exterior, and (4) has zero error. The angle and height arguments are unchanged. This shows why the passage to (1) alone cannot force a particular value. Such inputs obey the squaring rule without the additive parameter in (14).

The [exact checker](check_shift_pair.py) verifies the pair-modulus factor, the leading Wronskian term, the Newton difference and the quadratic update. It also counts real roots at a large shift by rational isolation, and checks the Eisenstein and residue calculations in [One phase](OnePhase.md). These are finite algebra checks. The estimates and limiting arguments above are informal.
