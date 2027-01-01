# A polynomial that selects one inverse branch

Informal proof, 1 January 2027. Write $dm=dA/\pi$. In [ReturnCoordinates](ReturnCoordinates.md) the first returned mark has a rationally evaluated limiting density. Here we construct an exact weight. It sums to one at every finite depth and selects any fixed odd branch up to an error of arbitrarily high order. One application is a [fixed-temperature test for every timing of the derivative](DerivativeTiming.md).

## 1. The finite identity

Let $X$ be any polynomial of degree $D>0$, choose $z_0$ with $X'(z_0)\ne0$, and put $w_0=X(z_0)$. For a positive integer $l$ use the principal part at the indicated point,
$$
 \boxed{\displaystyle
    K_l(c)=(X(c)-w_0)^l\,\operatorname{pp}_{z_0}
                                \frac{1}{(X(c)-w_0)^l}.}              \tag{1}
$$
In particular
$$
       K_1(c)=\frac{X(c)-X(z_0)}{(c-z_0)X'(z_0)}.
$$
This is ordinary Hermite interpolation. The polynomial $K_l$ has degree at most $lD-1$. It is one modulo $(c-z_0)^l$ and zero modulo $((X(c)-w_0)/(c-z_0))^l$. These conditions determine it uniquely. For rational $X,z_0$ it has rational coefficients. For all $w$,
$$
                   \sum_{X(c)=w} K_l(c)=1,                           \tag{2}
$$
counting multiplicity even at critical values.

Here is a proof that also describes the error as a function of $w$. Let $Z(y)$ be the inverse through $z_0$. For $y$ on this germ put
$$
        L(c,y)= Z'(y)\frac{X(c)-y}{c-Z(y)} .
$$
For fixed $y$ this is a polynomial in $c$. The log derivative of $X-w$ gives $\sum_{X(c)=w} L(c,y)=1$ for $y\ne w$, and continuity covers equality. Further,
$$
       K_l(c)=\sum_{j=0}^{l-1}(X(c)-w_0)^j
                          [u^j]L(c,w_0+u).                           \tag{3}
$$
Indeed for $c\ne z_0$ the right side telescopes to $(X(c)-w_0)^l$ times
$$
       [u^{l-1}]\frac{Z'(w_0+u)}{c-Z(w_0+u)}
       =\frac1{2\pi i}\oint_{z_0}\frac{dv}{(c-v)(X(v)-w_0)^l}.
$$
Take a small positively oriented circle excluding $c$. The residue is the principal part in (1). This proves (3), hence (2) by summing the coefficients.

For any polynomial $B(c,w)$ the trace
$$
      T_B(w)=\sum_{X(c)=w} K_l(c)B(c,w)
$$
is a polynomial by Newton sums. Locally it satisfies
$$
       T_B(w)=B(Z(w),w)+O((w-w_0)^l).                               \tag{4}
$$
On the selected branch use the congruence to one. At every other root of $X-w_0$ the denominator in the principal part remains bounded away from zero in a neighborhood, which gives the stated order for all nearby solutions.

For $0\le j<l$ and $t>0$ we get the exact Gaussian formula
$$
 \boxed{\displaystyle
  \int_{\mathbb C}K_l(c)B(c,X(c))|X'(c)|^2\overline{(X(c)-w_0)}^{\,j}
                              e^{-t|X(c)-w_0|^2}dm(c)
     =\frac{j!}{t^{j+1}}[u^j]B(Z(w_0+u),w_0+u).}                     \tag{5}
$$
Use change of variables under $X$, then angular orthogonality about $w_0$ and the elementary radial integral. The integrals at fixed polynomial degrees converge absolutely. In particular $B$ may contain arbitrarily late critical orbit polynomials. The conjugated factor in (5) still involves only the first mark. A Gaussian in the modulus of a later return needs a separate argument.

## 2. A rational choice for the critical orbit

Take $P_0(c)=c$, $P_{i+1}(c)=P_i(c)^2+c$, $J_0=1$, $J_{i+1}=2P_i J_i$ and
$$
    X=X_m=J_mP_m=J_{m+1}/2,\qquad
    D=2^{m+1}-1,\quad h=4^{-m},\qquad H_m(u)=hX_m(-2+hu).
$$
Here $J_m$ differentiates the $m$ dynamical steps from the critical value with parameter fixed. The prime on $X$ always differentiates the entire polynomial in $c$. Fix $q>0$ odd and put $t_q=3\pi^2 q^2/8$. The scaled convergence of [ReturnCoordinates §6](ReturnCoordinates.md#6-a-rate-for-the-first-coordinate-and-a-rational-trace) gives
$$
     H_m(u)=H(u)+O(mh),\qquad H(u)=-\sin(2v)/v,\qquad v^2=2u/3
$$
on compact subsets with derivatives. Thus $H(t_q)=0$ and $H'(t_q)=1/t_q$. For a sufficiently small fixed disk about $t_q$ and some $\rho>0$, there is a unique simple root in that disk for every equation $H_m(u)=s$, $|s|\le4\rho$, for large $m$. This follows by Rouché and the derivative bound. Write $Z_m(w)$ for the corresponding solution in the $c$ coordinate at $s=hw$.

For example take $u_*=h\lfloor t_q/h\rfloor$ and
$$
 u_0=h\left\lfloor h^{-1}
       \left(u_*-\frac{H_m(u_*)}{H_m'(u_*)}\right)\right\rfloor,
             \qquad z_0=-2+h u_0,\qquad w_0=X_m(z_0).
$$
Equivalently one can start with any dyadic $u_*$ within $2h$ of $t_q$. Before rounding, the Newton step has residual $O(m^2h^2)$ by bounded second derivatives. Consequently $|w_0|\lesssim_q1$, $Z_m(w_0)=z_0$, and (1) uses only rational polynomial operations after the initial choice. Use the actual $w_0$ in all calculations. Its bit length need not be small.

## 3. The error over the entire fiber

For some $C,A,\epsilon>0$ depending on the fixed label, for all large $m$, all $l\ge1$ and $|hw|\le\epsilon$,
$$
  \boxed{\displaystyle
    \sum_{X_m(c)=w}
      |K_l(c)-\mathbf1_{\{c=Z_m(w)\}}|
                      \le C(Ah|w-w_0|)^l.}                         \tag{6}
$$
We may choose $\epsilon$ small enough that $Ah|w-w_0|\le1/2$. The same estimate holds with $K_l$ replaced by $|K_l|^2$, after increasing $C$. The trace of the latter need only be approximately one. Equation (6) controls arbitrary bounded functions of each separate root, including all the future iterates simultaneously.

We first give a count uniform in $s$, including for use off this disk. For $R\ge1$,
$$
              \#\{H_m(u)=s,\ |u|\le R\}\le C\sqrt R.                \tag{7}
$$
Indeed for $c=-2+hu$ use the Chebyshev height
$$
 \mathcal C(z)=\operatorname{arccosh}\left((|z-2|+|z+2|)/4\right).
$$
It satisfies $\mathcal C(z^2-2)=2\mathcal C(z)$ and is globally $1/2$-Hölder. The latter follows from the Lipschitz sum of the two distances and the decreasing derivative of $\operatorname{arccosh}$ on $(1,\infty)$. Thus
$\mathcal C(P_i(c))\le C 2^{i-m}\sqrt{|u|}$ by induction and
$|P_i(c)|\le 2\exp(C 2^{i-m}\sqrt{|u|})$. Multiplying gives $|H_m(u)|\le 2\exp(C'\sqrt{|u|})$. At one of $0,t_q$ we have $|H_m-s|\gtrsim_q1+|s|$ since $H_m(0)=-2$ and $H_m(t_q)\to0$. Jensen's inequality for zeros, on two concentric disks about that point of radii $R+t_q+1$ and twice this, gives (7). In particular
$$
               \sum_{H_m(u)=s}\frac1{1+|u|}\le C_q                 \tag{8}
$$
by geometric summation, uniformly in the target and depth.

Use the boundary $\Gamma$ of the small fixed disk in §2, so $|H_m(v)|>4\rho$ there, reducing $\rho$ if necessary. For $s_0=hw_0$, $s=hw$ and any root $H_m(u)=s$ off $\Gamma$, the residue computation in §1 gives
$$
 K_l(-2+hu)-\mathbf1_{\{u\ {\rm inside}\ \Gamma\}}
     =\frac{(s-s_0)^l}{2\pi i}\oint_\Gamma
                  \frac{dv}{(u-v)(H_m(v)-s_0)^l}.                  \tag{9}
$$
The identity extends to $s=s_0$ by continuity or the congruences. If $|s|\le\rho$ all roots are separated from the contour, uniformly in $m$ by local uniform convergence. Thus $|u-v|^{-1}\le C/(1+|u|)$. Equations (8)–(9) prove (6). Squaring the moduli uses the same bound since the individual errors are uniformly bounded.

We will also need a crude global bound. For $l\ge1$ and every $w$,
$$
   \sum_{X_m(c)=w} \left(|K_l(c)|+|K_l(c)|^2\right)
                          \le C\big(A(1+|hw|)\big)^{2l}.            \tag{10}
$$
For this use two fixed concentric circles on which $|H_m-s_0|$ is bounded below, both containing just the prescribed root of $H_m-s_0$. For each $u$ choose the more distant of the two circles in (9). It gives the same bound on $|u-v|^{-1}$. The indicators can be nonzero only on a fixed disk containing a bounded number of roots by (7). Apply (8).

## 4. An anchor whose entire orbit is known

There is a simpler choice for the first branch $q=1$. Use
$$
      z_0=-2,\qquad w_0=-2/h,\qquad s_0=hw_0=-2 .
$$
These are exact because the critical orbit at $-2$ is $-2,2,2,\ldots$. For every $l\ge1$ and all sufficiently large $m$ we have
$$
 \boxed{\displaystyle
    \sum_{X_m(c)=w}|K_l(c)-\mathbf1_{\{c=Z_m(w)\}}|
                      \le C(5/6)^l\qquad(|hw|\le1/100).}            \tag{11}
$$
Here $Z_m$ denotes the first branch from §2, continued as below. This uses no approximate center and no iteration of Newton's method.

For the proof write $u=3v^2/8$, so $H(u)=-2\sin v/v$. In the $v$ plane use the rectangle
$$
     |\Re v|\le a_*,\qquad |\Im v|\le B,
     \qquad \tan a_*=a_*,\quad \pi<a_*<3\pi/2 .
$$
Choose $B$ large and fixed. The image of its boundary under $v\mapsto u$ is a simple closed contour traversed twice. Denote the contour taken once by $\Gamma$. Put $\rho_*=-2\cos a_*$. This is the maximum of $H$ on the nonnegative real axis. It is the maximum on $[\pi,2\pi]$ in the $v$ coordinate, at least $4/(3\pi)$ by evaluation at $3\pi/2$, and for $v\ge 2\pi$ use $|H|\le1/\pi$. On either vertical side
$$
    \Re H(3(a_*+iy)^2/8)
        =\rho_*\,\frac{a_*^2\cosh y+y\sinh y}{a_*^2+y^2}
        \ge\rho_* .
$$
On the two horizontal sides $|H|$ is uniformly large. Thus $|H+2|\ge2+\rho_*$ on $\Gamma$. The only zero of $H$ inside is $u=3\pi^2/8$ since the two signs of $\pi$ give one point. As the target goes from zero to $-2$ the count stays one. By compact convergence the same holds for $H_m$, and on the contour $|H_m+2|\ge 2.42$ for large $m$. Indeed $4/(3\pi)>0.42$. The disk $|s+2|<2.42$ therefore has exactly one simple inverse on this sheet. At $s=-2$ the solution is exactly $u=0$. In particular $X_m'(-2)\ne0$. For $|s|\le 1/100$, the root inside is the first branch, and every root is separated from the contour. Now use (9), (8) and $2.01/2.42<5/6$.

Two other estimates will be useful. The global bound (10) holds for this new choice of anchor too, by using two slightly different rectangles as in §3. Moreover, for every $\eta>0$ there is a neighborhood of the real interval $[-2,\rho_*]$ on which
$$
          \sum_{X_m(c)=w}|K_l(c)|\le C_\eta(1+\eta)^l,
                  \qquad s=hw\ \text{in that neighborhood}.        \tag{12}
$$
Indeed choose two disjoint contours from small nested changes of the rectangle, with $|H_m+2|$ bounded below by a number arbitrarily close to $2+\rho_*$ on both. The number of enclosed roots at $s_0$ stays one. Shrink the neighborhood so the ratio in (9) is at most $1+\eta$. For each root choose the more distant contour and sum using (7)–(8). This avoids any separation assumption on a root at the turning value $\rho_*$.

Finally (1) can now be constructed from $l$ coefficients. In the coordinate $b=c+2$ compute
$$
     A(b)=\frac{X_m(-2+b)+2/h}{b},\qquad
           K_l(-2+b)= A(b)^l\,\big[A(b)^{-l}\big]_{<l}.             \tag{13}
$$
Brackets keep powers of $b$ from zero through $l-1$. Only the low Taylor coefficients of $A$ are needed for the bracket. They follow from the orbit recurrence with all products reduced modulo $b^{l+1}$. Leaving the first factor as a power of the divided difference gives a compact expression. For example $A$ itself can be evaluated as a polynomial with no division at $b=0$ by propagating divided differences under addition and multiplication. With $l=O(m)$ this construction uses polynomially many rational operations. It does not require expanding an exponential-degree polynomial. See the [finite checks](check_branch_projector.py).
