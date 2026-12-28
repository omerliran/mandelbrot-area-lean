# Exact thresholds from periodic perturbations

This paper argument supplies local values of the threshold in the [cyclic area formula](Noise.md). For $f_c(z)=z^2+c$ write $r(c)$ for the largest $h$ such that a nonempty planar compact set $K$ satisfies $f_c(K)+h\overline{\mathbb D}\subset K$. This is $R(c)$ in that formula. Here $r,R$ without an argument will be auxiliary moduli. Write $D(b,s)$ for the open disk of center $b$ and radius $s$.

* On $-3/4<c<0$ the exact value is $2(1/4+c/3)^{3/2}$.
* At $-1$ the exact value has degree 16 over the rationals. Section 3 gives the two trapping disks and a four-letter word attaining the obstruction. Section 3.1 gives the polynomial and [exact arithmetic checks](check_noise_radius.py).
* Both calculations persist on open parameter sets by finite algebraic equations in real coordinates.

[Watanabe](https://doi.org/10.1017/etds.2024.17) treats the nonnegative real interval in Theorem 4.12, gives an upper bound in Theorem 4.14 and estimates at $-1$ in Theorem 4.18 and Example 4.21. Theorem 4.19 already supplies an upper certificate for a parabolic word at a superattracting center. We give the argument also for the other parameters used here. These calculations address the example in [Question 5.6](https://arxiv.org/pdf/2206.06702#page=26) and one special center in Questions 5.2 and 5.4. They leave the area over all components unknown.

## 1. An upper certificate and a disk calculation

Suppose a finite family of closed Jordan disks traps all parameters in $\overline D(c,h)$, the family is permuted cyclically in the sense of forward inclusion, and some word $G$ of these parameters returns the first disk to itself with a boundary fixed point $z_0$ of multiplier one. Assume the disk has an analytic conformal chart extending conformally through its boundary and contains in its interior a point of the finite attracting cycle of $f_c$. Then $r(c)=h$.

Indeed $G$ is a polynomial of degree greater than one. In half-plane coordinates sending $z_0$ to infinity its representative $H$ has $H(R)/R\to1$ along the positive reals. Schwarz–Pick applied to $X,R$ as $R\to+\infty$ gives $\Re H(X)\ge\Re X$ on the right half-plane. Equality anywhere forces $H$ to be an imaginary translation by the minimum principle. Even if such a translation were possible, its nonidentity iterates tend to infinity. In the strict case the real parts of iterates increase, and a finite interior cluster point would force equality. Thus $G^n$ tends to $z_0$ from the interior.

Any compact trap $K'$ at a larger radius $h'$ contains the finite attracting cycle of $f_c$. This follows from [the recurrent components of its interior](Noise.md#1-traps-and-the-attracting-period).

It follows that $z_0\in K'$ by taking the specified word repeatedly from the attracting cycle. The last letter has room for a perturbation of size $h'-h$, so $z_0\in\operatorname{int}K'$. This is impossible. If $G(z_0+v)=z_0+v+A v^k+O(v^{k+1})$ with $A\ne0$ and $k\ge2$, the degree $k$ Taylor coefficient of $G^n$ at $z_0$ equals $nA$, violating Cauchy's bound for the uniformly bounded iterates on that disk.

For the lower certificate take real $b,c,d$, radius $s>0$, and $B=b^2+c-d<0$. For $|\xi|=1$ put $x=\Re\xi$. Then

$$
 |f_c(b+s\xi)-d|^2=(B-s^2)^2+4b^2s^2+4bs(B+s^2)x+4Bs^2x^2.
$$

If $B=-bs^2/\alpha$ with $\alpha\ne0$, the vertex is $2x=(\alpha-b)/s$. Whenever $-1<x<1$ the two maximizing points are strict nondegenerate maxima in the input angle. At such a point $z=b+s\xi$,

$$
 |z|^2=s^2+b\alpha,\qquad z\xi=\alpha\xi-s,\qquad
 f_c(z)-d=(1+b/\alpha)s z\xi.                 \tag{1}
$$

## 2. Negative real parameters in the main cardioid

For $-3/4<c<0$ set $t^2=1/4+c/3$, $b=2c/3=2t^2-1/2$. In (1) take $d=b$, $s=t$, $\alpha=-1/2$, since $B=2bt^2$. Then $x=-t$ and $z=t^2-1/2+it\sqrt{1-t^2}$ is the upper maximizing point. Directly $|z|=1/2$, $z\xi=\bar\xi/2$, and $f_c(z)-b=(1-2t^2)(\bar z-b)$. The disk $\overline D(b,t)$ traps noise of radius $h=2t^3$.

The word with letters $a=\bar z-z^2$ and $\bar a$ sends $z$ to $\bar z$ and back with derivative $4|z|^2=1$. The fixed point $y=(1-\sqrt{1-4c})/2$ belongs to this disk's interior. In fact $-1/2<y<0$, $y-b=y(1+2y)/3$ and $t^2=(1/2+y)(3/2-y)/3$. Section 1 gives

$$
 r(c)=2(1/4+c/3)^{3/2}.
$$

This gives the exact power and constant $r(-3/4+\epsilon)=2(\epsilon/3)^{3/2}$ in Question 5.6 of Watanabe.

## 3. Two shifted disks for the superattracting center $-1$

An algebraic answer to Questions 5.2 and 5.4 at the period-two center follows from four alternating contacts. Define on $0\le u\le1/100$

$$
 C=4+5u,\qquad v=-4(1+u)/C,\qquad
 S=\sqrt{1-4u-5u^2},\qquad U=\sqrt{24u+25u^2}/C,
$$
$$
 L=(\sqrt{4+S^2U^2}-SU)/2,\qquad
 r=L/C,\qquad R=C/(4L),\qquad s=rS,\qquad t=RU.
$$

Here $r$ without an argument denotes a contact modulus. Take the unique $u\in(0,1/100)$ with

$$
 F(u)=U(R+R^2+1+u)-S(r+r^2+u/C)=0.             \tag{2}
$$

Then the exact answer is

$$
 \boxed{\quad r(-1)=h=t-S(r^2+u/C)=s-U(R^2+1+u).\quad}    \tag{3}
$$

For existence and uniqueness, $S>9/10$, $0\le U<1/8$, $15/16<L\le1$ by $1/L-L=SU$, so $1/5<r\le1/4$ and $1\le R<5/4$. The expression $F$ is negative at zero. At $u=1/100$ one has $U>1/9$, making the first term greater than $1/3$ and the second at most $1/4+1/16+1/400<1/3$. Both $U$ and $SU$ increase strictly, as follows for the product from $(\log(S^2U^2))'\ge1/u-(4+10u)/S^2-10/C>0$. Thus $L,r$ decrease, $R$ increases and $(r+r^2+u/C)'\le(-5L+4)/C^2<0$. Consequently $F'>0$. This isolated root is algebraic since (2) is a semialgebraic equation over the rationals with the indicated positive square roots. Moreover

$$
 h/S=\frac{1/4-(R^2+1+u)(r^2+u/C)}{R+R^2+1+u}>0
$$

using $R^2+1+u<3$. The disk $\overline D(u,s)$ contains zero in its interior.

Use the two disks $\overline D(u,s)$ and $\overline D(v,t)$ in turn. For $\alpha=Cr^2,\ \beta=-4R^2/C$,

$$
 \alpha/r=L,\quad \beta/R=-1/L,\quad
 s^2=r^2-u\alpha,\quad t^2=R^2-v\beta,\quad
 u^2-1-v=-u s^2/\alpha<0,\quad
 v^2-1-u=-v t^2/\beta<0.
$$

To check both vertex angles, choose the upper unit $\xi$ satisfying

$$
 \xi+\bar\xi=S/L-U=(\alpha-u)/s.
$$

The displayed bounds put this real quantity in $(0,2)$. Set $\eta=L\xi-S$. The identity $1/L-L=SU$ gives

$$
 |\eta|=1,\qquad \eta+\bar\eta=-S-LU=(\beta-v)/t,\qquad
 \bar\xi=-\eta/L-U .
$$

With $z=u+s\xi,\ w=v+t\eta$, equation (1) now gives

$$
 |z|=r,\quad |w|=R,\quad z\xi/r=\eta,\quad w\eta/R=\bar\xi,
$$
$$
 f_{-1}(z)-v=S(r^2+u/C)\eta=(t-h)\eta,\qquad
 f_{-1}(w)-u=U(R^2+1+u)\bar\xi=(s-h)\bar\xi.
$$

These are the two maximum moduli on their respective disks. The entire noise disk of radius $h$ therefore maps each closed disk into the other. At the letters $a=-1+h\eta,\ b_*=-1+h\bar\xi,\ \bar a,\ \overline{b_*}$, the orbit is $z,w,\bar z,\bar w,z$. The return derivative is $16r^2R^2=1$. Section 1 applies from zero, proving (3).

### 3.1. A single polynomial and isolation

Write $Q(y)=\sum_{k=0}^8 q_k y^k$. Its coefficient vector in descending order is

```
131072000000000000000
-561281761280000000000
2549951776581222400000
384756416086630465536
719101083360975257600
177156562374332907520
138855259870434335744
-1911318648187495424
2688593226971549
```

Then $R(-1)$ is the unique zero of $Q(h^2)$ in $(0,1/12)$. Its degree is 16. To verify the elimination, use $S^2=1-uC$, $U^2=1-16(1+u)/C^2$, $E=1/(rC)-rC=SU$ and $T=R^2+1+u$. For $y=h^2$, take the reduced polynomial numerators in $\mathbb Z[u,r,y]$ of
$$
 E^2-S^2U^2,\qquad E(R+T)-S^2(r+r^2+u/C),\qquad
 y-r^2 S^2+2rET-U^2 T^2.
$$
Call them $A,B,H$. All vanish at the solution and all denominators there are nonzero. Put $P=\operatorname{Res}_r(A,B)/(9(u+1)^2(5u-1)^2 C^4)$. This polynomial of degree 16 in $u$ still vanishes at the solution. Therefore both polynomials $\operatorname{Res}_u(P,\operatorname{Res}_r(F,H))$ with $F=A,B$ vanish at $y$. Their primitive gcd is $Q(y)^2$. The sign vector of $(1+t)^8 Q(t/(144(1+t)))$ in descending order is seven negatives followed by two positives. This gives uniqueness of the root by Descartes. Modulo 13 the monic associate $g=x^{16}-x^{14}+6x^{12}+5x^{10}+3x^8-4x^6+5x^4-x^2+2$ satisfies $x^{13^{16}}\equiv x$ and $\gcd(g,x^{13^8}-x)=1$. This proves irreducibility. See the [symbolic verification](check_noise_radius.py).


## 4. Exact finite equations on open complex neighborhoods

Both formulas extend real-analytically to a complex neighborhood of each base parameter, with $c$ itself treated as two real variables. The continuation uses only the finite contact word. The values are algebraic at algebraic parameters sufficiently close to any of these bases. The domain of validity need not be circular in parameter space.

Index the contact points in orbit order by $z_j$, modulo $k=2$ in Section 2 and $k=4$ in Section 3. Denote their outward unit normals by $n_j$. The disks recur with period $k/2$ and each disk has two distinct contacts. The base data satisfy

$$
 z_{j+1}=z_j^2+c+hn_{j+1},\qquad
 n_{j+1}=z_jn_j/|z_j|,\qquad \prod_j2|z_j|=1,\qquad
 \Re(\bar z_j n_j)>0.                                 \tag{4}
$$

The normal formula follows from (1) with positive scalar factor. The final strict inequality holds by the signs of the centers and the real parts of the corresponding normals, using $\Re \xi>0$ and $\Re\eta<0$ in Section 3 and $\Re\xi=-t<0$ in Section 2.

### 4.1. Nonsingular stationary equations

Set $m_j=2|z_j|$. Introduce positive multipliers $\lambda_j$ with $\lambda_{j-1}=m_j\lambda_j$ and $\sum\lambda_j=1$, and define

$$
 C_j=|z_{j+1}-z_j^2-c|-h,\qquad
 \mathcal L=h+\sum_j\lambda_j C_j.
$$

Solve $C_j=0$ and $\nabla_{z,h}\mathcal L=0$ in the real variables $(z,h,\lambda)$ near the base solution. Here each complex variable represents two real coordinates. The stationarity equations say precisely $\sum\lambda_j=1$ and $\lambda_{j-1}n_j=2\lambda_j\bar z_j n_{j+1}$ with $n_{j+1}=(z_{j+1}-z_j^2-c)/h$. Thus they impose (4) at nearby points by continuity.

For a variation $v_j=n_j(d_j+i y_j)$ of $z_j$ and $\delta h$ of $h$ the constraints linearize to $d_{j+1}-m_j d_j-\delta h$. These rows have full rank. In fact the first $k$ columns on the $d$ variables have rank $k-1$ and positive left kernel generated by $\lambda$, and the last column is $-\mathbf1$. On the kernel of the full linearization one has $\delta h=0$ and $d_{j+1}=m_jd_j$, leaving one radial variable and all $k$ tangential variables.

On this kernel the second variation in $(z,h)$ is

$$
 Q=\sum_j\lambda_j\left\{\frac{(y_{j+1}-m_jy_j)^2}{h}
                   -2\Re(\bar n_{j+1} v_j^2)\right\}.           \tag{5}
$$

Indeed the imaginary normal coordinate is the tangential projection of the increment of $z_{j+1}-z_j^2-c$, and the second derivative of that increment is $-2v_j^2$. Since $\Re(\bar n_{j+1}n_j^2)=\Re(\bar z_j n_j)/|z_j|>0$, the form is positive definite for $d=0$ and strictly negative on the nonzero pure radial variations $y=0$. It is nondegenerate, by taking the Schur complement of the positive block. Hence the full stationary system has nonsingular Jacobian. In detail, a vector in the kernel of its linearization has first block in the tangent kernel of the constraints, and testing against all vectors in that tangent kernel shows the first block vanishes by (5). Full row rank forces the multiplier block to vanish.

The real-analytic implicit-function theorem gives a unique nearby branch. The system is semialgebraic with rational coefficients in the real coordinates, and a solution with nonsingular Jacobian is isolated over a fixed parameter. This proves algebraicity at algebraic parameters. The finite equations alone give stationary contacts. The next step verifies they realize the stochastic radius.

### 4.2. Perturbing the trapping domains

For each base disk $\overline D(b,s)$ let $\xi_1,\xi_2$ be its distinct contact parameters on the unit circle, which are the two base normals. Let $Z_i,N_i$ denote the new contact points and unit normals continued from these. Choose a polynomial of degree at most three $A$ by Hermite interpolation

$$
 A(\xi_i)=Z_i,\qquad A'(\xi_i)=s N_i/\xi_i,\qquad i=1,2.
$$

As $c$ approaches the base value this is a small polynomial perturbation of $b+s w$. Hence $A$ is univalent on $|w|<2$ by derivative closeness on the convex disk. Its image contains a fixed neighborhood of the old closed disk, by Rouché on a slightly larger circle. In particular the new disks $A(\overline{\mathbb D})$ have analytic boundary and the prescribed normals.

For consecutive disks with charts $A,B$ consider

$$
 H(x,\omega)=B^{-1}\!\left(A(x)^2+c+h\omega\right).
$$

It is holomorphic on a neighborhood of the closed bidisk for every sufficiently close parameter, using the fixed neighborhood property and base containment. At the base, $|H|^2$ on the distinguished torus has precisely two maxima equal to one. Both have strictly negative definite angular Hessian. Indeed, writing $Y=A(x)^2+c-B(0)$ at the base,

$$
 |Y+h\omega|^2=(|Y|+h)^2-h|Y|\left|\omega-Y/|Y|\right|^2 .
$$

The first term has strictly negative second derivative in the source angle at each contact by (1), and $|Y|>0$ there. The second term supplies the strictly negative curvature in the remaining angle.

After deformation $|H|^2$ still equals one at each prescribed input contact $x=\xi_i$, $\omega=n_{j+1}$. Its first angular derivatives vanish there. The source-angle variation in physical coordinates is $2z_j i s n_j$, tangent at the target by (4), and the noise-angle variation is $ih n_{j+1}$, also tangent. The derivative of the target chart sends the circle tangent to this tangent line. The negative definite Hessian persists uniformly in small convex angular neighborhoods. Their complements have strict slack at the base by compactness. Therefore $|H|\le1$ everywhere on the torus and then on the whole bidisk by the maximum modulus principle in each variable. This proves the required containment.

The full word still fixes $z_0$ on the boundary, with multiplier one since (4) implies $\prod_j2z_j=1$. The attracting cycle of $f_c$ continues inside the first disk by the implicit-function theorem at its attracting point. Section 1 now gives the exact radius, completing the local continuation proof.

### 4.3. Direct parametrization near the real main branch

For $z$ near the upper contact in Section 2 put

$$
 w=1/(4z),\quad \nu=z/|z|,\quad a=w-z^2,\quad b=z-w^2,\qquad
 c=\frac{a-\nu b}{1-\nu},\qquad r(c)=\frac{|a-b|}{|1-\nu|}.
$$

Indeed $4zw=1$, $a-c=\nu(b-c)$ and the common noise length is positive. These formulas give all of (4) and the multipliers by normalization. Conversely (4) forces these formulas. The local inverse $z=z(c)$ exists real-analytically by Section 4.1, so the displayed chart is a local real-analytic diffeomorphism. No choice of an infinite optimizing sequence is needed.

For both branches an additional derivative identity follows by weighting the differentials of $C_j$ by $\lambda_j$. With $\delta c$ complex,

$$
 \delta r=-\Re\left(\sum_j\lambda_j\bar n_{j+1}\,\delta c\right).
$$

The norm of this derivative is strictly less than one because the normals are distinct and all weights are positive.
