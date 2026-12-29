# Two angular columns and an exact sum over every frequency

Informal argument, December 29, 2026. Write $dm=dA/\pi$, $a=m(M)$ and $Z_0=0$, $Z_{n+1}(z)=Z_n(z)^2+z$. For $d=2^{n-1}$ put $p=Z_n/d^2$. Fix a center $s\in\mathbb C$, write $z=s+ru$ with $u=e^{i\theta}$ and use $d\nu=d\theta/(2\pi)$. Take $R>2+|s|$. For a circle function $h$ let $h_j(r)$ be its ordinary Fourier coefficients.

One scalar gives the whole area at **any growing cutoff below the degree scale**. Specifically, for $N_n\to\infty$, $N_n/d\to0$,
$$
 X=\frac{1+p^2}{1+|p|^2},\qquad
 \boxed{\displaystyle
     \int_0^R 2r\,dr\sum_{|j|<N_n}|X_j(r)|^2
                          \ \longrightarrow\ a.}                    \tag{1}
$$
One can even use an exactly unimodular function $(1+p)/(1+\bar p)$ here. In contrast the corresponding positive projection of the analytic outer inverse alone sees just the largest disk about $s$ in $M$, giving $1/16$ at $s=0$. The multiplication of two columns before projection in (1) matters.

There is also an **exact finite-level sum rule**. Let $O$ be the polynomial in $u$ without zeros in the closed disk, $O(0)>0$, with $|O|^2=1+|p|^2$ on the circle. Use
$$
 U=\frac1O
   \begin{pmatrix}1&-u^d\bar p\\ p&u^d\end{pmatrix}
    =\begin{pmatrix}H&-S\\ K&T\end{pmatrix},\qquad
 x_j=j/d,\qquad \|V\|_{\rm F}^2=\operatorname{tr}(V^\dagger V).
$$
Thus $X=u^d(H\bar T+K\bar S)$. The matrix is analytic and unitary on the circle. At **every** level,
$$
 \boxed{\displaystyle\int_0^\infty\frac{2\,dr}r
       \sum_{j\ge0} x_j(x_j-1)\|U_j(r)\|_{\rm F}^2
     = \frac2d\log(1+|p(s)|^2).}                                    \tag{2}
$$
In particular the positive and negative terms balance exactly at $s=0$. Section 2 evaluates the same sum for two competing polynomials by a resultant. Section 6 identifies the part still needed to get a finite expression for $a$.

## 1. The angular derivative

We first allow any relatively prime polynomials $p,q$ with $\deg p=d>0$ and $\deg q<d$, $q\ne0$. In the numerator of $U$ replace the two diagonal entries by $q,u^d\bar q$. Use the polynomial factor $|O|^2=L=|p|^2+|q|^2$. It exists by splitting the reciprocal pairs of zeros of the positive trigonometric polynomial, or by Fejér–Riesz. We have $\det U=u^d\bar O/O$, an inner function of degree $d$, including possible zeros at zero. Use $D=-i\partial_\theta$ and define
$$
 g=\frac1{2d}\log L,\quad
 F=2(z-s)\partial_z g=\frac{\bar p Dp+\bar q Dq}{dL},\quad
 W=\frac{DO}{dO},\quad b=\frac{u^{-d}(q Dp-p Dq)}{dL}.
$$
Multiplication gives the Hermitian matrix
$$
       C=U^\dagger DU/d=
          \begin{pmatrix} F-W&\bar b\\ b&1-\bar F-W\end{pmatrix}.
                                                                    \tag{3}
$$
For example, $D(u^d\bar p)=d u^d\bar p-u^d\overline{Dp}$. Positivity follows by differentiating $\|Uv\|^2$ radially at the boundary from inside, using contractivity. Also
$$
 d\mu_g=\frac{\Delta g}{2\pi}\,dA
       =\frac{|qp'-pq'|^2}{dL^2}\,dm,\qquad
          |b|^2\,dm=\frac{r^2}{d}\,d\mu_g .                          \tag{4}
$$
This is a probability measure by change of variables under $w=p/q$, with target density $(1+|w|^2)^{-2}dm(w)$ and weight $1/d$ per sheet.

Write $\langle\cdot\rangle$ for the angular mean. Since $W$ has only strictly positive frequencies, $\langle W\rangle=\langle W^2\rangle=0$. Thus
$$
 \begin{aligned}
  \sum_j\|U_j\|_{\rm F}^2&=2,\qquad
  \sum_j x_j\|U_j\|_{\rm F}^2=1,\\
  \mathcal T(r):=\sum_j x_j(x_j-1)\|U_j\|_{\rm F}^2
   &=\langle\operatorname{tr}(C^2-C)\rangle\\
   &=2\langle |F|^2+|b|^2-\Re F\rangle .                            \tag{5}
 \end{aligned}
$$
Indeed $C_{11}-C_{22}=2\Re F-1$, $\operatorname{tr} C=1-2\Re W$ and $\Im W=\Im F$. The mean squares of $\Re W$ and $\Im W$ are equal. This proves (5) by Parseval.

## 2. A resultant evaluates the entire signed sum

Let $p_d$ be the leading coefficient of $p$, and put $e=\deg q$. The exact answer is
$$
 \boxed{\displaystyle
 \int_0^\infty\mathcal T(r)\frac{2\,dr}r
  =4g(s)-\frac4{d^2}\log\left|
              \frac{\operatorname{Res}(p,q)}{p_d^{\,e}}\right|.}     \tag{6}
$$
To justify absolute integration even before summing, near $r=0$ the numerator matrix is within $O(r)$ in $C^1$ of a constant unitary matrix times $\operatorname{diag}(1,u^d)$ after division by $\sqrt{L(s)}$. At infinity use $\sqrt L/(|p_d|r^d)=1+O(r^{-1})$ and the limiting normalized numerator now has frequencies $d,0$ in the two columns. At either end the normalized outer factor has the same estimates about 1. Indeed take the analytic extension of the real logarithm by retaining the constant and doubling the positive frequencies, then exponentiate. The logarithmic errors have the stated order in $C^3$, hence summable coefficients even after one derivative. Thus the sum with absolute weights in (5) is $O(r^2)$ and $O(r^{-2})$ at the two ends respectively by Parseval, since the two limiting indices carry zero weight. Constants here may depend on the finite polynomials. On compact radial intervals the same estimates give boundedness.

Integrate (5) up to radius $t$ and use $|F|^2=r^2|\nabla g|^2$, $\Re F=r\partial_r g$. Green's identity yields
$$
 \int_{r<t}|\nabla g|^2\,dm
   =2\langle g\,r\partial_r g\rangle_{r=t}-2\int_{r<t}g\,d\mu_g,
 \quad
 \int_{r<t}\frac{\Re F}{r^2}\,dm=2\langle g\rangle_{r=t}-2g(s).
$$
The difference of the outer terms tends to zero since $r\partial_r g=1+O(1/r)$. By (4) we obtain $4g(s)-4\int g\,d\mu_g+2/d$. Over $p(z)=wq(z)$ one has
$$
 2dg(z)=\log(1+|w|^2)+2\log|q(z)|,\qquad
 \prod_{p(z)=wq(z)}q(z)=\frac{\operatorname{Res}(p,q)}{p_d^{\,e}}
$$
by invariance of the resultant on subtracting $wq$. The target mean of the first logarithm is $\int_0^\infty\log(1+x)(1+x)^{-2}\,dx=1$. This gives (6) and in particular (2).

As an orbit example, use $p=Z_n$ and $q=Z_{n-1}/z$ for $n\ge2$. This $q$ is monic with constant term one. At every zero of $q$, $p(z)=z$, so the absolute resultant is one. The balance at zero survives this change of the entire denominator.

## 3. The two limiting frequencies

Return to $p=Z_n/d^2,q=1$, and add subscripts $n$ to $g,F,W,b$. The Green function $G$ of the complement of $M$ has asymptote $\log|z|+o(1)$. Write $\mu=(2\pi)^{-1}\Delta G$ for its equilibrium probability and use
$$
 G(z)=\int\log|z-\xi|\,d\mu(\xi),\qquad
 \Lambda=2\partial_z G=\int\frac{d\mu(\xi)}{z-\xi},\qquad F=(z-s)\Lambda .
$$
The potential representation follows by matching the Laplacians and the logarithmic asymptote. The derivative is in the distributional sense and holds almost everywhere by local integrability. On the exterior $E=\mathbb C\setminus M$ one has $\Lambda=\Phi'/\Phi$ for the exterior coordinate $\Phi$. On $M$, $\Lambda=0$ almost everywhere by the Sobolev level-set property.

Here are the needed energy details. On compact parameter sets $g_n\to G$ uniformly with error $O((1+\log d)/d)$, by summing the uniformly bounded one-step differences $\log^+|v^2+z|-2\log^+|v|$ after degree normalization and then accounting for $d^2$. For the difference $v$ of any two such smooth approximants and a nonnegative smooth compactly supported test $\eta$,
$$
 \int\eta|\nabla v|^2\,dA
       =\tfrac12\int v^2\Delta\eta\,dA-\int \eta v\,\Delta v\,dA .
$$
The uniform Laplacian mass bound in (4) proves local strong $L^2$ convergence of gradients. Hence $F_n\to F$ and $b_n\to0$ in $L^2(r<R,dm)$, the latter by (4).

The same is true of $W_n\to W$ since $W_n$ is twice the strictly positive Fourier projection of $Dg_n$ on each circle. The limit is
$$
 W=-\int\frac{\gamma_\xi u}{1-\gamma_\xi u}\,d\mu(\xi),\qquad
 \gamma_\xi=e^{-i\arg(\xi-s)}
          \min\left(\frac r{|\xi-s|},\frac{|\xi-s|}r\right),
             \qquad \gamma_s=0 .
$$
Indeed take the circular Fourier series of $\log|z-\xi|$, differentiating first with an Abel factor. The regularized kernels are bounded by $C(1+r/|z-\xi|)$ by the elementary geometric-series formula. This suffices by Fubini for almost every $z$ and identifies the $L^2$ limit. Splitting at $|\xi-s|=r$ shows that (3) converges strongly in $L^2$ to $\operatorname{diag}(A,B)$, where
$$
 \begin{aligned}
 A=F-W&=\int\frac{(r^2-|\xi-s|^2)_+}{|z-\xi|^2}\,d\mu(\xi),\\
 B=1-\bar F-W&=\int\frac{(|\xi-s|^2-r^2)_+}{|z-\xi|^2}\,d\mu(\xi).
 \end{aligned}                                                     \tag{7}
$$
In particular $B-A=1-2\Re F$, equal to one almost everywhere on $M$. The angular mean of $A$ is $\mu(D(s,r))$ for almost every radius by the Poisson kernel.

## 4. Positive frequency measures through the second moment

Here and below all convergence statements integrate across the disk $r<R$. For a sequence of circle functions $Y=Y_n$ form the positive measure
$$
  \mathcal S_n[Y]=\int_0^R 2r\,dr\sum_{j\in\mathbb Z}
                   |Y_j(r)|^2\delta_{j/d} .
$$
The following table gives the limit. Each row means push the indicated restriction of $dm$ forward by the frequency in the last column. All rows converge weakly **and through the second moment**.

| Function | Part of the disk | Frequency |
|---|---|---|
| $H$ | $M$ | $A$ |
| $K$ | $E$ | $A$ |
| $S$ | $E$ | $B$ |
| $T$ | $M$ | $B=1+A$ |
| $X$ | whole disk | $2\Re F$ |

In general suppose $|Y|\le1$, $|Y|^2\to h$ almost everywhere and
$$
               \|DY/d-vY\|_2\to0,\qquad v\in L^2,\quad v\text{ real}.
                                                                    \tag{8}
$$
The characteristic function at $t$ of $\mathcal S_n[Y]$ is the integral of $Y(r,ue^{it/d})\overline{Y(r,u)}$. In $L^2$ the shifted factor differs from $e^{itv}Y$ by a quantity tending to zero. Indeed differentiate $e^{-ixv}Y(r,ue^{ix/d})$ and integrate from $0$ to $t$. Its derivative has norm bounded by the error in (8) plus $\|v(r,ue^{ix/d})-v(r,u)\|_2$, uniformly small on the integration interval by translation continuity. This proves weak convergence to the pushforward of $h\,dm$. The second moments converge by Parseval and (8), since $\|vY\|_2^2\to\int v^2h\,dm$.

For $U$ use $DU/d=UC$ and the strong convergence in §3. The moduli follow from $p\to0$ on $M$ and $|p|\to\infty$ elsewhere. Products of bounded entries satisfy (8) with the frequencies added, changing the sign for conjugation. Thus $X$ has frequency $1+A-B=2\Re F$. Both terms in $X$ separately have this same frequency, and $|X|\to1$ since $|p|$ tends to zero or infinity.

There is a corresponding exact cancellation in the limit, with $\int$ in the first expression taken in the indicated angular order,
$$
 \int_0^\infty\frac{2\,dr}r\langle A^2+B^2-1\rangle=4G(s).
                                                                    \tag{9}
$$
Indeed on each finite annulus (5) passes to $2\langle |F|^2-\Re F\rangle$. Its angular integral up to $t$ with weight $2/r$ is finite at zero by local energy and $\langle\Re F\rangle=\mu(D(s,r))$, whose integral against $dr/r$ is $\langle G\rangle_{r=t}-G(s)$ by the circle mean of the logarithm. The same Green identity as in §2 now uses $\int G\,d\mu=0$ since $\mu$ lives on $\partial M$. One can justify it for any sufficiently large $t$ by smoothing $G$ and using strong gradient convergence, uniform convergence and smoothness near that circle. Taking $t\to\infty$ proves (9).

## 5. The sharp distinction at zero

Put $r_0=\operatorname{dist}(s,E)$, zero for $s\notin M$. On $M$, $A=0$ in the disk $r<r_0$ and $A>0$ almost everywhere else. Indeed if the open disk of radius $r$ about $s$ meets $E$ and contains no boundary point, the whole disk lies in $E$. For such a radius any point of $M$ on its circle is a nearest point of $M$ to $s$, which costs only one radius. Otherwise the disk contains a boundary point and has positive $\mu$-mass, since the support of $\mu$ is all of $\partial M$ by the minimum principle for $G$. Use (7).

In fact, for each $0<r<r_0$, the entire $H$ mass tends to the literal coefficient of index zero. We have $p\to0$ uniformly there and $O(0)=\exp\langle\log\sqrt{1+|p|^2}\rangle\to1$. For any $N_n\ge1$ with $N_n/d\to0$, the upper bound follows by first projecting on $[0,\epsilon]$ and taking $\epsilon\downarrow0$ in the limiting measure. Hence
$$
          \int_0^R 2r\,dr\sum_{0\le j<N_n}|H_j|^2\longrightarrow r_0^2 .
$$
For $s=0$, $|z|\le1/4$ preserves the invariant dynamical disk of radius $1/2$, and positive real $z>1/4$ escapes. This gives the claimed $1/16$.

For $X$, the limiting atom at zero is exactly $a$. Indeed $F=0$ almost everywhere on $M$ and $F$ is a nonconstant holomorphic function on $E$. Otherwise its limit at infinity forces $F=1$ and $\Lambda=1/(z-s)$. The first two moments of $\mu$ would be $s,s^2$, whereas they are $-1/2,1/2$. These follow by expanding
$\log\Phi(z)=\log z+1/(2z)-1/(4z^2)+O(z^{-3})$
using $Z_2=z^2+z$. All later corrections to the normalized logarithm are $O(z^{-3})$. Thus $2\Re F$ has nonvanishing gradient off isolated points of $E$ and gives an absolutely continuous pushforward there by local coordinates. In particular $X$ has no other limiting atom.

For (1), $1/(1+|p|^2)$ tends strongly in $L^2$ to $\mathbf1_M$, so its projection tends to $\mathbf1_M$ by exhaustion of the Fourier basis. The term $p^2/(1+|p|^2)$ gives no limiting mass to this projection by the same shrinking-interval upper bound as for $H$, since its limiting measure comes from $E$ alone and has no atom at zero. This proves (1), including strong $L^2$ convergence of the projected functions. The unimodular replacement $Y=(1+p)/(1+\bar p)$ differs from $X$ by $o(1)$ in $L^2$ by bounded convergence, assigning arbitrary unit values at its singularities. The assertion about second moments does not extend to $Y$.

## 6. What survives when the columns are separated

Even the two columns **separately** give half the exact value in (6). To see the cancellation for general $p,q$, write $t=\log r$, let $\mathcal L$ be the angular multiplier $|j|$ and put $\mathcal E(r)=\langle g\mathcal Lg\rangle$. Thus $\Re W=\mathcal Lg$. Let $\mathcal T_1,\mathcal T_2$ use just the corresponding column in the signed sum of (5). Then
$$
 \begin{aligned}
 \mathcal T_1-\mathcal T_2
   &=\langle(C_{11}-C_{22})(\operatorname{tr} C-1)\rangle\\
   &=-4\langle\partial_tg\,\mathcal Lg\rangle
    =-2\partial_t\mathcal E .
 \end{aligned}                                                      \tag{10}
$$
Both endpoint energies vanish, by the smooth estimates in §2 after removal of the angular constant. This proves the assertion.

For the original $q=1$, the missing information becomes visible on **rows**. Write $\mathcal R_1,\mathcal R_2$ for the signed sums with the corresponding row. Because $T=u^dH$, shifting indices gives exactly
$$
   \mathcal R_2-\mathcal R_1
     =\mathcal T_1-\mathcal T_2+4\sum_{j\ge0} x_j |H_j|^2 .           \tag{11}
$$
The last term, divided by four and integrated with $2r\,dr$ up to $R$, tends to
$$
                      L(s)=\int_M A\,dm .
$$
These moments suffice to get $a$. Let $\mathbb E_b$ average $s$ over the projection to the plane of normalized surface measure on the sphere of radius $b$ in three real dimensions. For $b\ge2$,
$$
         \boxed{\displaystyle
            (4\mathbb E_b-10\mathbb E_{2b}+4\mathbb E_{4b})L=a.}      \tag{12}
$$
Indeed each real orthogonal projection is uniform on $[-b,b]$ by the area of a spherical strip. For distinct $z,\xi$ in the disk of radius two put $h=(|z|^2-|\xi|^2)/(2|z-\xi|)$. Then $|h|\le b$, and the average of the first kernel in (7) is exactly
$$
      \frac{(b+h)^2}{2b|z-\xi|}.
$$
The displayed combination of averages leaves $-2h/|z-\xi|=1-2\Re(z/(z-\xi))$. On integrating first against $\mu$ this gives one almost everywhere on $M$. All the kernels are integrable by the local integrability of $1/|z-\xi|$, uniformly for bounded centers.

There is one more possible cancellation to check. In (10) let $p=Z_n/k$ with variable positive $k$. Then
$$
    d\,\partial_{\log k}g=|H|^2-1,\qquad
    -\frac d2\,\partial_{\log k}\mathcal E
       =-\langle |H|^2\Re W\rangle=\sum_{j\ge0}x_j|H_j|^2 .
$$
The last identity follows by differentiating $H=1/O$ in the angular variable. Consequently the derivative of (10) gives the radial **derivative** of the unknown first moment. The integrated column difference against $2\,dr/r$ still vanishes identically. Recovering the integral against $2r\,dr$ from that one number would lose the required radial information.

For example, the balance in (2) and the separate column balances at the origin are unchanged for $p=(z/b)^d$ for any $b>0$. In this case $X$ has just the modes $0,2d$, and the limit in (1) for $R>b$ is $b^2$. Thus these exact evaluations at zero do not fix the selected part even among polynomial families. Equations (1) and (12) still lack an independent evaluation in the required finite class.

## 7. Two centers already suffice, uniformly at finite degree

For $d\ge4$, let $w_n=(1+|p|^2)^{-1}$, $a_n=\int_{\mathbb C}w_n\,dm$, and define the genuine first moment over the whole plane by
$$
   L_n(s)=\int_0^\infty 2r\,dr\sum_{j\ge0}x_j|H_j|^2 .
$$
For $b>0$,
$$
 \boxed{\displaystyle
     2L_n(2ib)-4L_n(ib)\ \nearrow\ a_n\qquad (b\to\infty),\qquad
       0\le a_n-2L_n(2ib)+4L_n(ib)\le C/b.}                          \tag{13}
$$
The bound is independent of $n$. Thus one may take any $b_n\to\infty$ and get $a$ in one limit, since $a_n\to a$ by dominated convergence. Also $2L(2ib)-4L(ib)\nearrow a$ with the same error bound after increasing $C$.

Here is a direct proof. The potential of $\mu_{g_n}$ is $g_n$ up to an additive constant, either by the factorization of $p(z)-v$ averaged over the target density in §1, or by Green's identity. Thus (7) holds also with $F_n,W_n,\mu_{g_n}$ in place of their limits and correspondingly defined $A_n,B_n$. Put $z-\xi=\ell e^{i\alpha}$ and $h=(|z|^2-|\xi|^2)/(2\ell)$ as before. Then
$$
  -\Re W_n=\tfrac12(A_n+B_n-1)
     =\int\frac{|h-\Re(s e^{-i\alpha})|}{\ell}\,d\mu_{g_n}(\xi)
                -\frac12 .
$$
Integrate this against $w_n\,dm$ to get $L_n(s)$ by §6.

Reflection symmetry permits averaging the centers $\pm ib$, replacing the absolute value by $\max(|h|,b|\sin\alpha|)$. With $x=|h|,\ y=b|\sin\alpha|$, the difference from $a_n$ in (13) has numerator
$$
        4\max(x,y)-2\max(x,2y)
$$
over $\ell$. This numerator decreases to zero except for the null directions $\sin\alpha=0$, and it is at most $2x\mathbf1_{\{y\le x\}}$. Now $x\le|\xi|+\ell/2$. Integrate in polar coordinates around $\xi$, so the $\ell$ in the denominator cancels. The angular fraction selected is at most $C(|\xi|+\ell)/b$. For $\ell\le 4+2|\xi|$ use $w_n\le1$. For larger $\ell$ use $w_n\le C\ell^{-8}$. The result is bounded by $C(1+|\xi|)^3/b$.

Indeed $|Z_n(z)|\ge 2(|z|/2)^d$ for $|z|\ge2$ by induction. This gives $w_n\le C(1+|z|)^{-8}$ uniformly for $d\ge4$ by using the power bound for $|z|\ge4$. Also all preimages of $v$ under $p$ have modulus at most $C(1+|v|)^{1/4}$, so $\int(1+|\xi|)^3\,d\mu_{g_n}$ is uniformly bounded by §1. The same estimates without the angular restriction prove absolute integrability in the formula for $L_n(s)$ at each fixed $s$. For $L(s)$ replace $w_n,\mu_{g_n}$ by $\mathbf1_M,\mu$ and use $F=0$ almost everywhere on $M$. This proves (13). It removes integration over the centers in (12) but does not evaluate the first moments themselves.
