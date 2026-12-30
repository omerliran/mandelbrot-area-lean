# A scalar potential for the critical metric

Informal mathematics for review, December 30, 2026. For $P=P_n$ given by $P_0(z)=z$, $P_{n+1}=P_n^2+z$, put $d=2^n$ and choose $R=d$ for large $n$. Let $\phi$ map the unit disk conformally onto $U=\{|P|<R\}$ with $\phi(0)=0$. For small complex $t$ move the roots by
$$
                      P(z)+t R z=0
$$
and let $N_t$ be the monic polynomial with roots $\phi^{-1}(z)$ at the moving roots, counting multiplicities. The domain and the coordinate $\phi$ stay **fixed** in this variation.

For any monic $N$ with all roots in the unit disk, let $D=N^*$, where $p^*(v)=v^d\overline{p(1/\bar v)}$ for $\deg p\le d$. Take the finite Blaschke product $B=N/D$ and the scalar
$$
 \Phi(N)=\sum_{B'(c)=0,\ |c|<1} \log|B(c)|-\log|\operatorname{disc} N|. \tag{1}
$$
Count critical points with multiplicity and extend the difference through multiple zeros as below. We obtain
$$
     \boxed{\displaystyle
          \frac{|M|}{\pi}=\lim_{n\to\infty}
             \left.\partial_t\partial_{\bar t}\Phi(N_t)\right|_{t=0}.}  \tag{2}
$$
Here the derivative extracts $t\bar t$ with no factor of two. The critical product is a function of moving disk zeros. Replacing it by the product of the critical values of the physical polynomial would give a vanishing mixed derivative away from its zeros.

The final [two-level formula in §8](#8-eliminating-the-auxiliary-twist) uses only algebraic operations and a limit. It extracts the coefficient of $d^{-4}$ in a product comparing the actual levels $n$ and $n+1$ in one disk chart. No finite evaluation of this coefficient is known here.

The proof first identifies the mixed derivative in arbitrary coefficient directions. It then controls the difference between two interpolation operations, one at the centers and one at the critical points. Write $dm=dA/\pi$ and $d\sigma=d\theta/(2\pi)$ on the circle.

## 1. Regularization at multiple zeros

Let $a_i$ be the zeros of $N$. For distinct $a_i$, Green's second identity on the disk for $\log |B|$ and $\log |B'|$ gives
$$
    \sum_{B'(c)=0,\ |c|<1} \log|B(c)|
      =\sum_i \log|B'(a_i)|
            -\int_{\mathbb T}|B'|\log|B'|\,d\sigma .
$$
Indeed the normal derivative of $\log|B|$ on the circle is $|B'|$. One can remove small disks about the zeros of either function and take the limit, retaining multiplicities. Thus
$$
  \boxed{\displaystyle
   \Phi(N)=-\log\left|\prod_i D(a_i)\right|
                     -\int_{\mathbb T}|B'|\log|B'|\,d\sigma .}          \tag{3}
$$
The product is the nonvanishing resultant of $N,D$ (with the usual monic convention). The derivative magnitude is strictly positive on the circle, being the sum of the Poisson kernels of the $a_i$. Equation (3) is real analytic in the coefficients on the whole open set of monic polynomials with roots in the disk. This defines the continuation in (1).

## 2. The mixed derivative

For a polynomial $p$ of degree $<d$ put $h=p/D$, $h^\#=p^*/D$, so $h^\#=B\bar h$ on the circle. We have
$$
 \boxed{\begin{aligned}
 g_N(p,p)&:=\left.\partial_t\partial_{\bar t}\Phi(N+t p)\right|_{t=0}\\
 &=\sum_{B'(c)=0,\ |c|<1}\operatorname{Res}_{v=c}
                       \frac{h'(v)(h^\#)'(v)}{B'(v)}\,dv\\
 &=\int_{\mathbb D}|h'|^2dm-\int_{\mathbb T}|h'|^2/|B'|\,d\sigma .
 \end{aligned}}                                                       \tag{4}
$$
The middle line takes one residue at each distinct critical point. The last equality follows by differentiating $h^\#=B\bar h$ around the boundary and using Stokes as in [CriticalMetric §2](CriticalMetric.md). In particular the final line is unchanged if $h$ and $h^\#$ are exchanged.

For a direct proof of the first equality including all collisions, set $s_k=\sum_i a_i^k$. Then
$$
   -\log\left|\prod D(a_i)\right|=\sum_{k\ge1}|s_k|^2/k,\qquad
      \dot s_k=-\frac{k}{2\pi i}\oint v^{k-1}p/N\,dv
                       =-k\,\overline{[v^k] h^\#} .
$$
The integrals are on the unit circle. The derivative uses the argument principle and integration by parts. Power series and derivatives converge locally uniformly by moving the integration circle strictly inside, enclosing all zeros. The first term of (3) therefore has mixed derivative $\int |(h^\#)'|^2dm$. On the circle $|B'|=v B'/B$ is pluriharmonic in the coefficients, since $\log B=\log N-\log D$ locally. Its $t$ derivative at zero is $v(p/N)'$, of magnitude $|(h^\#)'|$. Thus the entropy term in (3) has mixed derivative $\int |(h^\#)'|^2/|B'|\,d\sigma$. Their difference is the same residue formula with $h$ and $h^\#$ exchanged, proving (4).

For simple critical points and distinct zeros there is another way to see the residue. Take the local logarithm
$$
          l(v,t)=\log(B(v)+t h(v))-\log(1+\bar t h^\#(v)).
$$
At a critical point continued as $c(t)$ one has $l_v(c(t),t)=0$. Consequently
$$
 \left.\partial_t\partial_{\bar t} l(c(t),t)\right|_0
       =\left.(l_{t\bar t}-l_{tv} l_{v\bar t}/l_{vv})\right|_{(c,0)}
       =\frac{h'(c)(h^\#)'(c)}{B''(c)} .
$$
Take real parts and sum. The discriminant contribution has zero mixed derivative when the zeros are distinct.

The form is nonnegative. Indeed on all primitives $h=p/D$, $\deg p\le d$, the kernel of the last line in (4) consists of the span of $1,B$. The extremal proof in [CriticalMetric §§1–2](CriticalMetric.md) applies using $R=1$, $P=B$ in the disk. The residue pairing on critical jets is nondegenerate by local division and interpolation. There are $d-1$ critical points with multiplicity, since $B'$ winds $d-1$ times on the circle by $vB'/B>0$. On shrinking all zeros radially to zero the form in the basis $v^i/D$, $0\le i\le d$, stays continuous with nullity two. At $B=v^d$ its diagonal entries are $i(1-i/d)$. In particular on coefficient directions with $N(0)=p(0)=0$, $\deg p<d$, (4) is positive definite, since $D(0)=1$, $\deg D<d$, and $N$ is monic.

## 3. Moving the zeros in a fixed domain

Let $F$ be holomorphic past the closed disk and take $N_t$ monic with roots given by $B+tF$ in the disk. For small $t$ there are $d$ roots, and $N_t$ depends holomorphically on $t$ by contour integration of the power sums. Put $p=\dot N_0$, $f=F'$ and $h=p/D$. Then
$$
                  F=h+B q,\qquad u=q'=M_B^* f ,                      \tag{5}
$$
where $q$ is holomorphic past the closed disk and $M_B$ is multiplication by $B$ on the disk Bergman space for $dm$. To see the divisibility, differentiate $B+tF=N_t V_t$. The holomorphic quotient $V_t$ is analytic also in the parameter, by evaluating it by Cauchy integration on a slightly larger circle. Here $V_0=1/D$. For the adjoint identity, $\bar B F=q+\overline{h^\#}$ on the circle. In the formula for $\int_{\mathbb D} q'\bar w\,dm$ by Stokes, the $\overline{h^\#}$ term contributes zero against $\bar w\,d\bar v$ for holomorphic polynomials $w$. Thus this integral equals $\int_{\mathbb D} f\overline{B w}\,dm$ and density gives (5).

Write $\|\,\cdot\,\|$ for the Bergman norm and $E(g)=\int_{\mathbb T}|g|^2/|B'|\,d\sigma$. The derivative along the motion of the zeros can be computed without interpolating at the critical points. We obtain
$$
     \boxed{\displaystyle
     \left.\partial_t\partial_{\bar t}\Phi(N_t)\right|_0
                =\|f\|^2-\|u\|^2-E(f-Bu).}                           \tag{6}
$$
Indeed the left side is $g_N(p,p)$ by holomorphic dependence. In the signed form $\mathcal B(g,g)=\|g\|^2-E(g)$, the relation $h'=f-Bu-B'q$ and stationarity give
$$
       \mathcal B(h',h')=\mathcal B(f-Bu,f-Bu)
                                 +\|u\|^2-\|Bu\|^2,
$$
by [CriticalMetric (1)](CriticalMetric.md) on the disk. Expand and use $\langle f,Bu\rangle=\|u\|^2$. In particular this derivative is a positive contraction as a form on $f$. The adjoint in (5) is a Bergman adjoint. For instance at $B=v^d$, $F=v+\varepsilon v^{d+1}$, we have $f-Bu=1+d\varepsilon v^d$.

## 4. A degree-independent estimate

Suppose the critical values of $B$ are in $|w|<1/2$. Then
$$
    \boxed{\displaystyle
         0\le\|f\|^2-g_N(p,p)\le C\|\bar B f\|^2}                    \tag{7}
$$
with an absolute constant. By (5) we have $\|u\|\le\|\bar B f\|$. To control the remaining boundary term define
$$
     V=\bar B F-q-\overline{h^\#},\qquad
         \partial V=\bar B f-u,\qquad
         \Delta V=4\overline{B'} f .
$$
This function is zero on the circle. Consequently
$$
      \int_{\mathbb D}|\nabla V|^2dm
              =4\|\bar B f-u\|^2\le4\|\bar B f\|^2 .
$$
Indeed the norms of the two complex derivatives agree by integration by parts, and $u$ is the orthogonal projection of $\bar B f$ to the Bergman space.

On the covering of $1/2<|w|<1$ use $w=B(v)$ as local coordinate and write $W(w)=V(v)$ on each sheet. Then
$$
     \Delta_w W=4 f(v)/B'(v),\qquad
     |\partial_{\mathbf n}W|=2|f-Bu|/|B'|\quad (|w|=1).
$$
The boundary equality uses the vanishing tangential derivative. Thus integrating $|\partial_{\mathbf n}W|^2$ over the outer circle with all sheets and normalized length gives $4 E(f-Bu)$. In these coordinates
$$
        \int|\nabla W|^2dm\le4\|\bar B f\|^2,\qquad
        \int|\Delta_w W|^2dm=16\int_{|B|>1/2}|f|^2dm
                         \le64\|\bar B f\|^2 .
$$
The first is conformal invariance of the Dirichlet integral.

For clarity, take a smooth radial vector field $X=\chi(|w|)w$ equal to zero near $1/2$ and to $w$ near one. Apply the divergence theorem to
$$
              2(X\cdot\nabla b)\nabla b-X|\nabla b|^2
$$
for the two real components $b$ of $W$. The flux on the outer circle is $|\partial_{\mathbf n} b|^2$, the inner flux is zero and the divergence is bounded by $C(|\nabla b|^2+|\Delta b|^2)$ since the Hessian terms other than the Laplacian cancel. On cutting the annulus the side fluxes cancel after summing over sheets. This proves (7).

## 5. The area and the exact cost of the missing term

Use $P=P_n$, $\phi$ as in the introduction. We have $P(\phi)/R=\lambda B$ for some unimodular $\lambda$. Use $F=\bar\lambda\phi$ in §3, giving exactly the proposed moving zeros. For $R>4$ the hypothesis of §4 holds by [DerivativeList](DerivativeList.md). Since $\|f\|^2=m(U)$, (7) becomes
$$
       0\le m(U)-g_N(p,p)
             \le C \int_U |P/R|^2\,dm
             \le C\big(4m(M)/R^2+m(U\setminus M)\big).               \tag{8}
$$
This proves (2) by [CriticalMetric §5](CriticalMetric.md) for any $R\to\infty$ with $\log R=o(d)$. The proof does not require a decomposition of $M$ into components.

## 6. A noninfinitesimal identity

In fact the entire variation, up to a real harmonic function of $t$, has a simple limiting law. For $N_t$ as in the introduction and every fixed $0<r<1/2$,
$$
 \boxed{\displaystyle
 \lim_n\left(\int_{\mathbb T}\Phi(N_{r\omega})\,d\sigma(\omega)-\Phi(N)\right)
                     =\int_M\frac{r^2}{1-r^2|z|^2}\,dm(z).}         \tag{9}
$$
The radius bound uses $U\subset\{|z|<2+o(1)\}$, by repeated escape estimates uniformly on closed sets away from $M$. This is stronger than (2) as a generating formula. It determines all radial moments. We give a finite identity also retaining the pure holomorphic terms.

For the disk situation in §3 write $\mathcal D=v\,d/dv$ on Laurent series and use brackets for the circle mean. Fix $t$ with $\|tF\|_\infty<1$. On the circle put
$$
 \begin{aligned}
    s&=|B'|,\quad x=t F/B,\quad W=1-|x|^2,\quad L=\log(1+x),\\
    Q&=P_{\ge0}L,\qquad L_-=L-Q,\qquad A=\mathcal D L_-,\\
    S&=s+A+\bar A,\quad T=sW/|1+x|^2,\quad
    \delta=A+\frac{s x}{1+x}
          =\frac{t\,\mathcal D F}{B+tF}-\mathcal D Q .
 \end{aligned}
$$
Use the power series branch and split into nonnegative and strictly negative circle frequencies. Then
$$
    L_-=\log(N_t/N),\qquad S=|(N_t/N_t^*)'|,\qquad S-T=2\Re\delta . \tag{10}
$$
The first follows by factoring $B+tF$ as in §3 and taking logs on the boundary. The monic ratio has logarithm zero at infinity, and the remaining quotient has no zeros in the closed disk. The second follows from the logarithmic derivative on the circle. Both $S,T$ are strictly positive.

Define a holomorphic function of $t$, zero at the origin, and a nonnegative remainder by
$$
  \begin{aligned}
   \mathcal H(t)&=\langle -A\log s+sQ+A Q-\delta\rangle,\\
   \mathcal R(t)&=\langle S\log(S/T)-S+T\rangle.
  \end{aligned}
$$
These terms give the exact identity
$$
 \boxed{\begin{aligned}
  \Phi(N_t)-\Phi(N)-2\Re\mathcal H(t)
    &=\int_{\mathbb D}\frac{|t f|^2}{1-|t F|^2}\,dm
           -\|Q'\|^2+2\Re\langle(\mathcal D Q)\log W\rangle
           -\mathcal R(t).
 \end{aligned}}                                                       \tag{11}
$$
Here $Q$ is continued to the disk using its nonnegative frequencies.

### 6.1. Cancellation of the mixed powers

The change of the first term in (3) is $-2\Re\langle sL_-\rangle-\langle A\bar L_-\rangle$ by the series in §2, since $[v^{-k}]L_-=-(s_k(t)-s_k)/k$. Expand the entropy using
$$
 \langle S\log S-s\log s\rangle=
    2\Re\langle A\log s\rangle
       +\langle S(\log W-L-\bar L)\rangle
       +2\Re\langle\delta\rangle+\mathcal R(t) .
$$
In $\langle S L\rangle$ only $\langle s L+A Q+\bar A L_-\rangle$ survives. Also $\langle A\bar L_-\rangle=\langle(\mathcal D L)\bar L\rangle-\|Q'\|^2$. Thus (11) reduces to
$$
 \left\langle(\mathcal D L)\bar L
       -(s+\mathcal D L+\overline{\mathcal D L})\log W\right\rangle
           =\int_{\mathbb D}\frac{|t f|^2}{1-|t F|^2}\,dm .           \tag{12}
$$
For $j>k\ge1$ the $t^j\bar t^k$ term of $(\mathcal D L)\bar L$ cancels that of $-(\mathcal D L)\log W$ pointwise, since
$$
      \frac{\mathcal D(x^j)}{j}\bar x^k
            =\frac{\mathcal D(x^{j-k})}{j-k}|x|^{2k}.
$$
The $j<k$ terms cancel after taking circle means by conjugation, since $\mathcal D$ is self-adjoint on circle Fourier series. At $j=k$ the $s$ part of $\mathcal D(x^j)$ cancels the contribution from $-s\log W$. The remaining mean is
$$
         \sum_{j\ge1}\frac{|t|^{2j}}{j^2}
                  \langle \mathcal D(F^j)\overline{F^j}\rangle
          =\sum_{j\ge1}\frac{|t|^{2j}}{j^2}\|(F^j)'\|^2,
$$
which is (12). All these expansions converge absolutely under the strict radius condition.

### 6.2. Controlling the error uniformly

Set
$$
              b=\||B| f\|^2+E(f),\qquad K=\|F\|_\infty .
$$
Assume again that all critical values of $B$ are in $|w|<1/2$. For $|t|K\le r_0<1$ we have
$$
     \|Q'\|^2+E(Q')+\mathcal R(t)\le C_{r_0}|t|^2 b .                \tag{13}
$$
Indeed put $q_j=P_{\ge0}(F^j/B^j)$ for $j\ge1$. This agrees up to a constant with $q$ in (5) for $B^j,F^j$, since $\overline{h^\#}$ has no positive frequencies. The degree-independent estimate (7) applies to $B^j$, whose extra critical points have value zero. Hence with $f_j=(F^j)'$,
$$
 \begin{aligned}
   \|q_j'\|^2+j^{-1} E(f_j-B^j q_j') &\le C\||B|^j f_j\|^2,\\
   \|q_j'\|^2+ E(q_j') &\le C j^3 K^{2j-2} b.
 \end{aligned}
$$
Here the weight for $B^j$ on the circle is $1/(js)$. Sum the norms with weights $|t|^j/j$ for the series of $Q$. Finally $T\ge c_{r_0}s$, and $\log y\le y-1$ gives
$$
  0\le\mathcal R(t)\le\langle (S-T)^2/T\rangle
                     \le C_{r_0}(|t|^2 E(f)+E(Q')) .
$$
By Stokes and Cauchy–Schwarz,
$$
       |\langle(\mathcal D Q)\log W\rangle|
         =\left|\int_{\mathbb D} Q'\,\bar\partial\log(1-|t F|^2)\,dm\right|
         \le C_{r_0}\|Q'\|\,|t|^2 K\|f\|.                            \tag{14}
$$
This term also has zero angular mean in $t$ exactly. Its second factor is radial in $t$ and the first is holomorphic with vanishing constant coefficient. Thus at every finite degree and $rK\le r_0$,
$$
 \boxed{\begin{aligned}
    0&\le \int_{\mathbb D}\frac{r^2|f|^2}{1-r^2|F|^2}\,dm
          -\int_{\mathbb T}(\Phi(N_{r\omega})-\Phi(N))\,d\sigma(\omega)\\
     &=\int_{\mathbb T}(\|Q_{r\omega}'\|^2+\mathcal R(r\omega))\,d\sigma(\omega)
         \le C_{r_0} r^2 b .                                         \tag{15}
 \end{aligned}}
$$
In the physical application $\||B| f\|^2=o(1)$ by (8) and $E(f)=o(1)$ by the submean argument of [CriticalMetric §4](CriticalMetric.md). Also $\|f\|$ stays bounded. This proves (9) by (15) and change of variables, uniformly after division by $r^2$ on compact radius ranges below $1/2$. Equations (11), (13), (14) prove the corresponding limit without angular averaging after subtraction of $2\Re\mathcal H(t)$.

## 7. Only three algebraic inputs at the actual quadratic step

Put $P=P_n$ of degree $d=2^n$ and use the single conformal chart of $U=\{|P|<d^4\}$ based at zero with positive derivative. For $\zeta\in\{0,1,\omega,\bar\omega\}$ where $\omega=e^{2\pi i/3}$, let $N[\zeta]$ have as roots, in this chart, all roots of
$$
                          P^2+\zeta z .
$$
In particular $N[1]$ uses the centers given by $P_{n+1}$. Write $\mathcal C(N)=\exp\Phi(N)$. Then
$$
  \boxed{\displaystyle
     \frac{|M|}{\pi}=\lim_{n\to\infty}
       \frac{d^{16}}3\log\left(
            \frac{\mathcal C(N[1])\,\mathcal C(N[\omega])^2}
                 {\mathcal C(N[0])^3}\right).}                        \tag{16}
$$
All three $\mathcal C$ values at every sufficiently large level are positive algebraic numbers. Thus the logarithm can also be replaced by the argument minus one, since the scaled logarithm converges.

### 7.1. A product through collisions

For any monic $N$ as before, use $m=\deg N$ in the definition of reversal, and write $C_*(v)=\prod_c(1-\bar c v)$ over the interior critical points of $B=N/D$, with multiplicities. On the unit circle
$$
          |B'|=\kappa |C_*/D|^2,\qquad \kappa>0 .
$$
Indeed the numerator of $B'$ is $N'D-ND'$, with the exterior zeros reflected from the interior, counting infinity if needed. Equivalently its product by $v^{1-m}$ is strictly positive on the unit circle and factors by the paired roots. Hence by (3) and the Poisson formula
$$
             \boxed{\displaystyle
        \mathcal C(N)=\kappa^{-m}
                       \prod_i\frac{|D(a_i)|}{|C_*(a_i)|^2}.}         \tag{17}
$$
Here $s=|B'|$ is a sum of the Poisson kernels, and the logarithms of $|D|$ and $|C_*|$ are harmonic throughout the disk. The expression is algebraic when the $a_i$ are algebraic. In our application this follows by [CriticalMetric §6](CriticalMetric.md) on the base domain, since the inverse chart evaluated at an algebraic point inside solves the algebraic equation obtained by composing $P/d^4$ with the disk map. Here we use the chart of $P$ itself. The base point zero is a regular preimage of a regular value, since $P(0)=0$ and $P'\equiv1\bmod 2$ gives odd discriminant for the monic polynomial. Matching the sheets is still part of the construction.

For the untwisted square (3) gives directly
$$
  \Phi(N_{\rm old}^2)=2\Phi(N_{\rm old})
        -2\log|\operatorname{Res}(N_{\rm old},N_{\rm old}^*)|-2d\log2,
                                                                         \tag{18}
$$
where $N_{\rm old}$ is the degree $d$ polynomial of the zeros of $P$ in this same chart. Indeed the resultant is raised to the fourth power and the circle density doubles.

### 7.2. Keeping only three phases

Apply §6 to the base polynomial $P^2$ of degree $m=2d$, radius $R=d^8$ and the chart just chosen. Its critical values have modulus at most four. Its level domains have exactly the same convergence property as in §5. As there, take $F=\bar\lambda\phi$ where $P(\phi)^2/R=\lambda B$. Then $N[\zeta]=N_{\zeta/R}$.

To control the pure terms we first show
$$
        |\Phi(N_t)|\le C d^6\qquad (|t|\le1/12).                     \tag{19}
$$
For large $n$, $U$ lies in $|z|<3$. Thus all physical zeros in this variation lie in the connected compact set $K_0=\{|P^2|\le R/4\}$ containing zero. The distance from $K_0$ to $\partial U$ is at least $c d^{-2}$. Indeed for the exterior map $Z$ of $K_0$ normalized at infinity and any $w\in K_0$, the univalent disk map $1/(Z(1/v)-w)$ vanishes at zero with derivative $(R/4)^{-1/m}$. Apply the upper growth bound for normalized univalent functions at $|v|=4^{-1/m}$. The corresponding exterior circle maps exactly to $\partial U$.

It follows that every point of $K_0$ is at hyperbolic distance $O(d^4)$ from zero in $U$. For example take a maximal separated set with separation $c d^{-2}/10$ in $K_0$, including zero. Its size is $O(d^4)$ by packing. The balls of twice this radius have connected overlap graph by connectedness and each lies in a concentric ball of five times the radius inside $U$. Each step costs bounded hyperbolic distance by Schwarz–Pick. Thus all roots $a_i(t)$ of $N_t$ satisfy
$$
                        1-|a_i(t)|\ge e^{-C d^4}.
$$
In (3) the first term now has size at most $C d^6$ by its $m^2$ factors. The Poisson sum has mean $m$ and supremum at most $2m\exp(C d^4)$, so its entropy is $O(d^5)$. This proves (19).

By (11), (13) and (14), (19) gives $|\Re\mathcal H(t)|\le C d^6$ on $|t|\le1/12$. Taking circle Fourier coefficients bounds $|[t^k]\mathcal H|\le C d^6 12^k$ for $k>0$. At radius $r=1/R$ the three equally spaced arguments leave only multiples of three. Hence after division by $r^2$ their average pure term is $O(d^6 r)=o(1)$. Again (13) and (14) cost $o(1)$ after this division. The main term divided by $r^2$ tends to $|M|/\pi$. The chart commutes with conjugation by uniqueness, so the two nonreal potential values coincide. This proves (16).

### 7.3. What a finite evaluation would still need

The base product in (16) obeys (18) exactly. The perturbations move the zeros in a common chart. Their first and second purely holomorphic variations cancel by the choice of twists. An evaluation still needs the order $d^{-16}$ relative change in the three products after this cancellation. For comparison, replacing $P$ by $z^d$ throughout gives the unit-disk answer by the same proof. The critical metric, the potential identity and the bounds alone would work for many other nested domains. The scalar remaining in (16) requires further information about the actual iteration.

## 8. Eliminating the auxiliary twist

There is a second way to cancel the unwanted terms. It uses **just the two actual successive levels** in one chart. This time take $P=P_n$, $d=2^n$, $U=\{|P|<d\}$, $\phi(0)=0$, $\phi'(0)>0$. Define the monic polynomials $N_0,N_1$ of degree $m=2d$ using the roots in this chart of $P^2$ and $P^2+z=P_{n+1}$ respectively. Put $D_i=N_i^*$, $B_i=N_i/D_i$ and let $c$ run over the interior critical points of $B_0$, counted with multiplicity. With $\mathcal C$ from (17), set
$$
   \boxed{\displaystyle
      V_n=\frac{\mathcal C(N_1)}{\mathcal C(N_0)}
                      \prod_c\left|\frac{D_1(c)}{D_0(c)}\right|^2,
       \qquad
       \lim_n d^4 (V_n-1)=\frac{|M|}{\pi}.}                         \tag{20}
$$
All factors are algebraic by the same argument as in §7.1, now using $P/d$. Neither the twist nor an angular integral occurs in (20). The chart depends on $n$, and is kept fixed for the comparison.

### 8.1. The exact linear term in the logarithmic coordinates

Use (10) with $B=B_0$, $N=N_0$, variable polynomial denoted here by $N(t)$, $R=d^2$, $P^2(\phi)/R=\lambda B$ and $F=\bar\lambda\phi$. In particular $N(1/R)=N_1$. Integration by parts gives
$$
 \begin{aligned}
    \mathcal H_0(t)
       &:=-\langle sL_-+A\log s\rangle
         =\langle L_-(\mathcal D\log s-s)\rangle
         =-\sum_c L_-(1/\bar c).
 \end{aligned}                                                        \tag{21}
$$
Use zero for $L_-(\infty)$. In fact $\mathcal D\log s-s=1+\mathcal D\log(B'/B^2)$. Here $B'/B^2$ is a constant times $\prod_c(v-c) C_*(v)/N^2$ by (17). Only $\mathcal D\log C_*$ has positive frequencies. Expanding gives (21). At $t=1/R$ this yields
$$
            \log V_n=\Phi(N_1)-\Phi(N_0)-2\Re\mathcal H_0(1/R).
$$

In the present variation,
$$
        \langle s L\rangle=\langle\delta\rangle=0,\qquad
                  \mathcal H(t)-\mathcal H_0(t)=\langle A Q\rangle .  \tag{22}
$$
Indeed change to the physical boundary with $Y=P^2$. The first mean integrates $\log(1+tR z/Y)\,Y'/Y$ against $dz/(2\pi i)$. Every positive-order coefficient has decay $O(z^{-2})$ at infinity and poles only inside. For the second, $\mathcal D Q$ has zero mean and the remaining integral has integrand $tR/(Y+tR z)$ with the same decay and all poles inside by Rouché. Substitute in the definition of $\mathcal H$.

An alternative description of the cancellation, valid for (21) even without the physical direction, is
$$
 \Phi(N(t))-\Phi(N)-2\Re\mathcal H_0(t)
      =\sum_{k\ge1}k|[v^{-k}]L_-|^2
                         -\langle S\log(S/s)-S+s\rangle .            \tag{23}
$$
This follows by expanding (3) and using $\langle S\rangle=\langle s\rangle$. The two quantities on the right are nonnegative. Their difference need not be estimated by bounding either one alone.

### 8.2. The remaining pure term is small

For all $|t|\le1/12$ and large $n$ we have
$$
       \sum_{k\ge1} k|[v^{-k}]L_-|^2\le C m |t|^2,\qquad
                    \|Q'\|\le C |t|\sqrt m/R .                       \tag{24}
$$
For the first bound, apply Parseval to $F^j/B^j$ on the circle. Its energy with absolute negative weights equals the positive part $\|q_j'\|^2$ minus the signed energy
$$
                \|(F^j)'\|^2-j\langle s|F|^{2j}\rangle .
$$
Use $\|q_j'\|\le\|(F^j)'\|$ by (5), then the triangle inequality with weights $|t|^j/j$.

For the second estimate, (5) and change of variables reduce $\|q_j'\|$ to testing the integral
$$
 \int_U (Y/R)^j u\,\overline{(z^j)'}\,dm,\qquad
      u\text{ holomorphic past }\overline U,\qquad
                     \int_U|u|^2dm=1 .
$$
Such tests suffice by density using the disk map. By Stokes this is the boundary integral of $(Y/R)^j u\,\overline{z^j}\,dz/(2\pi i)$. Use the exterior inverse $Z$ with $Y(Z(v))=R v^m$. On the annulus down to $|Y|=6$ the factor $\overline{z^j}$ has the holomorphic continuation $\overline{Z(1/\bar v)^j}$. Its magnitude is at most $3^j$ since the reflected $|Y|$ is at most $R^2/6$ and these domains are in $|z|<3$ for large $n$. Thus move the contour to $|Y|=b_0$ for $6\le b_0\le8$. All these levels are regular. By area change there exists such a $b_0$ with
$$
      \oint_{|Y|=b_0}|u|^2\,\frac{|dz|}{|Y'|}\le C .
$$
Since $\oint_{|Y|=b_0}|Y'|\,|dz|=2\pi m b_0$, Cauchy–Schwarz bounds the test by $C\sqrt m(24/R)^j$. Summation gives (24).

Consequently $|\langle A Q\rangle|\le C |t|^2 m/R$ by the two weighted norms in (24). At $t=1/R$ this is $o(|t|^2)$. Equations (11), (13), (14) and (22) give $R^2\log V_n\to |M|/\pi$, proving (20).

### 8.3. Checks and limitation

In the disk control $B=v^m$, $F=v$, take $N(t)=v^m+t v$ and put $y=|t|^2$, $b=m-(m-2)y$. Formula (17) becomes
$$
 \kappa=\frac{b+\sqrt{b^2-4y}}2,\qquad
    \mathcal C(N(t))=\kappa^{-m}
          \left(\frac{1-y}{(1-y/\kappa)^2}\right)^{m-1}.
$$
Indeed the interior critical points satisfy $v^{m-1}=-t/\kappa$. The reflected factor in (20) is one for this base, and the coefficient of $y$ in $\Phi(N(t))$ is $(m-1)/m$. This gives the disk answer in the limit. [Rational tests](check_critical_metric.py) compare the formula with (1) and its mixed derivative with (4) in degrees 2 through 24. They also test (11) through total degree eight in $t,\bar t$ with $F=v+v^2/3-v^{m+1}/5$, including positive frequencies.

The simplification in (20) uses the actual two levels. It leaves the mixed interaction between their two zero sets in the same chart. Even identical critical values for individual disk maps would not by themselves fix this relative placement. An independent asymptotic evaluation of that interaction is missing.

### 8.4. Independence of the common chart

For each old critical point $c$ use $\chi_c(v)=(v-c)/(1-\bar c v)$ and denote by $N^{\chi_c}$ the monic polynomial of the transformed roots. Then
$$
         \boxed{\displaystyle
    \log V_n=\frac1{m-1}\sum_c
             \left(\Phi(N_1^{\chi_c})-\Phi(N_0^{\chi_c})\right).}     \tag{25}
$$
Indeed the critical magnitudes are unchanged by disk precomposition, allowing a unit phase. Applying the pairwise difference formula for the discriminant to (1) gives
$$
    \Phi(N^{\chi_c})-\Phi(N)
       =-m(m-1)\log(1-|c|^2)
                    +2(m-1)\log|N^*(c)|
$$
for distinct roots, and hence for all roots by (3). Subtract and average. After any common change of disk chart, centering again at the corresponding critical point changes these coordinates only by a rotation. Thus (20) does not depend on the choice of common chart.

### 8.5. A smaller level suffices

In (20) one may use $U=\{|P|<\sqrt d\}$, replacing $d^4$ by $d^2$. In fact take $U=\{|P|<\sqrt R\}$ where $\log R=o(d)$ and $\sqrt{d(1+\log R)}=o(R)$, with prefactor $R^2$. The only change needed is to strengthen the second estimate in (24) to
$$
             \|Q'\|\le C |t|\sqrt{1+\log R}/R .
$$
At the shifted contour of §8.2, subtract $\overline{z^j}$ from the continued boundary factor and add its integral separately. By Stokes the latter is the integral over $|Y|<b_0$ and costs at most $Cj (24/R)^j$ by Cauchy–Schwarz. Put $l=\log(R/b_0)/m$. Then
$$
  \int_{\mathbb T}|Z(e^l\omega)-Z(e^{-l}\omega)|^2 d\sigma(\omega)
          \le C l ,
$$
by integrating the radial derivative and using the bounded area of the image annulus. The squared mean of the subtracted difference of powers is therefore at most $C j^2 3^{2j}l$. Also $b_0$ was chosen so the squared mean of $u(Z(v))vZ'(v)$ for $|v|=e^{-l}$ is at most $C m$, using $|Y'(Z(v)) v Z'(v)|=m b_0$. Cauchy–Schwarz bounds the difference integral by $C j(24/R)^j\sqrt{\log R}$. This proves the strengthened estimate by summation.
