# A single boundary sample and three traces

Informal mathematics, December 30, 2026. Use $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $d=2^n$, $dm=dA/\pi$, $a=m(M)$. Fix $\lambda$ with $n=o(\lambda)$ and $\lambda=o(d)$, for instance $\lambda=n^2\log2$. Write
$$
     R=e^\lambda,\quad E=\{|P_n|<R\},\quad
     f:\mathbb D\longrightarrow E,\qquad B=P_n(f)/R
$$
with $f$ the Riemann map normalized at zero with positive derivative. For each $|\xi|=1$ take
$$
     P_n(z_i)=R\xi,\quad u_i=f^{-1}(z_i),\quad
     \alpha_i=1/|B'(u_i)|.
$$
The $u_i$ lie on the unit circle. These are the nodes and weights of the Clark measure of the finite Blaschke product $B$. With the convention of taking derivatives on the diagonal put
$$
        C_{ij}=\sqrt{\alpha_i\alpha_j}\,
                           \frac{z_i-z_j}{u_i-u_j}.
$$
This is the boundary version of the matrix of [CenterGreen](CenterGreen.md). For the single equation $P_n(z_i)=R$, write $J$ for the permutation of labels interchanging conjugate roots. Then
$$
 \boxed{\displaystyle
      \operatorname{tr}(CJ)\longrightarrow\frac98,\qquad
      \operatorname{tr}(C^2)\longrightarrow\frac14,\qquad
      \operatorname{tr}((CJ)^2)\longrightarrow a.}                   \tag{1}
$$
The first two numbers are independent of the full area. A control in §4 shows why neither one determines the last limit, even on adding all their fixed-polynomial versions. The matrix uses Riemann coordinates, so (1) alone is not a purely polynomial calculation.

## 1. Uniform sampling through a growing orbit time

We may also use $Y=P_j(f)$, with $0\le j\le n$ and $\lambda 2^{j-n}$ bounded. Take one or two variables $u,v$ on the unit circle. Allow a fixed polynomial in their real coordinates and those of $f$ and $Y$ at those points. In two variables we may multiply the test by at most two factors of the form
$$
          V_h(u,v)=\frac{h(u)-h(v)}{u-v}
$$
or their conjugates, with $h$ any fixed polynomial in $u,f(u),Y(u)$. In one variable allow instead one factor $V_h(u,1/u)$ or its conjugate.

Replace integration in each variable against angular probability $\sigma$ by summation with weights $\alpha_i$, using **any** boundary phases, possibly different. The error is
$$
             O(d/R)\quad\text{or}\quad O(d^2/R)                     \tag{2}
$$
in one and two variables respectively. The constants may depend on the fixed tests and the upper bound for $\lambda 2^{j-n}$. The result for polynomial tests and ordinary two-variable factors holds as well for $f$ centered at any one attracting center with multiplier normalization as in [CenterGreen §4](CenterGreen.md#4-observing-the-roots-from-one-component).

Here is a proof. The sublevels of $P_n$ above radius two are Jordan disks and all its critical values have modulus at most two, as in [CenterGreen §2](CenterGreen.md#2-the-center-charges). By reflection the critical values of $B$ lie in $|w|\le2/R$ or $|w|\ge R/2$. Across the circle $f$ continues analytically throughout the annulus
$$
                2/R<|B(u)|<R/2 .
$$
Indeed on the outside lift $RB$ through the connected unbranched degree $d$ cover given by $P_n$ over $|w|>2$ with infinity removed. The winding on the generator is $d$. The lift is selected by the values on the unit circle and agrees locally there by regularity. The annulus is the union of the two reflected collars and the circle. It avoids zero and infinity by $|B(0)|\le2/R$.

In this annulus $1/2<|u|<2$ eventually. Indeed the image under $f$ of $|u|\le1/2$ lies in a compact part of the fixed attracting component by kernel convergence. Also $|f|\le4$ eventually by escape, since $|P_n(f)|\le R^2/2$. The dynamical escape rate at $P_j(f)$ is at most $2^{j-n}(2\lambda+C)$ by telescoping, so $Y$ too is bounded. Reflected conjugate factors use $\overline{h(1/\bar u)}$ and have the same bounds. In the one-variable factor $B$ has real coefficients, so $u\mapsto1/u$ preserves the annulus. Divided differences extend holomorphically on the diagonal.

For an integer $k$, the $k$th phase moment of the one-variable sum, using the multiplier $\xi^k$, is the integral of the test times $B(u)^k\,du/(2\pi i u)$ on the unit circle. This is angular substitution since $|B'|$ is the angular derivative. In two variables take the same formula in each variable separately. Move the variable of index $k$ to
$$
      |B|=4/R\ \ (k>0),\qquad |B|=R/4\ \ (k<0)
$$
and leave it on the circle if $k=0$.

At a point of any such contour put $s_u=|B(u)/B'(u)|$. Over the disk of radius $|B(u)|/8$ about $B(u)$ the inverse branch exists and is univalent. Its image contains a disk of radius $c_0s_u$ about $u$ by Koebe, and lies in the annulus. Thus $s_u=O(1)$. On a pair of these contours
$$
                  |V_h(u,v)|\lesssim 1/\max(s_u,s_v).
$$
If the points are closer than $c_0\max(s_u,s_v)/2$ use Cauchy on the larger disk, otherwise use boundedness. Reflected conjugate factors satisfy the same estimate since reflection changes a divided difference by a bounded monomial factor and replaces the function by its reflection. For the one-variable factor use the disk at $u$.

On each branch $|du|=s_u |d\arg B|$. These factors absorb the inverse bounds just obtained, including the two-factor case since $s_us_v\le\max(s_u,s_v)^2$. Summing over branches gives bounds $C d (4/R)^{|k|}$ in one variable and $C d^2 (4/R)^{|k|+|l|}$ in two variables. The constant coefficient is exactly the angular integral. Sum the other bounds, using continuity of the phase sums and Fourier uniqueness, to prove (2).

## 2. Evaluation of the traces

Take $\xi=1$. The matrix $C$ is symmetric, $J C J=\bar C$ and $CJ$ is Hermitian. Consequently
$$
   \operatorname{tr}((CJ)^2)=\sum_{i,j}|C_{ij}|^2
                =\int_{\mathbb T^2}|V_f|^2 d\sigma d\sigma+O(d^2/R)
                =m(E)+O(d^2/R)
$$
by (2) and Parseval. This squared norm formula holds for every phase. Its diagonal part tends to zero uniformly. Indeed $\alpha_i^2|f'(u_i)|^2=|R/P_n'(z_i)|^2$. The inverse branches of $P_n/R$ on $|w-\xi|<1/2$ have disjoint images in $\{R/2<|P_n|<3R/2\}$, whose area tends to zero by escape. Submean for their squared derivatives proves the assertion. Since $m(E)\to a$, this gives the last claim in (1) without any exceptional-set input.

For a polynomial $p$ let $C^p$ denote the divided-difference matrix using $p(z_i)$ in place of $z_i$, with the same weights. The two other tests are
$$
 \begin{aligned}
    \operatorname{tr}(C^p C^q)&=(p\circ f)'(0)(q\circ f)'(0)+O_{p,q}(d^2/R),\\
    \operatorname{tr}(C^pJ)&=\frac{p(f(1))-p(f(-1))}2+O_p(d/R).
 \end{aligned}
$$
Indeed $V_{p\circ f}(u,v)V_{q\circ f}(u,v)$ is holomorphic in both variables, so its circle average is the value at zero. For $V_{p\circ f}(u,1/u)$ the constant term is the sum of the odd Taylor coefficients of $p\circ f$. Now $f'(0)\to1/2$ by kernel convergence to the main chart $g(u)=u/2-u^2/4$. By reality and univalence $f(1)$ and $f(-1)$ are the right and left endpoints on the real axis. These converge to $1/4,-2$ by escape and $M\cap\mathbb R=[-2,1/4]$. This proves (1).

## 3. Marks on the same list

Under the hypotheses of [MiddleOrbit](MiddleOrbit.md) take $\lambda=t2^{n-j}$. For each fixed attracting chart $H$ use the corresponding $f$ and write $Y=P_j(f)$. Then uniformly in $\xi$,
$$
      \sum_i\alpha_i\delta_{(u_i,z_i,P_j(z_i))}
         \longrightarrow
            d\sigma(\zeta)\,\delta_{g_H(\zeta)}(dc)\,
               d\omega_{\Omega_t(c),\chi(\zeta)}(y).
$$
This follows from (2) on polynomials, approximation on a common compact set, and [MiddleOrbit (3)](MiddleOrbit.md#1-the-law). In particular $P_n=R$ works without any phase averaging.

Both conclusions of [CenterGreen (7)](CenterGreen.md#5-the-joint-distribution-and-all-singular-values) apply to the boundary matrix as well. The law on pairs has independent marks from these harmonic probabilities given its two endpoints. Indeed the weights in different disk coordinates change by the derivative modulus of the transition, compensating exactly for the change of the squared denominator. The separated-chart proof there applies unchanged, with total squared norm now supplied by §2.

The odd-coefficient calculation gives an elementary number even for some growing-degree functions. For the original chart based at zero and $\xi=1$, replace $p$ in $C^p$ by $p(c)=(1-4c)P_j(c)$. Then
$$
              \operatorname{tr}(C^pJ)\ \longrightarrow\ -9\cosh t.    \tag{3}
$$
The right endpoint contribution vanishes by boundedness of $Y$. The left endpoint has $c=f(-1)\to-2$ and $y=P_j(c)>0$ for $j\ge1$ since $c<-2$. We have $q_c(y)\to t$ by the orbit estimate on this level. The positive real solution of $q_{-2}(y)=t$ is $2\cosh t$ because $z+1/z$ conjugates squaring to the map at $-2$. Formula (2) applies to this test in the two coordinates $c,Y$, giving (3).

## 4. What is still missing

For comparison take real $|\delta|<7/384$ and
$$
           f_\delta(u)=\frac{u}{2(1+7u/8+u^2/8)}+\delta(u^2-u^4).
$$
The first summand has divided difference of modulus at least $7/64$ on the closed disk, since the numerator after division contains $1-uv/8$ and both denominator factors have modulus at most two. The perturbation has divided difference bounded by $6|\delta|$. These maps are univalent, have derivative $1/2$ at zero and real endpoints $1/4,-2$.

Use $B(u)=u^d$ and $z_i=f_\delta(u_i)$ with $u_i$ the $d$th roots of unity. The sums converge by ordinary quadrature on the circle. Both evaluated traces in §2 have the same limits for every pair of fixed polynomials as for our original maps. Yet the reflected square has limit
$$
          m(f_\delta(\mathbb D))=m(f_0(\mathbb D))
                                   +\frac7{128}\delta+6\delta^2
$$
by the second and fourth coefficients $-7/16,-231/1024$ of $f_0$ and Parseval.

We can also match (3). Write $f_n$ for the original normalized Riemann map. Replace $f_\delta$ by $f_{\delta,n}=f_\delta+A_nu^2+B_nu^3$, where $A_n\pm B_n=f_n(\pm1)-f_\delta(\pm1)$. These coefficients tend to zero. The derivative at zero, limiting area and univalence for all large $n$ are preserved. On $6/7\le |u|\le7/6$ both $f_{\delta,n}(u)$ and $f_{\delta,n}(1/u)$ are uniformly bounded and holomorphic throughout a larger annulus. The divided difference
$$
      V_{(1-4f_{\delta,n})P_j(f_{\delta,n})}(u,1/u)
$$
is bounded there by $\exp(C2^j)$, by iterating on a slightly larger annulus and applying Cauchy near $u=\pm1$. Its average on the $d$th roots differs from its constant term by $O(\exp(C2^j-d\log(7/6)))=o(1)$, by Laurent expansion and $2^j=o(d)$. Its constant term agrees exactly with that of the actual chart by the endpoints, so the limiting trace is again (3).

These controls change the relation $P_n(f)=RB$ while retaining the two families of evaluated fixed-polynomial traces and the moving test (3). Any evaluation by these traces needs additional information from the full relation.
