# Observing a critical orbit between its endpoints

Informal argument for review, December 30, 2026. In [CenterGreen](CenterGreen.md) the roots $z_i$ of $P_n(c)=f_c^n(c)$, $f_c(z)=z^2+c$, represent orbits returning to zero. We will keep the root and the orbit value $P_j(z_i)$ when both $j$ and $n-j$ grow. At the scale
$$
                \lambda=t\,2^{n-j},\qquad t>0,
$$
the second coordinate has a limiting law given by a Green function in the dynamical plane. It remembers which point of a neutral cycle the critical orbit approaches from the attracting side. We use no assumption on local connectivity of quadratic Julia sets.

## 1. The law

Take $j\to\infty$, $n>j$ and $n=o(2^{n-j})$. An example is $n=2j$. For an attracting component $H$ of period $p$, assume that the residue of $j$ modulo $p$ is eventually fixed. To work with all components simultaneously take, for instance, $j=k!$. Write $g:\mathbb D\to H$ for the inverse multiplier and
$$
             \chi(u)=\lim P_j(g(u)).
$$
This is a point of the attracting cycle, with locally uniform convergence. Write $c=g(\zeta)$ and $x=\chi(\zeta)$ for the radial values at a point $\zeta$ on the circle. They exist for almost all $\zeta$ by boundedness. Then $f_c^p(x)=x$ and $(f_c^p)'(x)=\zeta$. Define
$$
        q_c(y)=\lim_{k\to\infty}2^{-k}\log^+|f_c^k(y)|,\quad
        \mu_c=\frac{\Delta q_c}{2\pi},\quad
        \Omega_t(c)=\{y:q_c(y)<t\}.
$$
For $c\in M$ this is a Jordan disk with analytic boundary. The function $q_c$ is zero on the filled Julia set $K_c$. We use the probability
$$
       d\nu_{c,x,t}(y)=\frac{G_{\Omega_t(c)}(x,y)}t\,d\mu_c(y).        \tag{1}
$$
Indeed $t-q_c$ is the Green potential of $\mu_c$ in this disk.

Choose $f:\mathbb D\to E_n=\{|P_n|<e^\lambda\}$ as in [CenterGreen §4](CenterGreen.md#4-observing-the-roots-from-one-component), so $f\to g$ locally uniformly. Set $u_i=f^{-1}(z_i)$, $\ell(u)=1-|u|^2$ and $Y=P_j\circ f$. With $\sigma$ probability length on the circle,
$$
 \boxed{\displaystyle
       \sum_i\frac{\ell(u_i)}{2\lambda}\delta_{(u_i,z_i,P_j(z_i))}
       \longrightarrow
       d\sigma(\zeta)\,\delta_{g(\zeta)}(dc)\,d\nu_{c,\chi(\zeta),t}(y).}   \tag{2}
$$
On the circle itself there is a different law,
$$
       (\zeta,f(\zeta),Y(\zeta))_*\sigma
        \longrightarrow d\sigma(\zeta)\,\delta_{g(\zeta)}(dc)\,
                           d\omega_{\Omega_t(c),\chi(\zeta)}(y),       \tag{3}
$$
where $\omega$ denotes ordinary harmonic probability from the indicated point. In (3) the limiting support in $y$ is at height $t$. In (2) it is at height zero.

The pair counts in [CenterGreen (7)](CenterGreen.md#5-the-joint-distribution-and-all-singular-values) also admit the marks $P_j$ on the two roots. Multiply the measure for each component there by the **product** of the two conditional probabilities in (2), one for each endpoint. This follows by exactly the same separated-support argument with (2) replacing the unmarked convergence. The upper bound on omitted mass is unchanged.

## 2. Boundary disintegration

We use $dm=dA/\pi$. For parameters in $|c|\le4$ the telescoping estimate gives
$$
     \left|q_c(y)-2^{-k}\log^+|f_c^k(y)|\right|\le C2^{-k}.
$$
In particular $q_c(y)$ is jointly continuous. It is pluriharmonic on its positive set by local uniform convergence of the logarithms once the orbit has escaped. Define on the closed disk
$$
        V=\frac{q_f(Y)}t,\qquad S=\lambda^{-1}\log|P_n(f)|.
$$
Thus $|V-\max(S,0)|\le C/\lambda$ and $V$ tends uniformly to one on the circle. The functions $Y$ are uniformly bounded on the closed disk, since $q_f(Y)\le t+O_t(1/\lambda)$. They converge locally uniformly to $\chi$ by attraction. The uniform Dirichlet bound for $f$ gives strong $H^2$ convergence. For $Y$ we use weak $H^2$ convergence of every fixed power $Y^l$.

Take any subsequential weak limit on the left of (3). Strong convergence for $f$ gives its first two coordinates. Given $\zeta$, the conditional law of $y$ is supported on $q_c(y)=t$ and its holomorphic moments of every order $l\ge0$ are $\chi(\zeta)^l$ by the weak convergence. These moments determine probability on this Jordan curve. For example take a Riemann map to the disk taking $x$ to zero, approximate its powers uniformly by polynomials on the closed domain and use Fourier uniqueness on the circle. Thus the conditional law is the harmonic measure, proving (3).

## 3. The derivative measure

Under the map $(u,f,Y)$ the measures $\ell |Y'|^2 dm$ have uniformly bounded masses by the identity
$$
     \frac14\int_{\mathbb D}\ell\,\Delta h\,dm
               =\int_{\mathbb T}h\,d\sigma-\int_{\mathbb D}h\,dm,      \tag{4}
$$
applied to $h=|Y|^2$. Here and below $\Delta$ is the real Laplacian. Their limit on $|u|<1$ is given by local convergence, hence lies in $q_c(y)=0$. We claim that on the boundary $|u|=1$ the limit is
$$
         2d\sigma(\zeta)\,\delta_{g(\zeta)}(dc)\,
             G_{\Omega_t(c)}(\chi(\zeta),y)\,
             \mathbf1_{\Omega_t(c)}(y)\,dm(y).                       \tag{5}
$$

To prove this take a smooth test $h(u,c,y)$ and apply (4) to $h(u,f,Y)$. By the chain rule the term with two factors from $Y'$ is exactly $|Y'|^2\Delta_y h$. All other terms have no boundary mass. Indeed
$$
     \int_{r<|u|<1}\ell (1+|f'|^2)\,dm=O(1-r^2)
$$
by the common area bound. A mixed term with $Y'$ is then small by Cauchy–Schwarz. Subtract the identity for $(u,g,\chi)$ from the limit along any weakly convergent subsequence. For $(g,\chi)$ the identity follows by radial dilation, using (4) or Parseval to get strong convergence of the dilated derivatives in $L^2(\ell\,dm)$. All open-disk terms cancel. For a boundary part $\tau$ of the derivative measure, (3) gives
$$
 \begin{aligned}
 \frac14\int \Delta_y h\,d\tau
 &=\int_{\mathbb T}\left[
   \int h(\zeta,c,y)d\omega_{\Omega_t(c),x}(y)-h(\zeta,c,x)
                          \right]d\sigma(\zeta)\\
 &=\frac12\int_{\mathbb T}\int_{\Omega_t(c)}
          G_{\Omega_t(c)}(x,y)\Delta_y h(\zeta,c,y)\,dm(y)d\sigma(\zeta).
 \end{aligned}
$$
The tests $\Delta_y h$ include polynomials in all real coordinates since the planar Laplacian is onto on polynomials, for instance by integrating in $y,\bar y$ successively. This proves (5).

## 4. Passing through the logarithmic poles

For any smooth $h$ as above put $F=h(u,f,Y)$. The left side of (2) tested at $h$ is $\tfrac14\int \ell F\Delta S\,dm$, in the distributional convention $\Delta\log|u|\,dm=2\delta_0$. We claim
$$
             \int \ell F\Delta(S-V)\,dm=o(1).                         \tag{6}
$$
We use a stability estimate. For bounded continuous subharmonic functions $W_1,W_2$ of absolute value at most two, put $D=W_1-W_2$ and suppose $\|D\|_\infty\le\delta\le1$. Then
$$
        \int\ell|\nabla D|^2dm\lesssim\delta,\qquad
        \left|\int \ell F\Delta D\,dm\right|\lesssim_h\sqrt\delta.    \tag{7}
$$
Indeed (4) bounds the integral of $\ell\Delta(W_1+W_2)$. Apply it also to $D^2$, using $\Delta(D^2)=2|\nabla D|^2+2D\Delta D$. For the second bound use (4) on $DF$, then subtract the terms with $D\Delta F$ and $2\nabla D\cdot\nabla F$. We have
$\int\ell(|\nabla F|^2+|\Delta F|)dm=O_h(1)$ by (4) on the squares of the holomorphic coordinates, so Cauchy–Schwarz suffices. These estimates hold first in the smooth case. For the continuous case one can dilate slightly inward and mollify, maintaining the bounds, then use weak lower semicontinuity and distributional convergence on compacta. The positive measures $\ell\Delta W_i\,dm$ have convergent total masses as well, by (4) for continuous subharmonic functions. This last formula follows by applying the smooth identity on smaller disks and increasing their radii to one with weights $(r^2-|u|^2)_+$.

Now set $S_*=\max(S,-20n/\lambda)$. Estimate (7) applies to $S_*,V$ since their uniform difference is $O(n/\lambda)=o(1)$. The remaining difference $S-S_*$ has support compact in the disk. Move its Laplacian onto $\ell F$, which gives no boundary term. On writing $c=f(u)$, $\phi=f^{-1}$, the absolute value of the error is at most
$$
       \frac{C_h}{\lambda}\int_{|P_n(c)|\le e^{-20n}}
       (-20n-\log|P_n(c)|)
       (1+|\phi'(c)|^2+|P_j'(c)|^2)\,dm(c).
$$
This follows by the chain rule, or by moving both derivatives in the $c$ coordinate. On this set the orbit up to time $n$ is bounded by two, giving $|P_j'|\le 2\cdot 4^j$. A disk of radius $6^{-n}/8$ around each such $c$ lies in $E_n$, since the discrepancies from the original orbit under a perturbation $\eta$ are bounded by the recursion $b_0=|\eta|$, $b_{k+1}=5b_k+|\eta|$ while $b_k\le1$. Thus $|\phi'|\le 8\cdot6^n$ by Cauchy. The integral of the log factor alone is $O(16^n e^{-40n})$ by the small-value estimate of [CenterGreen §2](CenterGreen.md#2-the-center-charges). This proves (6).

## 5. Identification on the zero level

For small $\epsilon>0$ let $\rho_\epsilon$ be a smooth probability density supported in $(\epsilon,2\epsilon)$ and define
$$
      B_\epsilon(s)=\int\max(s,r)\rho_\epsilon(r)\,dr,\qquad
      Q(c,y)= B_\epsilon(q_c(y)/t).
$$
The difference $Q(f,Y)-V$ is bounded by $2\epsilon$. Both functions are subharmonic, so by (7) the replacement in (6) costs $O_h(\sqrt\epsilon)$. At fixed $\epsilon$ the function $Q$ is smooth, with derivatives supported away from the zero level. In computing $\int \ell F\Delta(Q(f,Y))\,dm$ the terms involving $f'$ have no limiting mass on the boundary as in §3. Their interior limit also vanishes since $q_g(\chi)=0$. Apply (5) to the term with $|Y'|^2$. With the factor $1/4$ from the root test the answer is
$$
        \frac12\int_{\mathbb T}\int_{\Omega_t(c)}
            h(\zeta,c,y)G_{\Omega_t(c)}(x,y)
            \Delta_y Q(c,y)\,dm(y)d\sigma(\zeta).                    \tag{8}
$$
Here $\tfrac12\Delta_y Q(c,y)\,dm(y)$ is $1/t$ times the mixture against $\rho_\epsilon(r)\,dr$ of the equilibrium probabilities on $q_c=rt$. Its integral against $G_{\Omega_t(c)}(x,\cdot)$ is $\int (1-r)\rho_\epsilon(r)\,dr$, by the potential $t-\max(q_c,rt)$ and $x\in K_c$. As $\epsilon\downarrow0$ the equilibrium probabilities converge weakly to $\mu_c$. Since the limiting Green-weighted measure in (1) has mass one, there is no loss at the logarithmic pole. More explicitly truncate $G$ at a fixed height, then use convergence of total masses to remove the truncation. This proves pointwise convergence of the inner test and a uniform bound by $\|h\|_\infty$. Dominated convergence in (8) proves (2), first for smooth tests and then for all continuous tests on the common compact support.



## 6. What the two samples agree on

After the limits (2) and (3), let $t$ decrease to zero. The two laws have the same limit, even without assumptions on landing. Fix $c\in M$, $x\in K_c$ and abbreviate $q=q_c$, $G(y)=G_{\Omega_t(c)}(x,y)$, $\omega=\omega_{\Omega_t(c),x}$, $\nu=\nu_{c,x,t}$. For smooth tests $h$ and $I=\int_{\Omega_t(c)\setminus K_c} G\,dm$ we have
$$
     \left|\int h\,d(\omega-\nu)\right|
       \le \tfrac12\|\Delta h\|_\infty I+\|\nabla h\|_\infty\sqrt I.   \tag{9}
$$
In fact, for $0<r<t$ use Green's formula on $(q-r)_+h$ and on $(q-r)_+^2$. The first Laplacian includes $h$ times the level measure $2\pi\mu_{c,r}$, and the second has no measure on the joining curve. In the limit $r\downarrow0$,
$$
 \begin{aligned}
      t\int h\,d(\omega-\nu)
        &=\frac12\int_{\Omega_t(c)\setminus K_c}
                     G(q\Delta h+2\nabla q\cdot\nabla h)\,dm,\\
      t^2&=\int_{\Omega_t(c)\setminus K_c} G|\nabla q|^2\,dm .
 \end{aligned}
$$
The second identity follows first by monotone convergence. It bounds the mixed term in the first by Cauchy–Schwarz. The measures $G\mu_{c,r}$ converge to $G\mu_c$ by the level argument of §5, their masses being $t-r$. This proves (9).

For $0<t\le1$ a common large disk majorizes all the Green functions by $\log(C/|x-y|)$. Hence $I\to0$ uniformly in $x$ for each $c$ by the vanishing area of the collar and uniform integrability of the translated logarithms. If $x$ belongs to an interior component $U$ of $K_c$, then $\omega\to\omega_{U,x}$ by kernel convergence. Indeed the normalized Riemann maps converge locally and also in boundary $L^2$ by the uniform Dirichlet bound. For $x\in\partial K_c$ the conformal radii tend to zero by Koebe's quarter theorem. In this case the maps converge to $x$ by normality and Hurwitz, again with boundary $L^2$ convergence, and $\omega\to\delta_x$. Both statements pass to $\nu$ by (9) and to the marked laws by bounded convergence.

As $t$ tends to infinity, $\nu\to\mu_c$ in total variation uniformly in $c,x$. Indeed on $\partial\Omega_t(c)$ we have $\log|w-y|=t+O(e^{-t})$ uniformly in $y\in K_c$ by the escape expansion. Consequently $G(y)=t-\log|x-y|+O(e^{-t})$ away from the pole. The integral of $\log|x-y|$ against $\mu_c$ is zero and its positive part is bounded by $\log4$, giving a total variation error $O(1/t)$.
