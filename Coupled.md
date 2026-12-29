# Comparing the two Poisson kernels at a moving critical value

Informal calculation, December 29, 2026. I compare all angular Fourier coefficients of harmonic measure in the parameter and dynamical equipotential disks. The two infinite vectors are singular at the edge in the same way. Their difference is smooth there and vanishes. The transfer law is an exact identity of Bergman projections. At small escape height even the linear area test has two locally diverging energies. Their difference is finite. The scalar evaluation remains open.

## 1. Geometry and normalizations

Write $dm=dA/\pi$, $a=m(M)$, $G(c)=g_c(c)$ for the Green function of $M$ and $\Psi$ for the inverse of the exterior coordinate $\Phi$, with Laurent coefficients $b_k$ in
$$
               \Psi(w)=w+b_0+\sum_{k\ge1}b_k w^{-k}.
$$
Use $Z_c$ for the dynamical inverse exterior coordinate of $z^2+c$. Fix $R=e^t>1$. For $c\in\Omega=\{G<t\}$ use the two Jordan domains and boundary parametrizations
$$
\begin{array}{c|c|c}
 &\text{domain}& \text{boundary at } |u|=1\\ \hline
 M & \Omega & \Psi(Ru)\\
 T & E_t(c)=\{z:g_c(z)<t\}&Z_c(Ru).
\end{array}
$$
In either domain take harmonic measure from $c$. Both marked points are interior. In the dynamical case the critical height $G(c)/2$ stays at most $t/2$, giving holomorphic dependence on $c$ in a neighborhood of $\bar\Omega$ for the exterior maps on an annulus. One can extend the germ by finitely many inverse steps without encountering the critical point. On $\partial\Omega$, $c=\Psi(Ru)=Z_c(Ru)$ with the **same** $u$.

Write $\Gamma^M$ and $\Gamma^c$ for the Grunsky matrices of the unscaled maps, with
$$
 F_n(Z(w))=w^n+\sum_{j\ge1}\sqrt{n/j}\,\Gamma_{nj}w^{-j}
$$
for the corresponding monic Faber polynomials. Define
$$
 C_{nj}=R^{-n-j}\Gamma^M_{nj},\qquad
 T_{nj}(c)=R^{-n-j}\Gamma^c_{nj}.
$$
The matrices are symmetric, $C$ is real, and $T$ depends holomorphically on the parameter. At fixed $R$, both have operator norm uniformly less than one and exponentially decreasing entries, also for $T$ on a slightly enlarged closed parameter domain. Indeed normalize the exterior at an intermediate radius below $R$, use the Grunsky inequality, then multiply on both sides by a contracting exponential diagonal. Derivatives on $\bar\Omega$ have the same decay by Cauchy.

Use $p^i_c(t,\theta)$ for the two densities with respect to $d\omega=d\theta/(2\pi)$ at $u=e^{i\theta}$ and put
$$
 A^i_n(c)=\int \frac{u^n}{\sqrt n}p^i_c(t,\theta)\,d\omega,\qquad
 X^i_n(c)=\frac{F_n^i(c)}{\sqrt n R^n},\qquad i=M,T .
$$
In $X^T$, use the polynomial of $Z_c$. Integrating the Faber polynomial against harmonic measure gives
$$
             A^M+C\overline{A^M}=X^M,\qquad
             A^T+T\overline{A^T}=X^T.                              \tag{1}
$$
These equations determine the vectors in $\ell^2$ by strict contraction. The sequences $X$ decay exponentially locally in $\Omega$ by the Faber generating function $-\log((Z(w)-c)/w)=\sum F_n(c)w^{-n}/n$ and a contour of radius below $R$. This gives real analyticity of $A^i$ with values in $\ell^2$.

## 2. Common singular part

In an inner collar write $v=\Phi(c)/R$ and
$$
                h_n=\frac{v^n}{\sqrt n},\qquad
                k_n=\frac{v^{-n}}{\sqrt n}.
$$
Write $D=C$ or $T(c)$ and $A=A^M$ or $A^T$ respectively. If $\mathcal C$ denotes termwise conjugation then
$$
        A=h+(I+D\mathcal C)^{-1} D(k-\bar h).                       \tag{2}
$$
Indeed $X=h+Dk$ by the Faber expansion evaluated at $w=Rv$ for the two maps. The vector $k$ need not be square summable, but $Dk$ converges with all derivatives on a sufficiently thin closed collar by the exponential decay. The second term of (2) is smooth through the boundary and vanishes on it. Its derivatives of any fixed order have exponential decay in the component index. To see the last assertion, differentiate the real linear equation and use the decaying rows of $D$ on each bounded solution. The same bounds hold on compact subsets in the interior, using (1) there.

Consequently $H=A^T-A^M$ is smooth on $\bar\Omega$ into $\ell^2$ with zero boundary data. In particular $\bar\partial A^i$ has finite squared integral in this vector space. The individual $\partial A^i$ have a common unbounded component $\partial h$. Coordinatewise their signed integrals are identical:
$$
  \int_\Omega
 \left(\partial A^i_n\overline{\partial A^j_m}
       -\bar\partial A^i_n\overline{\bar\partial A^j_m}\right)dm
                   =\mathbf1_{n=m}\qquad (i,j\in\{M,T\}).          \tag{3}
$$
Here $\partial=\partial_c$ and $\bar\partial=\partial_{\bar c}$. Apply Stokes to $(2\pi i)^{-1}\oint\overline{A^j_m}\,d A^i_n$ and use the boundary values $u^n/\sqrt n$ and $u^m/\sqrt m$. For the difference $H$, this proves the equality of Gram matrices of $\partial H$ and $\bar\partial H$.

## 3. Projection

Let $\Pi$ denote orthogonal projection in $L^2(\Omega,dm)$ onto its holomorphic subspace and let $P=\partial A^M$. Then componentwise
$$
 \boxed{\quad \Pi\partial A^T=P,\qquad
        \Pi\big(\bar T P\big)=C P .\quad}                           \tag{4}
$$
In fact $P$ is holomorphic since $A^M$ is harmonic. The function $\partial H$ is orthogonal to holomorphic functions by integration by parts. To check this for an arbitrary square integrable holomorphic test one may first approximate $H$ by smooth functions supported in the interior in the first Sobolev norm, using the zero boundary values.

Differentiation of (1) gives $\bar\partial A^T=-T\overline{\partial A^T}$ and $\bar\partial A^M=-C\bar P$. Now project the conjugate of the first equality. For a holomorphic test $f$, each product $T_{nj} f$ is holomorphic and square integrable. Thus the projection ignores $\bar T\partial H$, and the conjugate of $\bar\partial H$ is also killed. This proves (4). All sums converge in $L^2$ after multiplication by the corresponding decaying rows, since (2) and the interior estimates give at most polynomial growth of the individual derivative norms.

For square-integrable holomorphic $f$ with $F'=f$, Stokes gives
$$
  V_j(f)=\int_\Omega f\overline{P_j}\,dm=\sqrt j\,[u^j]F(\Psi(Ru)).
$$
First integrate for smooth data. A primitive of finite Dirichlet integral has the required trace by mapping to the disk and approximating there. The second equation in (4) becomes
$$
  \boxed{\displaystyle
        (C V(f))_n=\sum_{j\ge1}V_j(T_{nj} f).}                     \tag{5}
$$
For polynomials $f$ of degree $m$, all $j>n+2m+2$ vanish. Indeed $T_{nj}$ is polynomial in $c$ of degree at most $(n+j)/2$, by the square-root recursion in [LogReturns](LogReturns.md). The corresponding primitive has degree below $j$ in this range. In addition $T_{nj}=0$ if $n$ and $j$ have different powers of two dividing them. For odd-even pairs use oddness of $Z_c$. For even-even pairs use $F_{2n}^c(z)=F_n^c(z^2+c)$ to obtain $\Gamma^c_{2n,2j}=\Gamma^c_{n,j}$.

## 4. A positive correction and the first row

By (1), $P=(I-C^2)^{-1}(X^M)'$. Green's formula on $\Omega$ applied to $X^M$ and its Faber boundary series gives
$$
     \int_\Omega (X^M)'((X^M)')^*dm=I-C^2,\qquad
     \int_\Omega PP^*dm=(I-C^2)^{-1}.
$$
These are matrix identities on finite vectors, then by continuity on $\ell^2$. The boundedness of the Gram operator of the first family suffices to apply $(I-C^2)^{-1}$.

Orthogonality of the corresponding derivatives gives
$$
 \begin{aligned}
 \int_\Omega\|\bar\partial A^T\|^2dm
   &=\operatorname{tr}\big(C^2(I-C^2)^{-1}\big)+\mathcal E,\\
 \mathcal E&=\int_\Omega\|\partial H\|^2dm
        =\int_\Omega\|\bar\partial H\|^2dm.                         \tag{6}
 \end{aligned}
$$
Put $Y=(\bar T-C)P$. Then $\Pi Y=0$, and
$\overline{\bar\partial H}=-Y-\bar T\partial H$. In particular
$$
             \frac{\|Y\|_{L^2}^2}{(1+\kappa)^2}\le\mathcal E
             \le\frac{\|Y\|_{L^2}^2}{(1-\kappa)^2},\qquad
             \kappa=\sup_{\Omega}\|T(c)\|<1.
$$

For $R\to\infty$,
$$
               \mathcal E=\frac1{8R^2}+O(R^{-3}).                   \tag{7}
$$
Indeed on $\Omega$, $|c|\le R+O(1)$, and $T_{11}=-c/(2R^2)$. Other entries are $O((4/R)^{(n+j)/2})$ by Grunsky at radius $2\sqrt R$, with $n+j\ge4$ on the support. Also $C_{nj}=O(R^{-n-j})$ and $\|P_j\|_2=O(1)$ uniformly. Hence $\kappa=O(1/R)$ and $Y$ differs in norm by $O(R^{-2})$ from the first row $-\bar c P_1/(2R^2)$. Since $X_1^M=(c-b_0)/R$, $\|P_1-1/R\|_2=O(R^{-4})$. The Laurent expansion gives $\int_\Omega |c|^2dm=R^4/2+O(R^3)$, proving (7). The trace term in (6) is only $O(R^{-4})$.

## 5. The area test

Substitute $f=1$ in (5). Then $V(f)=R e_1$, so
$$
 \boxed{\displaystyle m(\Omega)
       =R^2-\sum_{n\ge1}\left|\sum_{j=1}^{n+2} V_j(T_{nj})\right|^2.}   \tag{8}
$$
The inner sum equals $\sqrt n\, b_n/R^n$. In particular all the cancellations that give (5) still reproduce the full positive series in this test. The same (5) follows just by integrating (1) around $\partial\Omega$ against the differential of a primitive, since the boundary moments agree. The orthogonal error in (6) is invisible to all of (5).

In particular the transfer is specific enough to reject a translated round disk in the parameter plane with the same monic normalization. In row two the only possible index at $f=1$ is $j=2$, with $T_{22}=-c/(2R^4)$. The primitive $-c^2/(4R^4)$ forces $b_2=-1/4$ irrespective of $b_0$. This uses the quadratic dynamical map throughout. The finite tests still determine just the coefficients in the original area theorem.

A second formulation makes this obstruction precise. Define
$$
       B(c)=A_1^T(c)+\sum_{j\ge1} C_{1j}\overline{A_j^T(c)} .
$$
Then $B-(c-b_0)/R=H_1+\sum C_{1j}\bar H_j$ vanishes on the boundary and
$$
 \bar\partial B=((C-T)\overline{\partial A^T})_1,\qquad
 \int_\Omega|\partial B|^2dm=\frac{m(\Omega)}{R^2}+
                         \int_\Omega|\bar\partial B|^2dm.           \tag{9}
$$
Use (1) and Stokes as in (3). In fact the second integral on the right is $1/(8R^2)+O(R^{-3})$ by the estimate for $Y$, since $\|(C-T)\overline{\partial H}\|_2=O(R^{-2})$. Thus identifying the two harmonic extensions without this correction already fails at large heights.

## 6. A test at a parabolic contact

Already the two positive terms in (9) diverge, with a lower bound proportional to $\log(1/t)$. More precisely, set
$$
 c_*=-3/4,\quad N=\log(1/t),\quad
 L=B-(c-b_0)/R=\frac1R\left(\int\Psi(Ru)p^T_c\,d\omega-c\right).
$$
The integral follows by the first row of the Grunsky expansion. For every open neighborhood $U$ of $c_*$ and either $Q=H_1$ or $Q=L$ there are $t_0,\kappa_0>0$ such that
$$
  \boxed{\displaystyle
   \min\left\{\int_{\Omega\cap U}|\partial Q|^2dm,
               \int_{\Omega\cap U}|\bar\partial Q|^2dm\right\}
                  \ge \kappa_0 N\qquad (0<t<t_0).}                  \tag{10}
$$
It also holds for $Q=B$ by adding the bounded term. The proof uses the different angle distributions at the same marked point and the narrowing gap between two tangent disks.

### Parameter angles

Write $\xi_t(x)=\Psi(e^{t+2\pi i x})$ and use turns modulo one. The parameter rays of turns $1/3,2/3$ [land at this point](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1228.pdf#page=12). Their portions between heights zero and $t$ form a crosscut of $\Omega$. The side containing the main cardioid has the boundary arc through angle zero. Put $S=[1/3,2/3]$ and $S_0=[3/8,5/8]$.

The entire crosscut lies inside $|z-c_*|\le C_0/N$. Here we use [VelocityPairs §§2–4](VelocityPairs.md#4-from-boundary-samples-to-the-radial-velocity) at internal turn $1/2$ of the main component. Formula (11) there gives $|Y(r_j)|\gtrsim j$ for large odd $j$, with $r_j=2\pi\,2^{-j}$. Formula (6) there changes $Y$ by a bounded amount between those heights. Inverting the reciprocal coordinate gives the bound, including intermediate points on the rays.

For $c$ in the main cardioid with $\delta=|c-c_*|>2C_0/N$, the parameter harmonic probability of $S$ satisfies
$$
     p_M\ \lesssim\ \left(\log\frac{N\delta}{2C_0}\right)^{-1/2},
     \qquad
     \Re A^M_1(c)\ge-1/2-p_M/2 .                                   \tag{11}
$$
Here is a length and area argument. Map $\Omega$ conformally to the disk by $W(c)=0$. Every radial segment in the disk ending on the open image arc of $S$ pulls back to a curve crossing the crosscut. For $C_0/N<v<\delta/2$ this curve therefore meets the circle $|z-c_*|=v$. At every such meeting $|W(z)|$ is bounded below by an absolute constant. Indeed $|z-c|\ge\delta/2$, while by Koebe's quarter and growth theorems
$$
  |(W^{-1})'(0)|\le4\operatorname{dist}(c,\partial\Omega)\le 8\delta,
 \qquad |z-c|\le 8\delta |W(z)|/(1-|W(z)|)^2 .
$$
The image of the portion of the circle inside $\Omega$ therefore has length at least a constant times $p_M$, by radial projection. By Cauchy–Schwarz the squared length integrates against $dv/v$ to at most $2\pi\int_\Omega |W'|^2dA=2\pi^2$. This proves the first bound. The second just uses the cosine outside $S$.

### A separator for the linear area test

For some $\eta>0$, as $t\downarrow0$,
$$
        \sup_S\Re\xi_t\le c_*+o(1),\qquad
        \sup_{S_0}\Re\xi_t\le c_*-\eta.                            \tag{12}
$$
Any limit along $S$ lies in the closed half-limb by the two rays and continuity of $G$. In the limb away from its root, the [Yoccoz disk in Levin (8)](https://arxiv.org/pdf/0710.4406#page=7) gives a fixed multiplier $\lambda=-e^{u+iv}$ with $u>0$ and $u^2+v^2\le l u$, $l=\log 2$. Therefore
$$
 \begin{aligned}
 e^u\cos v &\ge (1+u)(1-v^2/2)\ge1+u(1-l/2),\\
 e^{2u}\cos(2v)&\ge(1+2u)(1-2v^2)
      \ge1+2u(1-l-(2l-1)^2/8).
 \end{aligned}
$$
Use $v^2\le u(l-u)\le l^2/4$, $(1+u)(l-u)\le l$ and $(1+2u)(l-u)\le l+(2l-1)^2/8<1$. Both expressions exceed one, so $\Re(\lambda/2-\lambda^2/4)<c_*$.

The central arc also stays away from $c_*$. The period-two component has multiplier $4(c+1)$. Its internal turn $1/4$ has parameter angles $86/255,89/255$ by the [floor sum](VelocityPairs.md#3-boundary-samples-at-separated-scales) with base four, starting angle $1/3$ and width $1/3$. Indeed $3\sum_{j\ge1}4^{-j}\lfloor j/4\rfloor=4/255$, with the other one-sided value $1/255$. Take either angle and its conjugate. The rays with their landing points $-1\pm i/4$, the diameter joining them, and infinity form a Jordan curve crossing the finite real line only at $-1$. Since both upper turns are below $3/8$, all of $\xi_t(S_0)$ lies on the side of the negative real ray, separated from $c_*$. Compactness now gives (12).

## 7. Complex approaches in the dynamical disks

Let $c=\lambda/2-\lambda^2/4$, $\lambda=-r e^{i\tau}$ in the open disk, so the attracting fixed point is $\alpha=\lambda/2$. Take any joint limit
$$
        r\to1,\qquad \tau=o(\sqrt{1-r^2}),\qquad t\downarrow0.
$$
For harmonically distributed exterior turns as viewed from $c$ in $E_t(c)$ I claim
$$
                 p_T(S)\longrightarrow1,\qquad
                 \liminf p_T(S_0)\ge p_*>0.                          \tag{13}
$$
Here $p_T(I)$ denotes $\int_{x\in I}p_c^T(t,2\pi x)dx$ and $p_*$ is absolute. The disks and the internal multiplier may vary at unrelated rates.

### Phase control

For every $s>0$ choose the Riemann map $B_s:E_s(c)\to\mathbb D$ by $B_s(\alpha)=0$, $B_s(-\alpha)>0$, and put $\rho_s=1/|B_s'(\alpha)|$. Under $f(z)=z^2+c$ the induced degree-two proper map is
$$
 B_{2s}\circ f\circ B_s^{-1}(z)
     =e^{i d_s} b_s(z),\qquad b_s(z)=z\frac{z-r_s}{1-r_s z},
 \qquad r_s=r\frac{\rho_s}{\rho_{2s}} .
$$
Indeed this is a Blaschke product with zeros $0,r_s=B_s(-\alpha)$, by the derivative at zero. Write
$$
 \sigma_s=\sqrt{1-r_s^2},\qquad q_s=\frac{r_s}{1+\sigma_s}.
$$
The critical point and critical value give $B_s(0)=q_s$ and $B_{2s}(c)=-e^{i d_s}q_s^2$. By Schwarz, $q_{2s}\le q_s$.

As $s\to0$ and $\lambda\to-1$, $\sigma_s\to0$. Otherwise a subsequence of the bounded inverse maps would converge on the disk to a holomorphic map taking $0$ to $-1/2$ and a point strictly inside to $1/2$. Its image lies in $K_{c_*}$ by continuity of the escape rate. This would put $-1/2$ in the interior of that filled Julia set. But at $c_*$ the second iterate in coordinates centered there is $w-2w^3+w^4$. The unbounded cubic coefficients of its iterates contradict Cauchy's estimate on any fixed disk of bounded orbits.

Consider $g(z)=B_{2s}(B_s^{-1}(z))/z$ with
$$
     g(0)=a e^{i(d_s-\tau)},\quad a=\rho_s/\rho_{2s}\ge r_s,
        \qquad g(q_s)=b=q_{2s}/q_s\le1.
$$
Schwarz–Pick gives
$$
  (a-b)^2+2ab(1-\cos(d_s-\tau))
   \le\frac{q_s^2}{1-q_s^2}(1-a^2)(1-b^2)
   \le\sigma_s(1-b).                                                \tag{14}
$$
Here $q_s^2/(1-q_s^2)=(1-\sigma_s)/(2\sigma_s)$. Since $1-a=O(\sigma_s^2)$ this implies $1-b=O(\sigma_s)$, $\sigma_{2s}=O(\sigma_s)$ and $d_s-\tau=O(\sigma_s)$ with the small choice of phase.

Take a subsequence so for each fixed $k\ge-1$, at $s=2^k t$ there are limits
$$
    a_k=\lim\frac{\sigma_{2s}}{\sigma_s},\qquad
    D_k=\lim\frac{d_s}{\sigma_s}.
$$
They satisfy
$$
      1\le a_k\le2,\qquad D_k^2\le(a_k-1)(2-a_k).                 \tag{15}
$$
Indeed $\tau=o(\sigma_s)$, and $q_s=1-\sigma_s+O(\sigma_s^2)$ gives $(1-b)/\sigma_s\to a_k-1$. Divide (14) by $\sigma_s^2$.

### Following specified turns under doubling

Let $\gamma_s(x)$ be an increasing argument lift of $B_s(Z_c(e^{s+2\pi i x}))$ of increment $2\pi$. The lift of the argument of $b_s$ is the odd function
$$
 F_s(\theta)=\theta+2\arctan(k_s\tan(\theta/2)),\qquad
 k_s=(1+r_s)/(1-r_s)\qquad(-\pi<\theta<\pi)
$$
extended with increment $4\pi$ per turn. We can take
$$
    \gamma_s(0)=O(\sigma_s^2),\qquad
    F_s(\gamma_s(x))+d_s=\gamma_{2s}(2x).                           \tag{16}
$$
To verify the branch, consider all $\lambda$ in the intersection of the unit disk with a sufficiently small disk about $-1$. For $s$ in a fixed small compact interval $[s_0,2s_0]$ the turns at zero have arguments close to zero by continuity and the real normalization. Continuity here follows from the smooth exterior collars at fixed height and the normalized disk maps. Choose $s_0$ small enough, then the multiplier neighborhood small enough, so $|d_s|$ and $\sigma_s$ are small throughout $0<s\le2s_0$ by (14) and the joint limit.

Descend by factors of two. For small $\gamma_{2s}(0)$ the two possible preimages are separated near $0$ and $\pi$. The first has size $O(1/k_s)=O(\sigma_s^2)$ by the arctangent formula. The choice is fixed by the real multiplier, since the multiplier neighborhood is connected. Thus the same small-argument bound persists, and the lift equation at zero gives it everywhere in $x$. Here (16) is used at the finitely many steps in any given calculation as $t\downarrow0$.

Starting with $x_0=1/2$, define $x_{j+1}=(1+x_j)/4$, decreasing to $1/3$. Put $g_+(x)=(x+\sqrt{x^2+4})/2$. For each fixed $j$ and $s=2^k t$ we have
$$
 \begin{aligned}
  Y_{k,j}&=\lim \frac{\pi-\gamma_s(x_j)}{\sigma_s},\\
  Y_{k,0}&=D_k,\qquad
  Y_{k,j+1}=D_k+a_k g_+(D_{k+1}+a_{k+1}Y_{k+2,j}).
 \end{aligned}                                                       \tag{17}
$$
Indeed at bounded $y$, and at $v$ in compact subsets of $(0,\infty)$,
$$
 \begin{aligned}
 F_s(\pi-\sigma_s y)&=2\pi-\sigma_s y+o(\sigma_s),\\
 F_s(2\pi-\sigma_s v)&=3\pi-\sigma_s(v-1/v)+o(\sigma_s).
 \end{aligned}
$$
These follow from $k_s=(1+r_s)^2/\sigma_s^2$. The first expansion and (16) at $1/2$ give the initial limit. At $2x_{j+1}$ use the second expansion at height $2s$, since $4x_{j+1}=1+x_j$. It gives
$$
 \lim\frac{2\pi-\gamma_{2s}(2x_{j+1})}{\sigma_{2s}}
                   =g_+(D_{k+1}+a_{k+1}Y_{k+2,j}).
$$
Apply the first expansion back at $s$ for (17). All the inversions are justified by bracketing above and below the proposed limit and using strict monotonicity.

### Why the bounds suffice

Set $m_0(x)=(3x-\sqrt{x^2+1})/2$, the minimum of $D+a x$ on the disk in (15). Define
$$
 z_0=-1/2,\qquad z_{j+1}=m_0(g_+(m_0(z_j))).
$$
Then $Y_{k,j}\ge z_j$ for all $k$ by monotonicity. We have $z_1>0$, since $m_0(-1/2)>-3/2$, $g_+(-3/2)=1/2$ and $m_0(1/2)>0$. Moreover $z_j\to\infty$. To see this, put $f_0(x)=x-m_0(x)$ and $v=g_+(m_0(x))$ for $x\ge0$. Then $v\le x+1$ and
$$
    vf_0(x)\le\frac{x+1}{2(\sqrt{x^2+1}+x)}\le\frac12,\qquad
    vf_0(v)<1/4 .
$$
Thus $m_0(v)-x=1/v-f_0(x)-f_0(v)>1/(4v)$.

Apply the same argument to the conjugate parameter. For every fixed $j\ge1$, the image under $B_t$ of the arc $[x_j,1-x_j]$ contains all arguments $\pi+\sigma_t u$ with $|u|\le z_j/2$ for sufficiently small $t$ along the subsequence. The Poisson law in the $B_t$ coordinate is based at $-e^{i d_{t/2}}q_{t/2}^2$. After this rescaling its density converges on compact sets to
$$
              \frac{2a_{-1}}{\pi(4+(a_{-1}u-D_{-1})^2)} .
$$
These densities have integral one with uniformly small tails by (15). The interval for $j=1$ has a uniformly positive mass, and $x_1=3/8$. Let $j$ tend to infinity for the other assertion. Since every sequence admits the subsequence used above, this proves (13).

## 8. The cost of the discrepancy

We first show that for some fixed sufficiently large $A$, all sufficiently small $v>0$ and $t>0$ satisfy
$$
 \Re L(c_v)\le-\epsilon,\qquad
 \Re A^T_1(c_v)\le-1/2-\epsilon,\qquad c_v=c_*+A v^2+i v            \tag{18}
$$
with a fixed $\epsilon>0$. Indeed in the joint limits of §7, (12) and (13) give $\limsup\Re L\le-\eta p_*$. The cosine on $S$ is at most $-1/2$, and at most $-1/\sqrt2$ on $S_0$. Thus the other upper limit is at most $-1/2-(\sqrt2-1)p_*/2$. Choose $\epsilon$ strictly smaller than both gaps.

If there were counterexamples for arbitrarily small $v,t$ at each sufficiently large integer $A$, choose a sequence with $A\to\infty$, $v,t\to0$ and $A v\to0$. Inverting $c=\lambda/2-\lambda^2/4$ near $-1$ gives $\lambda+1=c-c_*+O(|c-c_*|^2)$, hence $1-r=(A+O(1))v^2$ and $\tau=O(v)$. These parameters lie in the main cardioid and satisfy the joint conditions of §7, a contradiction. In particular the parabola in (18) can be taken inside that component near the contact.

Now restrict to $C_1/N\le v\le v_0$ within the range of (18). Choosing $C_1$ sufficiently large, (11) gives $\Re H_1(c_v)\le-\epsilon/2$. At each of these heights $v$, the upper $1/3$ parameter ray has a point $w_v$ with
$$
  \Im w_v=v,\qquad w_v\notin\Omega,\qquad |w_v-c_v|\lesssim_A v^2 .
$$
Indeed the ray approaches the contact in the upper half-plane. It crosses every sufficiently small positive height in a fixed small neighborhood, and its segment up to escape level $t$ has imaginary part at most $C_0/N$. It avoids the open disks of radius $1/4$ centered at $-1$ and $-1/2$. The first is the period-two component, and the second is in the main cardioid by minimizing $|\lambda/2-\lambda^2/4+1/2|$ on $|\lambda|=1$. Between the two disks near their contact, $|\Re w_v-c_*|\lesssim v^2$.

For $Q=L,H_1$ use the zero extension, which is Lipschitz for each fixed $t$. Choose a smooth cutoff supported in $U$ that is one on a smaller disk containing all these horizontal segments, taking $v_0$ small enough. On each segment the difference in values of $Q$ is at least $\epsilon/2$ in modulus. Thus by Cauchy–Schwarz the horizontal part of the Dirichlet energy of the cutoff times $Q$ is at least
$$
             c_2\int_{C_1/N}^{v_0}\frac{dv}{v^2}\gtrsim N .
$$
The two Wirtinger derivative energies of the product are equal by compact support. Differentiating the cutoff costs bounded $L^2$ norm since both $Q$ are uniformly bounded by their harmonic measure formulas. This proves (10).

This lower bound directly involves the linear coordinate in the area identity. Passing to signed quantities cancels large terms. Passing to holomorphic tests in (5) already cancels the whole zero-boundary error. Neither operation has supplied an independent evaluation of the remaining positive series in (8).

[Exact checks](check_coupled.py) exercise the finite polynomial identity (5), the disk normalization, the diagonal logarithm in §9 and the divisor coefficients in §10. They do not check the analytic limits.


## 9. What the signed trace retains

Write $\rho_D(z)$ for the conformal radius at $z$ in a simply connected domain $D$. Let
$$
 \mathcal J(U)=|\partial U|^2-|\bar\partial U|^2,\quad
 d_t=\sum_{n\ge1}\big(\mathcal J(A_n^T)-\mathcal J(A_n^M)\big),
 \qquad \mathcal T(c)=\frac{Z_c'(\Phi(c))}{\Psi'(\Phi(c))}.
$$
The prime on $Z_c$ is the exterior-variable derivative. The series defining $d_t$ converges smoothly up to the boundary by (2), taking the difference before summing. Indeed each product in a difference has one exponentially decreasing factor.

For $c\in\Omega$,
$$
 d_t=\partial\bar\partial\log
       \frac{\rho_\Omega(c)}{\rho_{E_t(c)}(c)} .
$$
For either domain, $\log\rho$ at the mark equals the harmonic average of the boundary log distance from the mark. Apply the mean formula to the logarithm of the modulus of the centered inverse Riemann map divided by the disk coordinate. The Faber generating series thus gives $t-\log\rho=\Re(X^*A)$. Write $D=C$ or $T$ as in (2). Since $X=A+D\bar A$ is holomorphic and $D$ holomorphic symmetric, direct differentiation gives
$$
 \begin{aligned}
  \partial(t-\log\rho)&=\bar A^{\mathsf T} X'
                -\tfrac12\bar A^{\mathsf T}D'\bar A,\\
  \bar\partial\partial(t-\log\rho)&=(\partial A)^*(X'-D'\bar A)
                =(\partial A)^*(I-D\bar D)\partial A
                =\sum_n\mathcal J(A_n).
 \end{aligned}
$$
The series in this calculation converge locally normally in the open parameter domain. In particular each separate density is nonnegative.

For any polynomial $P$ this gives the following time-independent test:
$$
  \boxed{\displaystyle
     \int_\Omega P\,d_t\,dm
           =\frac1{4\pi i}\oint_{\partial\Omega}P'(c)\log\mathcal T(c)\,dc
           =\frac12[c^{-1}]P'\log\mathcal T.}                        \tag{19}
$$
In particular, the mass is zero and the first moment is $1/4$. For the proof use
$$
   \int_\Omega P\,\mathcal J(U)\,dm
        =\frac1{2\pi i}\oint P\bar U\,dU
                  +\int_\Omega P'\bar U\,\bar\partial U\,dm.
$$
The boundary terms cancel in each paired difference by (3) and its proof. Since $\bar A^{\mathsf T}\bar\partial A=-\bar\partial(\bar A^{\mathsf T}D\bar A)/2$, the remaining integral reduces to the boundary with integrand $-P'\bar h^{\mathsf T}(T-C)\bar h/(4\pi i)$. The exponential decay of these matrices justifies summation with derivatives. The diagonal Grunsky expansion gives exactly (19). The ratio is holomorphic and zero-free on the exterior, normalized at infinity. Its series begins $1+1/(2c)+O(c^{-2})$. Indeed differentiate $f_c^n(c)=Z_c(\Phi(c)^{2^n})$ and divide by the derivative in the initial dynamical point. The limit gives
$$
       \mathcal T(c)=\sum_{j\ge0}
                         \frac1{\prod_{0\le k<j}2 f_c^k(c)}
$$
since the parameter derivative of $Z_c(w)$ is $O_c(1/w)$ near infinity.

## 10. The limit inside every attracting component

Let $g:\mathbb D\to H$ be the inverse multiplier on any attracting component of period $p$, $H_r=g(r\mathbb D)$. In the multiplier coordinate $\mu$ we obtain
$$
 \boxed{\begin{aligned}
    \lim_{t\downarrow0}\int_{H_r} d_t\,dm&=-\frac{r^2}{2(1-r^2)},\\
    \lim_{r\uparrow1}\lim_{t\downarrow0}\int_{H_r}\mu(c)^n d_t\,dm
                           &=-\tfrac12\sum_{j\mid n} j
                       \qquad(n\ge1).
 \end{aligned}}                                                     \tag{20}
$$
In particular no uniform total variation bound is possible, even on a single full component. The first equality and zero mass in (19) force both signed parts to have diverging mass as $t\downarrow0$. The second equality is an improper limit in the specified order.

### The two radii

On $H$, $\rho_\Omega(g(\mu))$ tends to $(1-|\mu|^2)|g'(\mu)|$. For the phase disk the squaring pullback gives
$$
       \rho_{E_t(c)}(c)=\rho_{E_{t/2}(c)}(0)^2\ \longrightarrow\ R_0(c)^2
$$
where $R_0(c)$ is the conformal radius at zero of the immediate basin containing zero. For the equality use disk maps centered at the critical point and value. The induced map is a rotation times a square. Both limits are kernel convergence for shrinking domains. Indeed a normal limit of the normalized inverse disk maps lands in the respective compact set and is open, since an interior disk persists at the mark. Conversely compact subsets of the indicated interior component remain in the larger domains. Schwarz on an exhaustion identifies the limiting radii. Local upper and lower bounds on the radii follow by boundedness and a common trapping neighborhood in a neighborhood of each attracting parameter. The same argument gives continuity of $R_0$ within the component, using persistence of compact subsets of the basin by trapping and connectivity.

For clarity, the phase interior component containing zero is its immediate basin $U_c$ by bounded normality and the identity theorem applied to the return iterates. In parameter space the component of the interior of $M$ through $H$ is $H$ itself. On this component the critical iterates in steps of $p$ converge to an analytic phase $\alpha(c)$ by local boundedness, convergence on $H$ and uniqueness of subsequential limits. Their limit solves $f_c^p(\alpha)=\alpha$. A repelling multiplier would force eventual exact landing, which solves one of countably many nontrivial polynomial equations. These cannot cover any open set. The multiplier thus has modulus at most one and hence strictly less by the maximum principle. The period stays exact since distinct phases cannot collide as simple roots of $f_c^p(z)=z$.

### Koenigs comparison

In this comparison $T$ denotes a scalar disk map. Take $0<|\mu|<1$. The return map $f=f_c^p:U_c\to U_c$ is proper of degree two with unique critical point zero, simple. Each immediate basin disk maps properly to the next. Only the one containing the unique finite critical point has degree two. Use any conformal coordinate $T:U_c\to\mathbb D$ taking the attracting point to zero and rotating so that $TfT^{-1}$ is
$$
      b(z)=z\frac{z+\mu}{1+\bar\mu z}.
$$
Indeed the disk map is a degree-two Blaschke product fixing zero with derivative $\mu$, and rotation removes its remaining unimodular factor. With $\sigma=\sqrt{1-|\mu|^2}$ its critical point, value and second derivative are
$$
      q=T(0)=-\frac{\mu}{1+\sigma},\qquad
      w=b(q)=-q^2,\qquad b''(q)=2/\sigma .
$$
The orbit of $q$ never reaches zero and does not visit $q$ again. In fact $|q|<|\mu|$, the other preimage of zero is $-\mu$, and the moduli decrease strictly by Schwarz's lemma.

Let $h_f,h_b$ be Koenigs functions at the attracting fixed points, extended through the immediate basins by pullback. For nonzero multiplier they are unique up to nonzero scaling. In particular $h_f$ is a nonzero multiple of $h_b\circ T$. Neither $h_f(0)$ nor $h_f''(0)$ vanishes, by the assertion on the critical orbit, the simple critical point and univalence near the attractor. The two values $h_f(0),h_f''(0)$ depend holomorphically on $\mu$ locally after normalizing the derivative at the attracting point to one. This follows by taking the locally uniform Koenigs limit in a common neighborhood of the moving attractor and pulling back a fixed finite number of times. For the limit one can use a local common contraction factor $\eta$ with $\eta^2<|\mu|$ throughout a small parameter neighborhood.

Set $\mathcal L=w h_b'(w)/h_b(w)$. The second derivative at the critical point and $h_b\circ b=\mu h_b$ give
$$
   \frac{h_f''(0)}{h_f(0)}
     =T'(0)^2\frac{h_b''(q)}{h_b(q)}
     =T'(0)^2\,\frac{2\mathcal L}{\sigma w}.
$$
Since $R_0=(1-|q|^2)/|T'(0)|$ and $1-|q|^2=2\sigma/(1+\sigma)$, this yields
$$
   R_0(g(\mu))^2
       = 8\sigma\,|\mathcal L|\left|\frac{h_f(0)}{\mu^2 h_f''(0)}\right| .    \tag{21}
$$
No holomorphic dependence of $T$ itself is asserted.

### Exact circular mean of the remainder

For fixed $r=|\mu|$ use the variable $u=z/\mu$ along the orbit of $w$. Hold $r$ and $\sigma$ fixed, and now let $\mu$ vary over the **entire** closed disk of radius $r$ in the following formulas.
$$
 u_0=-\frac{\mu}{(1+\sigma)^2},\qquad
 u_{j+1}=\mu\,u_j\frac{1+u_j}{1+r^2 u_j},\qquad
 \mathcal L_r(\mu)=\prod_{j\ge0}
   \frac{1+2u_j+r^2u_j^2}{(1+u_j)(1+r^2u_j)} .
$$
On the boundary the product is $\mathcal L$, since each factor is $z b'(z)/b(z)$ and the logarithmic derivative of the Koenigs map telescopes along the orbit. On the whole disk the iterates contract uniformly in modulus. Indeed for $|u|\le1$ the maximum of $|(1+u)/(1+r^2u)|$ is $2/(1+r^2)$ by the boundary formula, and $2r/(1+r^2)<1$. Also $|u_0|\le r/(1+\sigma)^2<1/(1+\sigma)$, the modulus of the smaller numerator root. Thus every factor is holomorphic and nonzero on the disk and their deviations from one are summable uniformly. The product is holomorphic, zero-free and equals one at zero. By the harmonic mean formula
$$
              \operatorname{avg}_{|\mu|=r}\log|\mathcal L|=0 .                \tag{22}
$$
The same uniform convergence on compact radii shows real analyticity of $\mathcal L$ as a function of $\mu,\bar\mu$ even at zero. For details one can complexify $r^2$ to a variable $h$ near a fixed value $|\mu_0|^2$, use the regular branch of $\sqrt{1-h}$, and retain the strict contraction and nonvanishing on the unit $u$ disk and the smaller initial orbit disk respectively after shrinking the parameter neighborhood. The product then converges normally in both variables.

### Extracting the moments

The logarithm of the last absolute value in (21) is harmonic on the punctured disk and bounded at zero by the radius estimates. It extends harmonically. Thus in multiplier coordinates the limiting signed density is
$$
         \mathcal D(\mu)=-\frac1{2(1-|\mu|^2)^2}
                    -\partial_\mu\partial_{\bar\mu}\log|\mathcal L|.
$$
The convergence is smooth on compact subsets. Here is an argument that does not require a uniform lower bound on $I-D\bar D$ as $t\downarrow0$. In either case of §9, $S=I+D\mathcal C$ on the real Hilbert space is positive, self-adjoint and harmonic since $D$ is complex symmetric and holomorphic. Normalize at a fixed $c_0$ in the component by $S_0=S(c_0)$, $W=S_0^{-1/2}SS_0^{-1/2}$ and $Y=S_0^{-1/2}X$. Then
$
    t-\log\rho=\langle Y,W^{-1}Y\rangle_{\mathbb R}.
$
On a small fixed disk around $c_0$ scalar Harnack on each real direction gives $C^{-1}I\le W\le CI$ with $C$ independent of $t$. Hence $Y$ is bounded by the local bounds for the left side. Harmonic estimates on a smaller disk control all derivatives of $W,Y$ in norm, and differentiation of the inverse gives the same for $W^{-1}$. Thus all scalar derivatives of the potential are bounded locally uniformly. Pointwise kernel convergence and compactness prove smooth convergence of the potential and hence of its mixed derivative. Now (22) proves the first part of (20).

Write $x=r^2$ and $\log\mathcal L_r(z)=\sum_{n\ge1}a_n(x)z^n$ with real coefficients and the zero constant term. Applying the radial Laplacian to the mode $\bar\mu^n a_n(x)$ gives
$$
  \int_{|\mu|<r}\mu^n \mathcal D(\mu)\,dm_\mu
     =-\tfrac12\int_0^{r^2}x^n((n+1)a_n'(x)+x a_n''(x))\,dx
     =-\tfrac12 r^{2n+2}a_n'(r^2).
$$
At $x=1$ the iterates specialize to $u_j=-z^{j+1}$. Each factor is $1+(1-x)u_j/((1+u_j)(1+xu_j))$. For each fixed coefficient only finitely many factors contribute and each coefficient is analytic in $\sigma=\sqrt{1-x}$ near zero. Thus after extracting $1-x$ in the logarithm one can specialize the remainder at $x=1$ to obtain
$$
       \sum_{n\ge1}a_n'(1)z^n=\sum_{j\ge1}\frac{z^j}{(1-z^j)^2}.
$$
This proves (20).

## 11. What happens when the satellite contributions are combined

Let $h(z)=|g(z)|^2$ and $\widehat h$ its harmonic extension from the unit circle. On the boundary write $|D|h=\partial_r\widehat h$. The symbol $|D|$ multiplies frequency $n$ by $|n|$. Set
$$
       E_{H,L}=-\frac12\sum_{\ell=1}^L\frac1\ell
                      \operatorname{avg}_{\omega^\ell=1}|D|h(\omega).
$$
Then the limit as $L\to\infty$ is the second test of (20) applied to $\widehat h-\widehat h(0)$. Indeed $\sum_{\ell\mid n} n/\ell=\sum_{j\mid n} j$. The boundary Fourier coefficients of $h$ decay exponentially by the [extension of the charts](VelocityPairs.md#1-the-finite-sums). For the interchange on the left in (20), take any $r_0<1$ sufficiently close to one. The product in §10 on $|z|\le r_0$ converges normally for complex $\sigma$ near zero, since at zero the recurrence ratio is $z$ and the starting modulus at most $r_0$. Its logarithm is divisible by $\sigma^2$. Hence $|a_n'(x)|\lesssim r_0^{-n}$ near $x=1$ by Cauchy, which suffices by choosing $r_0$ larger than the exponential decay base.

Use $p_H$ for the period. For every positive integer $K$ there is an exact finite cancellation:
$$
 \boxed{\displaystyle
 \sum_{p_H\le K}E_{H,\lfloor K/p_H\rfloor}
   =\sum_{p_H\le K}\sum_{\ell\le K/p_H}\frac1\ell
     \int_{\mathbb D}\frac{1-|z|^{2\ell}}{|1-z^\ell|^2}|g_H'(z)|^2\,dm_z.} \tag{23}
$$
To prove this, apply Green's formula in the disk:
$$
  \partial_r h(\omega)-|D|h(\omega)
       =2\int_{\mathbb D}
              \frac{1-|z|^2}{|\omega-z|^2}|g'(z)|^2\,dm_z .
$$
For instance, integrate against an arbitrary smooth angular test and extend the test harmonically. The formula holds pointwise by continuity. The root average on the right gives the kernel in (23). On the left all the physical derivatives $\partial_r h$ cancel in the indicated weighted sum. For a primitive $d$th root $\omega$ with $d>1$ dividing $\ell$, the [contact law](VelocityPairs.md#2-inverting-at-a-contact) identifies the point with $g_S(1)$ on the direct satellite $S$ of period $p_Hd$ and gives $g'_S(1)=-\omega g_H'(\omega)/d^2$. The two terms have weights $\ell^{-2}$ and $(\ell/d)^{-2}$, and the derivative of $|c|^2$ is at the same physical point. At a [primitive component](RadialSum.md#the-original-multiplier-up-to-the-boundary) $g'(1)=0$. This exhausts all the terms, even at the last included period.

In (23) replacing each kernel by one costs a total $O(a)$ uniformly in $K$. Indeed $s_H=|g_H'(0)|$ satisfies $\sum_H s_H^2\le a$, and the uniform chart estimates in [VelocityPairs](VelocityPairs.md#1-the-finite-sums) bound the angular second derivative of $|g'_H|^2$ by $O(s_H^2)$. The nonconstant Fourier modes of the kernel cost $O(s_H^2/\ell^2)$ after angular integration. Thus dividing (23) by $\log K$ gives the area of the union of the components in the limit by dominated convergence, hence $a$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean).

This is the same Poisson correction as in [Periods (17)](Periods.md#8-an-exact-positive-limit-at-fixed-period). The universal values in (19) and (20) do not give the chart weights in (23). In particular the data lost by replacing $h$ with its harmonic extension contribute the full area in the logarithmic limit. The physical radial derivatives alone would give zero at every cutoff.
