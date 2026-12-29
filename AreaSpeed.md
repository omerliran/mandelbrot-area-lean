# Area speed and the first variation of collision times

Informal proof, 28 December 2026. Take the macroscopic heat limit from [the singular heat law](HeatLimit.md). Write $dm=dA/\pi$, $a=m(M)$, $W(t,z)=W_t(z)$, $U_{t,h}=\max(h,W_t)$ for real $h\ge0$ and $\nu_{t,h}=\Delta_z U_{t,h}/(2\pi)$. Abbreviate $\nu_t=\nu_{t,0}$. Put
$$
 A_h(t)=m\{z:W_t(z)\le h\},\qquad B_h(t)=\nu_t\{z:W_t(z)\le h\},
 \qquad I_h(t)=\int U_{t,h}\,d\nu_{t,h}.
$$
Here $I$ uses the positive sign in front of log distance. Both $A_h$ and $B_h$ vanish for sufficiently large $|t|$, uniformly for $h$ in bounded intervals. Indeed the horizontal lower bound confines $A_h$ for bounded time. For unbounded times $W_t(z)\le h$ forces $|z|=O_h(1+\sqrt{|t|})$ by the same bound. Then the path in the barrier must cross a horizontal line with imaginary coordinate a sufficiently large fixed multiple of $\sqrt{|t|}$, contradicting bounded $W_t$ by log growth. The potential $U_{t,h}$ is continuous and grows as $\log |z|+o(1)$ at infinity.

We obtain a bound on how fast the area changes throughout complex time,
$$
 \boxed{\quad |\nabla_t A_h(t)|\le B_h(t)=\partial_h^+ I_h(t)\le1 . \quad}        \tag{1}
$$
For each fixed $h$, $A_h$ is globally 1-Lipschitz. The estimate with $B_h$ holds almost everywhere and in integrated form on every segment. This includes $h=0$, for which $A_0(0)=a$.

## 1. The complex equation at possible collisions

Use $\partial_z=(\partial_x-i\partial_y)/2$ and likewise in time. We first prove
$$
          2\partial_t W=-\tfrac12(2\partial_z W)^2
                 \quad\text{almost everywhere in }(t,z).            \tag{2}
$$
Put $D=2^m$, $Q=\exp(-t\partial_z^2/(2D))P_m$, $L_D=D^{-1}\log |Q|$ and $c_D=2\partial_z L_D$. The distributional first derivatives of $L_D$ are locally integrable. At each fixed time $c_D$ is a normalized sum of $D$ Cauchy kernels at the roots. At fixed $z$, $2\partial_t L_D$ is a sum of the same type divided by $D$, with at most $D/2$ terms since $Q$ is polynomial in time and its top coefficient is a nonzero constant for even $D$. Thus both derivatives are locally uniformly bounded in $L^p$ of the product space for $1\le p<2$, by the local integral of $|u|^{-p}$ and Fubini. Similarly $L_D\to W$ in local $L^1$ on the product, by the fixed-time law and local bounds for the root locations in the $z$ plane.

Weak convergence of root measures gives $c_D\to 2\partial_z W$ in local $L^p$ for every such $p$, first for each $t$ by cutting off the kernel in a small disk and then on the product by dominated convergence. Off the zero set the ordinary derivative satisfies
$$
  D^{-1}\partial_z c_D=-D^{-2}\sum_j(z-z_j(t))^{-2}.
$$
For $1/2<q<1$ the integral of the $q$th power of its absolute value on each compact set is $O_q(D^{1-2q})$, by subadditivity. This is an estimate on ordinary functions off a null set. There the heat equation gives
$$
  2\partial_t L_D=-\tfrac12(c_D^2+D^{-1}\partial_z c_D).
$$
We therefore have convergence in measure of this first derivative, and the $L^p$ bound for $p>1$ gives convergence in local $L^1$. The limit is the distributional derivative of $W$, proving (2).

## 2. From speed to area

For $0\le h< k$ put
$$
  F(w)=(k-w)_+-(h-w)_+,\qquad D_{h,k}(t)=\int F(W_t)\,dm .
$$
This is continuous in $t$ and equals $\int_h^k A_u(t)\,du$. By the Sobolev chain rule and (2),
$$
 |\nabla_t D_{h,k}(t)|
 \le \int_{\{h<W_t<k\}}\tfrac12|\nabla_z W_t|^2\,dm
 =\int F(W_t)\,d\nu_t .                                         \tag{3}
$$
The chain rule is valid even on positive-volume level sets, since the gradient vanishes almost everywhere there. In the last equality test the distributional Laplacian against $F(W_t)$, which is continuous with compact support. For almost every $t$, (2) and local integrability of $\partial_t W$ give the required local $L^2$ bound on $\nabla_z W_t$. Smooth approximation of the test by convolution converges uniformly and in the first-order $L^2$ Sobolev norm.

By symmetry of the logarithmic kernel,
$$
 I_h-I_0=\int(U_{t,h}-W_t)\,d(\nu_{t,h}+\nu_t)
         =\int(h-W_t)_+\,d\nu_t.                               \tag{4}
$$
Indeed $\nu_{t,h}$ vanishes in the open set $W_t<h$, and all potentials are continuous with locally uniformly bounded support of the measures. Thus (3) is bounded by $I_k-I_h=\int_h^k B_u\,du$. This is a continuous function of time since the potentials vary continuously and their measures vary weakly with common compact support locally.

Consequently the increment of $D_{h,k}$ on **every** segment in time is bounded in modulus by the integral of $I_k-I_h$ along that segment. One can convolve (3) in time before integrating to pass from almost every line to every line. Divide by $k-h$ and let $k\downarrow h$, using right continuity and domination by one on the right. This proves the segment assertion and the Lipschitz bound. The function $B_h$ is upper semicontinuous as a decreasing limit of continuous right difference quotients, so the segment assertion also gives (1) wherever $A_h$ is differentiable.

## 3. The space and time derivatives meet at a single velocity

We can sharpen (1) to a signed identity. Use $V=U_{t,h}-h=(W_t-h)_+$, $Z=\{V=0\}$, $\mu_t=\nu_{t,h}$ and $d\lambda=d\mu_t(z)\,dm(t)$. Write $C=2\partial_z V$. This function is the Cauchy transform of $\mu_t$ at plane-almost every $z$. The heat law with the constant target subtracted produces the limiting potential $V$ up to an additive constant. Let $v(t,z)$ be the velocity in [the mean square velocity limit](HeatPairs.md). With the variables ordered as $t,z$ the matrix of complex second derivatives satisfies
$$
  2(\partial_j\bar\partial_k V)_{j,k}\,dm(t)dm(z)
    =\begin{pmatrix} |v|^2&-v\\ -\bar v&1\end{pmatrix}d\lambda .   \tag{5}
$$
For a polynomial with simple roots on a time chart, differentiate its normalized log modulus as a sum of $\log|z-z_i(t)|/D$. The distributional mixed derivatives are given by the displayed matrix at $v_i=z_i'(t)$ with mass $1/D$ on each graph, by the holomorphic coordinate $z-z_i(t)$ and $2\partial_z\bar\partial_z\log|z|=\pi\delta_0$. No extra mass lies over the finite exceptional times. For the $z$ diagonal this follows by slicing in time. For the time diagonal slice in $z$ instead, since at every fixed exceptional time the polynomial is nonzero except at finitely many $z$. For the off-diagonal entries use positivity. Now pass to the limit by the strong velocity estimate (9) of that note and local convergence of the potentials. The argument in §1 applies unchanged to the shifted input.

The function $V$ is continuous plurisubharmonic, so it is locally in the first-order $L^2$ Sobolev space. Indeed smooth it locally and integrate the identity for the Laplacian of its square against a cutoff, using locally bounded values and bounded Laplacian masses. The eikonal equation (2) holds also for $V$ by the chain rule. Put
$$
 d\eta_\epsilon=\frac{|C|^2}{2\epsilon}
           1_{\{0<V<\epsilon\}}\,dm(z)\,dm(t),\qquad
           \lambda_Z=1_Z\lambda .
$$
Then
$$
 \boxed{\displaystyle
   \begin{pmatrix} |C/2|^2&-C/2\\ -\bar C/2&1\end{pmatrix}d\eta_\epsilon
          \ \longrightarrow\
   \begin{pmatrix} |v|^2&-v\\ -\bar v&1\end{pmatrix}d\lambda_Z .}    \tag{6}
$$
Indeed use a primitive $F_\epsilon$ of $(1-s/\epsilon)_+$, vanishing at zero. On $s\ge0$ it lies between zero and $\epsilon/2$. The chain rule on $F_\epsilon(V)$ gives the difference of (5) weighted by $F_\epsilon'(V)$ and the left side of (6), using $2\partial_t V=-C^2/2$. For rigor first take a smooth primitive, using convolution of $V$ and convergence locally uniformly and in the Sobolev norm. Then smooth the indicated primitive with bounded second derivative for fixed $\epsilon$. At the exceptional level $V=\epsilon$ the gradient vanishes almost everywhere. The left side of the chain rule tends to zero distributionally as $\epsilon\downarrow0$, and positivity gives local weak convergence of the matrices.

Consequently the positive measures on triples $(t,z,u)$ obtained by placing $\eta_\epsilon$ at $u=C/2$ converge locally to $\lambda_Z$ placed at $u=v$. Indeed the second moments give tightness in $u$ and the first moments identify the conditional mean of every subsequential limit. By lower semicontinuity its second moment cannot exceed the squared norm of that mean, so its conditional variance vanishes. This argument can be localized with any nonnegative continuous compactly supported weight in $(t,z)$.

## 4. One side at a zero

For almost every time, at $\mu_t$-almost every $x\in Z_t=\{V(t,\cdot)=0\}$ the density $\theta=\lim_{r\downarrow0}\mu_t(D(x,r))/(2r)$ is positive. Use the ordinary harmonic measure sweep in [the heat limit](HeatLimit.md) for the continuous nonnegative subharmonic potential $V(t,\cdot)$ vanishing on $Z_t$. Its Riesz measure on $Z_t$ is absolutely continuous with respect to a sum of harmonic measures of the components of the positive set, locally in bounded disks. By [Wolff's theorem on planar harmonic measures](https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7598-11512_2007_Article_BF02559503.pdf) this restriction is therefore carried by a set of $\sigma$-finite length. A measure gives zero mass to the part of any finite length set where its upper linear density vanishes, by covering with small disks centered in that part. This gives the claim using existence of the density in [the tangent calculation](HeatTangents.md).

At such a point write $v=v(t,x)$, choose $w$ as in that calculation with $|w|=\pi\theta>0$, and put $s(\xi)=\Re(\xi w/|w|)$. The spatial rescalings satisfy
$$
 C(t,x+\epsilon\xi)\ \longrightarrow\
         v+w\,\operatorname{sign}s(\xi)\qquad\text{in local }L^2(dA_\xi). \tag{7}
$$
Indeed the convergence in measure there is accompanied by local $L^1$ convergence of the squares of $C-v$, so the squared moduli are uniformly integrable. Also
$$
 \frac{V(t,x+\epsilon\xi)}{\epsilon}
       \longrightarrow \Re(v\xi)+|w|\,|s(\xi)|                   \tag{8}
$$
in local $L^2$. To fix the integration constant after using (7) and the Poincaré inequality, the circular mean of the left side at radius $R$ is
$\int_0^R \mu_t(D(x,\epsilon u))/(\epsilon u)\,du$ by Jensen's formula and $V(t,x)=0$. It tends to $2\theta R$, by the maximal density bound. This agrees with the circular mean on the right, hence the disk means agree in the limit.

Nonnegativity forces $v=\alpha w$ for a real $-1\le\alpha\le1$. We claim
$$
                   v=w\quad\text{or}\quad v=-w .                  \tag{9}
$$
Indeed restrict $\lambda_Z$ to points with $\sup_{r>0}\mu_t(D(x,r))/r\le N$, obtaining $\lambda_{Z,N}$. For any nonnegative continuous compactly supported test $f(t,z,u)$,
$$
 \int\frac1\epsilon\int_{D(x,\epsilon)}
          f(t,z,C/2)\,d\eta_{\epsilon,t}(z)\,d\lambda_{Z,N}(t,x)
        \ \le\ 2N\int f(t,z,C/2)\,d\eta_\epsilon ,
$$
where $\eta_{\epsilon,t}$ denotes the spatial slice in (6). This follows by Fubini since the points counted about $z$ fit in a disk of radius $2\epsilon$ about any one of them.

Put $l(\xi)=\Re(v\xi)+|w||s(\xi)|$, $c(\xi)=v+w\,\operatorname{sign}s(\xi)$. Changing variables on the left, (7) and (8) give a lower limit for the inner integral including its $1/\epsilon$ factor of at least
$$
  \int_{\{|\xi|<1,\ 0<l(\xi)<1\}}
     \tfrac12 |c(\xi)|^2 f(t,x,c(\xi)/2)\,dm(\xi).
$$
Use Fatou on a subsequence for this pointwise statement. A measurable square root for $w$ may be used throughout. By (6) and Fatou again, integrating this expression against $\lambda_{Z,N}$ gives a measure on triples dominated by $2N$ times the graph measure of $v$ over $\lambda_Z$. Therefore every nonzero value among $v+w,v-w$ must equal $2v$ almost everywhere for $\lambda_{Z,N}$. Each such value gives positive weight in the last integral since the corresponding linear slope is nonzero. This proves (9) after letting $N$ increase. In particular $|v|=\pi\theta$ at almost every contact with respect to $\lambda_Z$. The gradient in (7) vanishes on one half-plane and is $2v$ on the other.

## 5. Exact direction and total variation

Let $T=i\bar w/|w|$ be a unit tangent of the spatial measure at a contact. With $\chi=1_{\{W\le h\}}$, as measures in space and time we obtain
$$
  \boxed{\displaystyle
   2\partial_t\chi\,dm(z)dm(t)=\frac{v}{\bar v}\,d\lambda_Z
             =-\bar T^2\,d\lambda_Z,\qquad
       |D_t\chi|=\lambda_Z .}                                     \tag{10}
$$
Here $D_t$ denotes the real two-dimensional time gradient with reference measure $dm(z)dm(t)$. Indeed use (2) on $(1-V/\epsilon)_+$. Its $2\partial_t$ derivative times the reference measure is $(C/\bar C)\,d\eta_\epsilon$, taking the ratio zero when $C=0$. Pass to the graph limit in (6). The phase has discontinuity only at the origin, a null set of the limiting velocity distribution by (9). Its modulus is one at all remaining velocities.

The time marginal of $\lambda_Z$ is $B_h(t)\,dm(t)$. This follows because $\mu_t$ equals $\nu_t$ on $W_t>h$ and both have total mass one. Integrating (10) in $z$ gives the exact formula
$$
           2\partial_t A_h(t)=-\int_{Z_t}\bar T^2\,d\mu_t            \tag{11}
$$
almost everywhere. Taking a circular mean about zero and integrating in radius gives
$$
  m\{G\le h\}=A_h(0)
   =\frac12\int_{\mathbb C}\frac1{\bar t}
                \int_{Z_t}\bar T^2\,d\mu_t\,dm(t)
   \ \le\ \frac12\int_{\mathbb C}\frac{B_h(t)}{|t|}\,dm(t).          \tag{12}
$$
For the complex equality, $e^{i\phi}2\partial_t A_h=\partial_r A_h-i\partial_\phi A_h/r$ at $t=r e^{i\phi}$, and the second term has zero angular mean. All integrals converge absolutely by the support and speed bounds. At $h=0$ only the contacts with $W_t=0$ contribute, with their actual tangent directions.

## 6. Why the absolute first moment alone overcounts

Let $\mathcal C_h=\Delta_t I_h/(2\pi)$ in unnormalized planar distribution notation, the limiting time measure of collisions with normalization $D^{-2}$ by [the pair estimate](HeatPairs.md). The difference $\mathcal C_h-\mathcal C_0$ has compact support by (4). Then
$$
 S(h)=\int |t|\,d(\mathcal C_h-\mathcal C_0)(t),\qquad
 S'_+(h)=\frac12\int_{\mathbb C}\frac{B_h(t)}{|t|}\,dm(t) .          \tag{13}
$$
Indeed $\Delta|t|=1/|t|$ with no atom. Integrate by parts using (4), if needed smoothing $|t|$ to $\sqrt{|t|^2+\delta^2}$ first. Use domination on the common support to take the right derivative.

The inequality in (12) at $h=0$ is **strict**, giving
$$
                             a<S'_+(0).                           \tag{14}
$$
Otherwise equality in the integral of the real part forces $e^{i\arg t}\bar T^2=1$ almost everywhere for $\lambda_Z$. Equation (10) would give zero angular derivative of $\chi$ as a distribution away from $t=0$. Hence for almost every fixed $z$ the indicator of $\{t:W_t(z)=0\}$ depends only on $|t|$ up to time-null sets. For instance, test against separated smooth functions and all nonconstant angular Fourier modes.

This contradicts the following fact at almost every $z$ in the interior of $M$. Put
$$
 b_*(z)=\inf_{G(y)>0}\frac{|y-z|^2}{2G(y)} .
$$
The infimum is positive, is attained, and the minimizer is unique for almost every such $z$. Indeed on every sufficiently small compact neighborhood in the interior one can restrict $y$ to a common compact subset of $G>0$ by log growth and the positive distance to the exterior. Hence $b_*$ is locally Lipschitz. At differentiability points every minimizer gives the same gradient $(z-y)/G(y)$. Together with $b_*$ this determines $y$ uniquely.

Choose a line through $z$ missing the minimizer. On this line, and uniformly on all lines at nearby angles, the infimum is strictly larger than $b_*(z)$ by compactness. For a nonempty interval of radii just above $b_*(z)$, the straight vertical path in the rotated barrier defining $W_t$ therefore gives zero throughout an open set of time angles. Yet for every radius in this interval, the maximum of $W_t(z)$ over the time circle is strictly positive by the contact identity
$$
 \max_{|t|=b}W_t(z)=\sup_y \left(G(y)-\frac{|y-z|^2}{2b}\right).
$$
By continuity this also happens on an open set of angles. Since the interior contains a disk of positive area, this proves (14).

Consequently the missing amount is precisely
$$
 S'_+(0)-a=\frac12\int\frac{1-\Re(e^{i\arg t}\bar T^2)}{|t|}\,d\lambda_Z .
$$
This is a positive quantity arising on the true zero set. The signed integral in (12) has no finite evaluation yet.

## 7. A quantitative gap

In fact,
$$
 \boxed{\displaystyle S'_+(0)-a\ \ge\
 \frac1{200\pi}\left(\sqrt{1+\left(\frac{\log(31/30)}{\pi}\right)^2}-1\right)>0 .} \tag{15}
$$
For fixed $w$ let $E_w=\{t:W_t(w)=0\}$. This is empty if $w\notin M$, and for almost every $w\in M$ it contains a disk about zero by [the common plateau bound](HeatLimit.md). It is bounded and star-shaped about zero by the contour scaling argument. In the cylinder coordinates $(u,\theta)=(\log|t|,\arg t)$ put $\chi_w=1_{E_w}$. Then
$$
 S'_+(0)=\frac1{2\pi}\int_M
       |D_{u,\theta}\chi_w|(\mathbb R\times\mathbb S^1)\,dm(w).
$$
Indeed the time variation formula sliced in $w$ gives the ordinary Euclidean perimeter with weight $|t|^{-1}$ and factor $1/(2\pi)$. Logarithmic coordinates give the displayed cylinder perimeter by conformality. One can first work on closed subannuli and then exhaust the punctured plane. Even the upper domination of the integrated perimeter by the time variation measure would suffice for the bound.

By slicing, $|D_u\chi_w|$ has mass $2\pi$ for almost every $w\in M$, since each ray has one transition. If at every radius between $b_-$ and $b_+$ the slice contains an open arc and also misses an open arc, $|D_\theta\chi_w|$ has mass at least $2\log(b_+/b_-)$ by periodicity. The full perimeter is at least the Euclidean norm of these two masses, by the triangle inequality for the absolute values of the two components of the measure. We will show the arc condition on
$$
      U=\left\{-\frac78+x+iy:\ |x|<\frac1{80},\ |y|<\frac1{10}\right\},
      \qquad b_-=\frac{15}8,\qquad b_+=\frac{31}{16}.
$$
This rectangle lies inside the period-two disk $|w+1|<1/4$, where the two-cycle has multiplier $4(w+1)$.

### Early loss in some directions

For $w\in U$ take $z=-1+i$ or $-1-i$ with the sign chosen so that $|\Im(z-w)|\le1$. Then $|P_3(z)|=\sqrt{106}>10$. For subsequent iterates $|P_{j+1}(z)|-1\ge(|P_j(z)|-1)^2$. Consequently $G(z)>\log(9)/8>35/128$, using the first three positive terms in $\log3=2\operatorname{arctanh}(1/2)$. Thus
$$
 |z-w|^2\le1+(11/80)^2<525/512<2b_-G(z).
$$
For every $b\ge b_-$ the time circle maximum identity gives a nonempty open arc of times $|t|=b$ with $W_t(w)>0$.

### A real-line bound

At $w_0=-7/8$ the following estimate holds for every real $r$,
$$
                           G(w_0+r)\le r^2/4 .                      \tag{16}
$$
Write $x=w_0+r$. For $-2\le x\le0$ the critical orbit stays in $[x,-x]$. For $x>0$ we have $P_j(x)\ge x$ and $P_{j+1}(x)+1\le(P_j(x)+1)^2$, giving $G(x)\le\log(1+x)$. For $y>1$ the minimum of $y^2/(2\log y)$ is $e$, and $r\ge(7/8)(1+x)$. Since $49e/64>2$, (16) follows. By the triangle inequality on iterates the bound $G(z)\le\log(1+|z|)$ holds for all complex $z$ too.

For $x=-a<-2$, $P_2=a^2(a-1)^2-a>2$ and subsequent iterates are positive, increasing and bounded above by successive squares. Thus $G(x)\le\frac14\log P_2$. The function
$$
 f(a)=\log P_2=2\log a+2\log(a-1)+\log(1-1/(a(a-1)^2))
$$
is concave on $[2,\infty)$ since the reciprocal product is convex and the logarithm is increasing and concave. At $a_0=9/4$,
$$
 f(a_0)=\log(1449/256)<7/4,\qquad
 f'(a_0)=4784/1449\in[11/4,10/3].
$$
For the logarithmic inequality the exponential series through degree six suffices. Subtracting the tangent upper bound from $(a-7/8)^2$ gives a minimum at least
$$
                (11/8)^2-7/4-(7/12)^2/4>0 .
$$
This completes (16).

### A contour that survives longer

Instead of perturbing an entire infinite line, use the two real rays from $-5/4$ and $-3/4$ pointing away from the period-two interval. Connect each endpoint directly to $w\in U$. The two connecting segments lie in the closed period-two disk and therefore in $M$. Along each segment $\Re((z-w)^2)$ is nonnegative, vanishing only at $w$, because at the endpoints $|\Re(z-w)|\ge1/8-1/80>1/10$. The same inequality of absolute components holds on the real rays.

For real $z=w_0+r$ with $|r|\le9/8$ we have $G(z)=0$. Indeed $[-2,1/4]\subset M$ by the real invariant interval, using $[0,1/2]$ for the nonnegative parameters. For the rest of the two rays we have
$$
 \frac{\Re((z-w)^2)}{r^2}
    \ \ge\ (1-1/90)^2-(4/45)^2=\frac{97}{100}>\frac{31}{32}.
$$
This and (16) show that the entire contour satisfies $G(z)-\Re((z-w)^2)/(2b)\le0$ whenever $0<b\le b_+$. All the angular inequalities have strict slack uniformly on the normalized directions, so they persist for times $t$ on an open arc about $-b$ after replacing $\Re((z-w)^2)$ by $\Re(-b(z-w)^2/t)$. The real tails can be bent onto the required rotated rays arbitrarily far out, since there the negative quadratic dominates log growth uniformly in this small sector. The contour formula gives $W_t(w)=0$ on this arc. This verifies the arc condition. As $m(U)=1/(200\pi)$, the perimeter estimate proves (15).
