# All mixed moments at the endpoint target

1 January 2027. Informal. We extend [HarmonicTrace](HarmonicTrace.md) to the endpoint, with a comparison to an ordinary root sum and a restriction on how many roots can be omitted. Write $P_0(z)=z$, $P_{n+1}=P_n^2+z$, $d=2^n$, $Q=P_n-P_m$ with $1\le m<n$, $dm=dA/\pi$, $a=m(M)$. Fix nonnegative integers $j,k$ and put
$$
     f(z)=z^{j+1}/(j+1),\qquad u(z)=z^{k+1}/(k+1),\qquad U=\{|z|<3\}.
$$
In $U$ compare the two lists
$$
 \mathcal L_s=\{z:(1+su(z))Q(z)=R(1+s\overline{u(z)})\},
                      \qquad s=0,\ 1/d .
$$
In particular $\mathcal L_0$ is the ordinary polynomial fiber.

**Result.** For $R=4$, if $m\to\infty$ and every positive integer eventually divides $n-m$, then
$$
 \boxed{\displaystyle
   \int_M z^j\bar z^k\,dm
   =\lim_{n\to\infty}d\left(\sum_{\mathcal L_{1/d}}f-
                                  \sum_{\mathcal L_0}f\right)
   =\lim_{n\to\infty} R\sum_{Q(r)=R}
                 \frac{f'(r)\overline{u(r)}}{Q'(r)} .}               \tag{1}
$$
Each list has exactly $d$ distinct points for large $n$. In (1) the ordinary sum $\sum_{\mathcal L_0} f$ equals the sum over $Q=0$ with multiplicities by Newton sums. For $j=k=0$ the first expression is $D(Q,4)$ of HarmonicTrace in the limit.

The proof works uniformly for $4-c_*4^{-m}\le R\le C$ with an absolute $c_*>0$ and any fixed $C>4$. Before taking limits, without any divisibility requirement, we prove
$$
 \begin{aligned}
 d\left(\sum_{\mathcal L_{1/d}} f-\sum_{\mathcal L_0} f\right)
    &= R\sum_{Q(r)=R}\frac{f'(r)\overline{u(r)}}{Q'(r)}+O(1/d)\\
    &= \int_M \frac{R z^j\bar z^k}{R-Q(z)}\,dm+o(1).
 \end{aligned}                                                       \tag{2}
$$
The bounds and (2) hold also for $Q=P_n$, $2\le R\le C$. The [time dependence](PhaseMeasure.md) then matters. No finite evaluation of the limits in (1) is implied.

## 1. A denominator following the tip

Put $\rho=|z+2|$. On $M$ the estimates of [PhaseMeasure §3](PhaseMeasure.md#3-control-over-the-copies-at-the-negative-tip) give $|P_i|\le2-\kappa\rho$. For the difference we also have
$$
                4-\Re Q\gtrsim \rho+4^{-m}.
$$
Indeed if $\rho\le c_0 4^{-m}$, comparison with $P_m(-2)=2$ gives $|P_m(z)-2|\le(4^{m+1}-1)\rho/3<1$ for sufficiently small $c_0$. Off this disk the $\rho$ bound suffices. Thus in the stated range in both cases, with $c_*$ small,
$$
                   \Re(R-Q)\ge c_1\rho                              \tag{3}
$$
on $M$, strictly positive except possibly at $-2$ for $P_n,R=2$.

For a small fixed $\eta>0$ all $d$ solutions of
$$
                Q(z)=R-v(z+2),\qquad |v|<4\eta                      \tag{4}
$$
are simple in $U$ for large $n$. Here is the critical point argument. First assume strict positivity everywhere in (3). The denominator of $L_v=Q/(R-v(z+2))$ stays bounded away from zero on $\bar U$. On $M$ we have $\Re L_v\le \Re(Q/R)+C'|v|\rho<1$. Its image of $M$ is compact, contains zero and lies in $|w|<10$, $\Re w<1$. Choose a smooth convex Jordan domain there containing this image and with boundary avoiding the finitely many critical values. One can smooth an enlarged convex hull and then vary its size slightly.

By escape on $\partial U$, each component of the preimage in $U$ maps properly onto the domain and contains a zero of $Q$. These zeros are all in the connected set $M$. Thus there is just one such component, and it is simply connected. Indeed the interior of any Jordan curve in it maps into the convex hull of the boundary image, by the harmonic maximum principle on real linear projections. By the disk covering formula this component contains $d-1$ critical points with multiplicities. Equivalently the proper disk map in conformal coordinates is a Blaschke product of degree $d$, with $d-1$ critical points in the disk.

There are no others in $U$. On $|z|=3$ we have $\Re(zQ'/Q)\ge3d/5$ by summing over the roots in $|z|\le2$. Thus in the numerator
$$
               (R-v(z+2))Q'(z)+vQ(z)
$$
the first term dominates there. All $d-1$ roots of $Q'$ are inside by Gauss–Lucas. This proves the critical point count by Rouché. Hence $1$ is a regular value in $U$, and (4) has all its roots there by another comparison on $|z|=3$.

For $P_n,R=2$, take $R\downarrow2$ in the discriminant of (4) as a function of $v$. At $v=0$ the limit is nonzero since $P_n-2$ is monic with derivative one modulo two. Hurwitz gives nonvanishing throughout the disk. One branch is identically $-2$ in this case. In every case the remaining branches $z_i(v)$ are univalent, disjoint, and omit $M$, by (3) and the inverse coordinate $v=(R-Q(z))/(z+2)$.

## 2. The perturbation and its poles

Set $r_i=z_i(0)$, $\rho_i=|r_i+2|$, $b_i=|z_i'(0)|$, omitting the constant branch. On $|v|\le2\eta$ distortion and omission of $-2$ give
$$
   |z_i'|\asymp b_i,\qquad |z_i''|\lesssim b_i,\qquad
   |z_i+2|\asymp\rho_i,\qquad b_i\lesssim\rho_i.
$$
Indeed the quarter theorem bounds $|z_i'/(z_i+2)|$ on that disk. Integrate on segments for the third bound.

Write $V$ for the union of their images of $|v|<\eta$. For $0\le b<2$ we have
$$
         \sum_i b_i^2\rho_i^{-b}\asymp
                  \int_V \rho^{-b}\,dm=o(1).                         \tag{5}
$$
Indeed $V\subset U\setminus M$, each exterior point eventually leaves $V$ by escape and the comparison weight is integrable.

For small real $s$ and $z\ne-2$ use
$$
 \begin{aligned}
     G_s(z)&=\frac{Rs(u(z)-\overline{u(z)})}{(1+su(z))(z+2)},\\
     K_s(z)&=\frac{R}{R(1+s\overline{u(z)})-(1+su(z))Q(z)}
           =\frac{R}{(1+su(z))(z+2)(v-G_s(z))}.
 \end{aligned}
$$
We have $|G_s|\lesssim |s|$ and $\|DG_s\|\lesssim |s|/\rho$ on $U$ by reality of $u(-2)$. Thus $v\mapsto G_s(z_i(v))$ has real derivative norm $O(|s|)$ and maps the closed $\eta$ disk into the disk of radius $\eta/2$. The contraction theorem gives exactly one solution per branch and the real Jacobian of the original equation there is positive. There are no further solutions except the possible constant $-2$ branch, where positivity and simplicity follow from $|P_n'(-2)|=(2\cdot4^n+1)/3$ for $n\ge1$.

On $V$ the maps $v\mapsto v-G_s(z_i(v))$ are uniformly bi-Lipschitz, so for $1\le b<2$
$$
                \int_V |K_s|^b\,dm\lesssim\sum_i b_i^2\rho_i^{-b}.
$$
On $U\setminus V$ we have $|K_s|\lesssim1/\rho$ almost everywhere since $|v|\ge\eta$. Thus $\int_{U\setminus M}|K_s|\,dm=o(1)$ by (5) and dominated convergence. On $M$ the same pointwise bound suffices, and $K_{1/d}-K_0=O(1/(d\rho))$ there. In the synchronized case $Q\to0$ almost everywhere on $M$ as proved in HarmonicTrace §4, giving the required limiting integrals.

## 3. Comparing the sums to order $1/d$

HarmonicTrace (6) with $g=\log(1+su)$, $\lambda=1$ and $s=1/d$ gives
$$
    d\left(\sum_{\mathcal L_{1/d}} f-\sum_{\mathcal L_0} f\right)
          =\int_U f'\overline{u'} K_{1/d}\,dm+O(d2^{-d}).             \tag{6}
$$
The Stokes identity there only needs the solution counts and indices already proved. On $U\setminus V$ replacing $K_s$ by $K_0$ costs $O(|s|)$ in the integral. On each branch we must compare
$$
     \int_{|v|<\eta}\frac{A_{i,s}(v)}{v-G_s(z_i(v))}\,dm(v),\quad
     A_{i,s}=\frac{R f'(z_i)\overline{u'(z_i)}\,|z_i'|^2}
                     {(1+s u(z_i))(z_i+2)} .
$$
The $C^1$ norms are $O(b_i^2/\rho_i)$ by distortion, and
$\|A_{i,s}-A_{i,0}\|_\infty=O(|s|b_i^2/\rho_i)$.
Change variables by $v\mapsto v-G_s(z_i(v))$. It and its inverse differ from the identity in $C^1$ by $O(|s|)$ on their domains. The symmetric difference between the image and the original disk lies in an $O(|s|)$ annulus near the original boundary. On the overlap the new amplitude including the Jacobian differs from $A_{i,0}$ by $O(|s| b_i^2/\rho_i)$. Integrability of $1/|v|$ gives the same bound for the change of integral. Sum using (5).

Finally $R f'/(R-Q)$ is proper for $d>j$. By partial fractions and angular integration on the centered disk,
$$
    \int_U \frac{\bar z^k}{r-z}\,dm(z)=\frac{\bar r^{k+1}}{k+1}
                 \qquad (r\in U).
$$
This gives the second sum in (2) from $K_0$. The exterior estimate in §2 gives the last line of (2), proving both assertions.

## 4. A limitation on localization

Pair each nonconstant $r_i$ with its perturbed point $a_i$ in the same inverse disk. We have $d|f(a_i)-f(r_i)|\lesssim b_i$. For the ordinary weighted version subtract $u(r)$ from $\overline{u(r)}$ throughout (2). This has zero total effect for $d>j+k+2$ by the residue identity for $f'u/Q$. Moreover,
$$
       \left|\frac{\overline{u(r_i)}-u(r_i)}{Q'(r_i)}\right|
          \lesssim \frac{\rho_i}{|Q'(r_i)|}= b_i ,
$$
by (4). The constant branch has zero displacement and zero adjusted weight. Thus the sums of squares of **both** lists of contributions tend to zero by (5). In the area case any bounded number of terms, chosen in any manner, contributes $o(1)$ despite the nonzero limit. This prevents reading the area from finitely many large displacements in the given normalization.
