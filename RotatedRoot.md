# A discontinuity at the root that gives the area

Informal proof for review, 27 December 2026. Consider the real-target version of the [two root sums](CollisionRoots.md), as in [the shifted comparison](SymmetricRoots.md#6-a-comparison-with-all-but-the-last-coefficient-unchanged). Put $P_0(c)=c$, $P_{m+1}=P_m^2+c$, $f_c(z)=z^2+c$, $D=2^m$, $R=D^2$, $a=|M|/\pi$ and $dm=dA/\pi$.

Every parameter $c$ in the list $P_m(c)=T$ for $T=R,2R$ is itself a root of the dynamical equation $f_c^m(z)=T$. Select that root at first. Move it by $\ell$ places around the dynamical list by continuing $\ell$ times around the target circle at fixed $c$. Denote the new root by $z_\ell(c,T)$, with negative integers permitted. Define
$$
   S_m(\ell)=\frac{\displaystyle
   \sum_{P_m(c)=2R}|z_\ell(c,2R)|^2-
   \sum_{P_m(c)=R}|z_\ell(c,R)|^2}{2\log 2}.
$$
Thus $z_0=c$ and $S_m(0)\to a$. Yet
$$
 \boxed{\quad |\ell|=o(D),\qquad\liminf |\ell|/\log D>0
           \quad\Longrightarrow\quad \limsup S_m(\ell)<a .\quad}        \tag{1}
$$
The rotations tend to zero. The bound applies uniformly when the lower ratio stays bounded below by a prescribed positive constant. Section 4 even allows **signed or complex coefficients** in combining the moved roots before squaring. Section 5 evaluates the limit of the average over the full dynamical lists in terms of the dynamical derivative profile. Thus these averages see a different statistic, and the near-angle substitution in (1) cannot directly evaluate the desired one. The argument does not decide a shift of one place.

## 1. More general changes of the mark

Let $\Phi,\Psi$ be the exterior map of $M$ and its inverse, and $\phi_c,\psi_c$ the dynamical Böttcher map and its inverse, normalized at infinity. For $c=\Psi(w)$ with $|w|>1$, the dynamical inverse is univalent on $|\zeta|>|w|^{1/2}$, and $\psi_c(w)=c$. The defining relations and domain follow from the critical escape level, as in [the exterior coefficient identities](AtOne.md#the-missing-weight-as-a-mean-area). Write
$$
 H_\rho(w)=e^{-\rho}\psi_{\Psi(w)}(e^\rho w)
       = w+\beta_0(\rho)+\sum_{j\ge1}\beta_j(\rho) w^{-j},
                              \qquad \Re\rho\ge0 .                     \tag{2}
$$
Here $H_0=\Psi$. Use $S_m[H]$ for the statistic above with $H(\Phi(c))$ as the new mark. For $\rho=2\pi i\ell/D$, this gives $S_m(\ell)$ exactly. In fact the external preimages are $\psi_c(e^{2\pi i\ell/D}w)$, since $\phi_c(T)=w^D$. The critical values of $f_c^m$ have smaller escape level than $T$. Along $|z|=T$ the entire path is above those levels for large $m$ by the uniform expansion at infinity for bounded $c$, and the Böttcher image has winding one. The extra factor in (2) has modulus one.

Radial choices in (2) move the point along a dynamic ray and divide by the dilation. For real $\rho>0$ with $\rho\to0$ and $D\rho/\log D\to\infty$, the explicit bound is
$$
          \limsup S_m[H_\rho]\le a-\frac{(9/256)^2}{\log(4/3)}.         \tag{3}
$$

## 2. A uniform comparison

Take any $H(w)=w+\beta_0+\sum_{j\ge1}\beta_j w^{-j}$ holomorphic for $|w|>1$ with a common uniform bound on $1<|w|\le2$. This covers (2) for bounded $\Re\rho$ by the escape estimates, and combinations with bounded total variation and coefficient sum one. Set $s=\log(2R)/D$. Then
$$
  S_m[H]=1-\sum_{j\ge1} j|\beta_j|^2 K_{m,j}+o(1),\qquad
 K_{m,j}=\frac{D}{\log 2}\int_{\log R/D}^{s}e^{-2jt}\,dt
                        \ \ge e^{-2js}.                               \tag{4}
$$
The error is uniform in this class.

Indeed $P_m(\Psi(w))=w^D+O(1)$ with error at most three by [the orbit estimate](OrbitSamples.md). Rouché's theorem about each of the $D$ points $w^D=T$ locates the actual exterior points within $O(1/(DT))$. One may use circles of radius $10/(DT)$ since the linear term dominates there. Cauchy's estimate bounds $|H'|$ by $O(D/\log T)$ on these disks. Thus replacing the list costs $O(D/(T\log T))$ in the sum of squares.

On that regular grid group the Laurent series by residue class modulo $D$. The leading term through index $D-2$ occupy distinct classes. The remaining grouped vector has norm $O(1/T)$ by Cauchy–Schwarz on each class using $\sum|\beta_j|^2=O(1)$ and the geometric weights $(T^{1/D})^{-D}=1/T$. The resulting error is $O(D/T)$ versus the full circular mean times $D$. Taking the difference between the targets proves (4). In particular the ordinary area theorem gives the claimed limit at zero displacement.

If the coefficients approach those of $\Psi$ at every fixed index, the low indices give the upper bound $a$ on the upper limit. To detect a further loss, subtract the expansion through any fixed index $J$, including the leading term. Let $V$ be the resulting tail. For $w_1,w_2>e^s$ we have
$$
 \sum_{j>J}j|\beta_j|^2 K_{m,j}
 \ \ge\ \frac{|V(w_1)-V(w_2)|^2}
 {\displaystyle\log\frac{(1-x_1x_2)^2}{(1-x_1^2)(1-x_2^2)}},
                          \qquad x_i=e^s/w_i,                         \tag{5}
$$
by Cauchy–Schwarz and the series for the logarithm. If $w_i=\exp(\epsilon u_i)$, $s/\epsilon\to L<\min u_i$ and $\epsilon\downarrow0$, the denominator tends to
$$
              \log\frac{(u_1+u_2-2L)^2}{4(u_1-L)(u_2-L)} .             \tag{6}
$$
The removed finite part contributes $o(1)$ to the difference.

## 3. The main cusp

For $u>0$ put $c_u=\Psi(e^{\epsilon u})$. On the positive real access $c_u\to1/4$. At radial displacement $\rho=\epsilon$, the two points $u=1,1/3$ give
$$
 \begin{aligned}
 H_\epsilon(e^\epsilon)&=e^{-\epsilon}P_1(c_1)\longrightarrow 5/16,\\
 H_\epsilon(e^{\epsilon/3})&=e^{-\epsilon}P_2(c_{1/3})\longrightarrow 89/256 .
 \end{aligned}
$$
This follows because the two arguments of $\psi$ are the second and fourth powers of the initial external points. Use (5) with $L=0$ and then let $J\to\infty$. This proves (3).

For a complex displacement $\rho=\epsilon v$ with $|v|=1$, $\Re v\ge0$, take a subsequence with $s/\epsilon\to L<\infty$ and $v$ convergent. The functions
$$
       Y_{\epsilon,u}(x)=\psi_{c_u}\big(e^{\epsilon u(1+x)}\big),
                    \qquad \Re x>-1/2,
$$
are locally uniformly bounded, and every subsequential limit $Y_u$ is bounded by two, by continuity of escape rate or the escape estimate after any fixed number of iterates. Also
$$
          Y_u(0)=1/4,\qquad Y_u(1)=5/16 .
$$
Every limit is univalent. The approximating functions are injective on each fixed compact subset for small $\epsilon$, and the two values preclude a constant. Apply the disk distortion theorem in the variable $x/(1+x)$. The derivative in that variable at zero has modulus at least $1/32$ by the upper bound at $1/2$. For $u\ge1$, the modulus of $v/(u+v)$ is at least $1/(u+1)$, so the lower distortion bound and Schwarz's lemma give
$$
        \frac1{144u}\le|Y_u(v/u)-Y_u(0)|\le\frac4u .
$$
Here $v$ denotes the limiting direction. Take $u_1=u=1+L$, $u_2=1152 u$. By the triangle inequality the limiting difference at these two points has modulus at least $1/(288u)$. This is also true after restoring the factor $e^{-\rho}$. Equations (5)–(6) with $J\to\infty$ prove a strictly positive loss along the subsequence. This gives (1), since every subsequence approaching the limsup admits the extractions just used.

## 4. Combining displaced roots before taking their squares

Let $\epsilon=\epsilon_m\downarrow0$ with $s/\epsilon$ bounded, and $K$ a fixed compact subset of $\{\Re v\ge0\}\setminus\{0\}$. For complex measures $\nu_m$ of mass one on $K$ with uniformly bounded total variation put
$$
             H_m(w)=\int_K H_{\epsilon v}(w)\,d\nu_m(v).
$$
Then $\limsup S_m[H_m]<a$. For rotations this concerns the normalized marks in (2), so the phases in their linear combination must be included. The claim also holds for the unnormalized marks since their omitted factors tend uniformly to one, which leaves the fixed coefficients and the argument below unchanged after normalizing the leading coefficient. This normalization multiplies the statistic by a positive factor tending to one. We make no such claim for arbitrary signed combinations **after** taking squares.

Suppose the upper limit equals $a$, the largest possible by (4), and take a subsequence realizing it. Pass to a weak limit $\nu$ of the measures and a limit $L$ of $s/\epsilon$. For each integer $u>L$, extract limiting $Y_u$ as above by a diagonal selection. By (5)–(6) the quantities
$$
                         \int_K Y_u(v/u)\,d\nu(v)
$$
must be equal for all these $u$, since any nonzero difference would force a loss. The uniform bound on the half-plane shows the common value is $1/4$ by taking $u$ large.

Here the signs of the actual quadratic recurrence are decisive. For real $c>0$ the Laurent coefficients in
$$
              \psi_c(w)=w+\sum_{j\ge1} Q_j(c) w^{1-2j}
$$
are strictly negative, apart from the leading term. Indeed $2Q_1=-c$ and
$$
           2Q_j=\mathbf1_{2\mid j}Q_{j/2}
                           -\sum_{k=1}^{j-1}Q_k Q_{j-k}\quad (j>1),
$$
with the first term omitted for odd $j$. In $Y_{\epsilon,u}$ write the subtracted positive coefficients at $x=0$ as masses
$$
    -Q_j(c_u)e^{-(2j-1)\epsilon u}
                \quad\text{at }t=(2j-1)\epsilon u .
$$
Their total tends to $3/4$. Their integral of $1-e^{-t}$ tends to $1/16$ by subtracting the two known values. The first moment is at least this integral, so by convexity for every integer $r\ge1$
$$
        |Y_u^{(r)}(0)|\ge (1/16)^r/(3/4)^{r-1}.                       \tag{7}
$$
Differentiating before passage to the limit is valid by local uniform convergence. The leading exponential contributes a vanishing derivative.

Some moment $\int v^r\,d\nu(v)$ with $r>0$ must be nonzero. Otherwise $\int (1+t v)^{-1}d\nu(v)$ equals one near zero, hence on the positive real axis by continuation, contradicting its limit zero at infinity. Use the first such $r$ in the Taylor expansion of $Y_u(v/u)$. The term of degree $r$ has modulus bounded below by a positive multiple of $u^{-r}$ after integration, by (7). The remaining integral is $O(u^{-r-1})$ by the uniform bound on $|x|\le1/4$. This contradicts the common value $1/4$.

## 5. A strict separation for complete lists of rotations

Write $I_n=\int_M|Q_n'(c)|^2\,dm(c)$ for $n\ge1$. For any $d=2^r$ dividing $D$, let $\ell$ run over $0,D/d,\ldots,(d-1)D/d$. As $m\to\infty$ and $r\to\infty$, with no further relative rate condition,
$$
  \boxed{\displaystyle
  \frac1d\sum_{\ell} S_m(\ell)
     \longrightarrow \sum_{n\ge1} I_n
                  <\frac7{16}<a .}                                    \tag{8}
$$
In particular the complete $D$-term average does not yield the answer.

### An upper bound from the exterior

Write $s_0=1/w$ and
$$
 B_n(s_0)=s_0^n Q_n(\Psi(1/s_0))=\sum_{l\ge0} b_{n,l}s_0^l,
  \qquad S_n^*=\sum_l|b_{n,l}|^2,\qquad V_n=\sum_l l|b_{n,l}|^2 .
$$
These are the [weighted table](AtOne.md#exact-evaluation-of-the-weighted-table) and [derivative profile](AtOne.md#recovering-the-derivative-integrals-together), with the first index here starting at one. The inputs proved in Lean there are
$$
       \sum_{n\ge1}(2n-1)S_n^*=1,\qquad I_n+V_n=n S_n^* .               \tag{9}
$$
For $\xi=e^{2\pi i k/d}$ we abbreviate $\beta_j(2\pi i k/d)$ by $\beta_j[\xi]$. Equation (2) gives
$$
       \beta_j[\xi]=\sum_{n=1}^{j+1} b_{n,j+1-n}\,\xi^{-2n}.
$$
At each fixed $j$, averaging the square is exactly diagonal once $d>2j$. Summing first over any finite set of indices, then using (9), gives
$$
 \limsup_{d\to\infty}
 \left(1-\frac1d\sum_{\xi^d=1}\sum_{j\ge1}j|\beta_j[\xi]|^2\right)
 \le 1-\sum_{n,l}(n+l-1)|b_{n,l}|^2=\sum_{n\ge1}I_n .                 \tag{10}
$$

### A lower bound from the attracting components

At each fixed $d$, the left expression in parentheses in (10) equals
$$
     \int_M \frac1d\sum_{f_c^r(z)=P_r(c)} |z'(c)|^2\,dm(c).            \tag{11}
$$
Indeed all branch points in the finite plane are in $M$ since a critical collision requires finite critical orbit. Away from those points use the local holomorphic branches. Around each branch point pass to a finite power cover of a punctured disk by finite monodromy. The bounded branches extend there. Their derivative squares are locally integrable downstairs and the small-circle integrals of $\bar z\,dz$ vanish in the limit. Apply Green's formula to the branches together inside the equipotential $|w|=t>1$. On this contour they are precisely the functions $\xi H_{2\pi i k/d}(w)$. The Laurent calculation gives $t^2-d^{-1}\sum_{\xi,j}j|\beta_j[\xi]|^2 t^{-2j}$. Decrease $t$ to one to obtain (11).

For completeness consider the Laplacian of
$$
        V_r(c)=\frac1d\sum_{f_c^r(z)=P_r(c)} |z|^2 .
$$
With respect to the parameter $c$ the measure $\Delta V_r/(4\pi)$ is the density in (11) against $dm$, by the same branch point argument. On the attracting locus $V_r$ tends in local $L^1$ to
$$
                     V(c)=1+\sum_{n\ge1}|Q_n(c)|^2 .                  \tag{12}
$$
Here is a direct check which allows the target to vary. For fixed $c\in M$, $c\ne0$, all the preimages lie in the filled Julia set. Every weak limit of the uniform preimage probabilities has logarithmic potential $g_c(z)$ on the escaping set, by taking $d^{-1}\log|f_c^r(z)-P_r(c)|$, where $g_c$ is dynamical escape rate. For the upper bound zero on the filled set apply the maximum principle on $\{g_c<\delta\}$ and let $\delta$ decrease to zero.

A negative value would force the prelimit potentials to be uniformly negative on a fixed small disk along the subsequence, by truncating the logarithmic kernel from below and using continuity. Its $f_c^r$ image would then have diameter at most $2e^{-\eta 2^r}$ for some $\eta>0$. This is impossible. On bounded connected compact sets $K$ in the filled set one has
$$
              \operatorname{diam} f_c^2(K)\ge C_c(\operatorname{diam} K)^2 .
$$
For one application of $f_c$ use $|z^2-w^2|=|z-w||z+w|$. The inverse image of a disk of radius $b$ is covered by two disks of radius $\sqrt b$ and each connected subset has diameter at most $4\sqrt b$. For small $K$, at least one of $K,f_c(K)$ stays a definite distance from zero since $c\ne0$, so on that step the new diameter is at least a fixed positive constant times the old one. For larger diameters apply the quadratic bound twice. This gives a lower diameter bound of the form $\exp(-C 2^{r/2})$ for the fixed disk, also for odd $r$. Thus every limit is the equilibrium measure, by taking the distributional Laplacian. Its second moment is (12) by circular means on dynamical equipotentials and Parseval. Boundedness by four gives local $L^1$ convergence, with $c=0$ irrelevant.

It follows by testing Laplacians with nonnegative smooth functions supported in the attracting locus that the lower limit in (11) is at least $\sum I_n$. Indeed the sums in (12) converge in local $L^1$, each term has Laplacian $4|Q_n'|^2$, and [the exceptional parameters have area zero](swarm/exceptional/ZeroExceptional.lean). Together with (10) this proves convergence without any lost boundary mass. Formula (4) has $0<K_{m,j}\le1$ and $K_{m,j}\to1$ at each fixed $j$. Therefore it is squeezed by the same two bounds, giving the limit in (8).

### Rational separation

Put $e_{n,l}=4^{n+l} b_{n,l}/2$ and $C(s_0)=s_0\Psi(1/s_0)$. Use $C=1+\sum_{n\ge1}s_0^n B_n$ and $B_1=-C/2$. The resulting integer recursion is
$$
 \begin{aligned}
 &e_{1,0}=-1,\qquad e_{1,l}=-2\sum_{k=1}^l e_{k,l-k}\quad(l>0),\\
 &e_{n,l}
 =\mathbf1_{2\mid n,\ l\ge n/2}\,2^{2n-1}e_{n/2,l-n/2}
      -\sum_{k=1}^{n-1}\sum_{t=0}^l e_{k,t}e_{n-k,l-t}\quad(n>1).
 \end{aligned}
$$
Omit the indicated term when its condition fails. [Exact integer calculation](check_rotated_root.py) gives
$$
       \sum_{j=1}^{190}4j\,16^{190-j}
         \sum_{n=1}^{j+1}e_{n,j+1-n}^2> 9\cdot16^{190}.
$$
This is a finite lower bound $9/16$ for the nonnegative sum subtracted in (10). The cardioid and period-two disk alone give $3/8+1/16=7/16$ in the chosen normalization, and the period-three components give strict inequality. This proves the separation. The test does not refine the numerical value of the area.

Finally, there is a short way to put the desired term back into a complete list which illustrates the remaining difficulty. For $r\ge2$,
$$
 \frac1{2^r}\sum_{f_c^r(z)=P_r(c)} |z|^4
      =|c|^2+\frac1{2^{r-1}}\sum_{f_c^{r-1}(y)=P_r(c)} |y|^2.
$$
Indeed $|z|^4=|y-c|^2$ and the $y$-sum has mean zero before taking absolute values. Subtraction therefore recovers the original term exactly but requires an independent value for the fourth moment. Neither this identity nor (8) evaluates $a$ in the finite grammar. No new Lean proof of these limits is claimed.
