# Splitting all the repeated centers with a single complex parameter

Informal argument, 31 December 2026. Let $f_c(z)=z^2+c$, $dm=dA/\pi$, $a=m(M)$, and let $b$ run over the centers of the attracting components, with period $p$ and inverse multiplier $g_b$. Use the signed coefficients from [OrbitPhase](OrbitPhase.md),
$$
 C_n=-\sum_{b:\ p\mid n}\bar b\,[v^{n/p}]g_b(v),\qquad
 a=\lim_{r\uparrow1}\frac{\sum_{n\ge1} C_n r^n}{\log(1/(1-r))}.
$$
We deform the map at each step by a **single** rotating wave. This gives simple poles even at a center visited many times. There is a singular contribution to the resulting plane integral. We identify its origin and remove it with just two evaluations. A different, exact cancellation over changes to the quadratic coefficients is in [CyclicCuts](CyclicCuts.md).

Fix $n\ge2$, put $\omega=\exp(2\pi i/n)$ and use
$$
   F_j(z)=z^2+c+t\omega^j,\qquad
   X_0=0,\quad X_{j+1}=F_j(X_j),\qquad
   D=\prod_{j=1}^{n-1}2X_j .
$$
Write $P=F_{n-1}\circ\cdots\circ F_0$ and use $P'$ for its spatial derivative. The object to integrate is
$$
       H_n(c,t)=\frac1n\sum_{P(z)=z}\frac1{P'(z)}.
$$
The symmetric rational expression is used at generic parameters. Define
$$
  I_n(t)=\int_{|c|<3}H_n(c,t)\,dm(c).
$$
At zero the circular principal value at the individual poles is $C_n$. For the nonzero $t$ below the integral is absolutely convergent and
$$
 \boxed{\displaystyle
 I_n(t)= -\frac1n\sum_{l=0}^{n-1}
       \sum_{X_n(c,\omega^l t)=0}
        \frac{\bar c}{2D(c,\omega^l t)\,\partial_c X_n(c,\omega^l t)} .}       \tag{1}
$$
There are absolute $A,B>0$ such that for $0<|t|<e^{-An}$
$$
 \boxed{\displaystyle
   \left|\frac{I_n(t)+I_n(e^{\pi i/n}t)}2-C_n\right|
                            \le e^{Bn}|t|^2.}                         \tag{2}
$$
Taking $t$ only along the positive real axis without the second evaluation fails even for a fixed $n$. In fact
$$
 I_n(t)-C_n=
  \frac{(-1)^{n-1}}{n2^n}\,t^{1-n}\bar t +o_n(|t|^{2-n})
                 \quad(t\to0).                                     \tag{3}
$$
Every term of degree below two other than the constant, including any further divergent terms, comes from the group at $b=0$ and has angular frequency $-n$. Thus the two directions cancel exactly the frequencies that can cause this failure. For instance $C_2=1/4$ but the single positive direction gives $1/8$ in the limit.

As a consequence one can use the two ordinary integrals in (2) at $t_n=2^{-Ln}$ with a fixed sufficiently large integer $L$ instead of $C_n$ in the logarithmic limit. The error series is then analytic through the unit circle. Section 5 explains why the splitting and angular cancellation alone do not give a finite evaluation.

## 1. The center velocity in a time direction

Write $Y_j=f_b^j(0)$,
$$
 d_j=(f_b^j)'(b)=\prod_{i=1}^j2Y_i,\quad
 A_b=\left.\partial_c f_c^p(0)\right|_{c=b},\quad
 B_b(u)=\sum_{j=0}^{p-1}\frac{u^j}{d_j},\qquad k=n/p .
$$
All center estimates of the form $e^{Cp}$ below use absolute constants which can increase from line to line. We will need
$$
         e^{-Cp}\le |B_b(\omega)|\le e^{Cp}.                       \tag{4}
$$
The estimates at $1$ follow from $A_b=d_{p-1}B_b(1)$ and $g_b'(0)=1/(2d_{p-1}A_b)$. Indeed the marked return equations give the latter identity as in [CenterResidues](CenterResidues.md#recovering-a-complete-inverse-multiplier-from-poles). The orbit is bounded by two, so $|A_b|$ and $|d_{p-1}|$ are at most $e^{Cp}$, and both are at least $e^{-Cp}$ since $|g_b'(0)|\le2$. Each proper mark $Y_j$ for $1\le j<p$ and each $d_j$ for $0\le j<p$ has the same lower bound, by bounding the complementary factors by four. This gives the upper bound for $B_b$ and its derivative on the closed unit disk.

Here is a lower bound using the inverse tree. We recall from [OrbitPhase §§2–3](OrbitPhase.md#2-a-series-that-removes-the-attracting-cycle) that on the component with multiplier $\lambda$,
$$
 T(u,c)=(1-u^p/\lambda)\sum_{j\ge0}u^j/(f_c^j)'(c)
$$
continues from a germ to a nonvanishing function holomorphic in $u,\lambda$ on the bidisk, including at the center. At the center
$$
 T(u,b)=\frac{1-u^p/2}{1-u^p}B_b(u).
$$
For $\lambda\ne0$, the reciprocal $1/T$ is given away from $u^p=\lambda$ by
$$
    \frac{1}{1-u^p/\lambda}
       \sum_{j\ge0}u^j \sum_{f_c^j(y)=0}
                                   \frac1{((f_c^j)'(y))^2}.
$$
On $|\lambda|=e^{-C_0p}$ for a sufficiently large absolute $C_0$, the point zero has a disk of radius at least $e^{-Cp}$ missing every one of its strict forward images. For clarity, the first $p$ iterates from $(b,0)$ stay bounded by three under additive perturbations of each letter, of the parameter and of the starting point, of size $\le e^{-C_1p}$ for large $C_1$. Until the difference is one it grows by a factor of at most five plus twice the perturbation. Cauchy bounds on smaller disks thus cost at most $e^{Cp}$ for any fixed number of derivatives. Since $|c-b|\asymp |g_b'(0)\lambda|$ by univalence,
$$
   q=f_c^p(0)=A_b(c-b)(1+O(e^{Cp}|c-b|)),\qquad
   |q|\asymp |\lambda|/(2|d_{p-1}|).
$$
The $p$-return sends $|z|<2|q|$ into $|z-q|<|q|/2$ by its zero spatial derivative at zero. The intermediate images stay away from zero by the lower bounds on the proper marks. Take the smaller disk $|z|<|q|/4$.

All inverse images of that smaller disk are disjoint across all inverse depths and branches. For distinct depths an intersection would give a positive return of the disk, and critical values are avoided at each depth. The images lie in a common bounded disk. The area estimate on the squared absolute derivatives of the inverse branches gives an absolute sum at most $e^{Cp}$ in the reciprocal formula. Hence for $|u|$ sufficiently near one from within, the maximum principle in $\lambda$ gives $|1/T(u,b)|\le e^{Cp}$. We obtain
$$
                   |B_b(\omega)|\ge e^{-Cp}|1-\omega^p|.
$$
For $k\ge2$ this costs at worst a further factor $1/k$ up to constants. For $k\ge e^{C_2p}$ with $C_2$ large we use instead the derivative bound and $|\omega-1|\le 2\pi/n$ to keep at least half of $|B_b(1)|$. Together with $k=1$ this proves (4).

## 2. Separating every return

For $c$ and $t$ in disks of radii $e^{-Cp}$ about $b$ and zero, the $p$-step blocks take the disk $|z|<e^{-C_3p}$ strictly inside itself, with spatial derivative as small as a fixed $1/10$ there. Indeed at $b$ with $t=0$ the return has zero derivative at zero. Use the fixed-order derivative estimates of §1, first choosing $C_3$ sufficiently large and then the parameter disks sufficiently small. One can insist that each proper mark is within $|Y_j|/2$ of $Y_j$, by the same estimates. These conditions hold for all the blocks regardless of their starting phase.

Consequently $X_{mp}$ for every $1\le m\le k$ is bounded on this same bidisk. Its first and second derivatives on a smaller bidisk are bounded by $e^{Cp}$, independent of $k$. At $(b,0)$ only the last block contributes to its first derivatives because all previous variations are multiplied by zero at a return. Thus
$$
 X_{mp}(b,0)=0,\qquad
 \partial_c X_{mp}(b,0)=A_b,\qquad
 \partial_t X_{mp}(b,0)=\omega^{(m-1)p}d_{p-1}B_b(\omega).
$$
For $|t|<e^{-Cp}$ the equation $X_n(c,t)=0$ has a unique simple root $c=\beta_b(t)$ near $b$, holomorphic with
$$
 \beta_b(0)=b,\qquad
 \beta_b'(0)=-\omega^{-p}B_b(\omega)/B_b(1).                       \tag{5}
$$
For the quantitative assertion, on $|c-b|=e^{-C_4p}$ choose $C_4$ large enough for the quadratic remainder at $t=0$ to be less than a fourth of the linear term. This disk can be placed in the attracting component by quarter and the bound on $|g_b'(0)|$. Choose $C$ larger to absorb the $t$ variation into another fourth. Rouché and the derivative estimates give the assertion with $|\partial_c X_n|\ge |A_b|/2$ at the root. Cauchy gives $|\beta_b'|+|\beta_b''|\le e^{Cp}$ on a smaller disk.

To keep the same radius even for very large $k$, use the fixed point $y(c,t)$ of the full return on $|z|<e^{-C_3p}$. It is unique by contraction and holomorphic by the implicit function theorem. Its first and second derivatives cost at most $e^{Cp}$ as before. Its derivatives at $(b,0)$ agree with those of $X_n$ at first order since the spatial derivative of the return there is zero. For $1\le m<k$, a cyclic change of starting phase gives
$$
 X_{mp}(\beta_b(t),t)=y(\beta_b(t),\omega^{mp}t)-y(\beta_b(t),t).
$$
The second term is zero and the first point is in the small disk by the block construction. Integrate $\partial_t y$ on the segment between the two time arguments. The expansion at this moving root is
$$
 X_{mp}(\beta_b(t),t)=
    \omega^{-p}d_{p-1}B_b(\omega)(\omega^{mp}-1)t
                      +O(e^{Cp}|\omega^{mp}-1|\,|t|^2).
$$
For $0<|t|<r_p=e^{-C_5p}$ with $C_5$ large the linear term dominates by (4). The proper marks of each block have product of moduli at least $e^{-Cp}$ by comparison with $|d_{p-1}|$. Using $\prod_{m=1}^{k-1}|1-\omega^{mp}|=k$, we obtain
$$
         |D(\beta_b(t),t)|\ge e^{-Cn}|t|^{k-1}
              \quad(0<|t|<r_p).
$$
In particular the following function has at worst a pole of order $k-1$, with the uniform size indicated:
$$
  R_b(t)=\frac{1}{2D(\beta_b(t),t)\,\partial_c X_n(\beta_b(t),t)},
   \qquad |t^{k-1}R_b(t)|\le e^{Cn}.                              \tag{6}
$$

At $t=0$ the degree $2^{n-1}$ polynomial $X_n$ has simple roots, exactly the centers with $p\mid n$. This follows also from its derivative one modulo two. Therefore for a common $0<|t|<e^{-An}$ with $A$ sufficiently large, the roots just constructed exhaust $X_n$. In fact the $n$ lists for $\omega^l t$ are disjoint. By (4)–(5) and the second derivative estimate, shrinking $r_p$ by increasing $C_5$ keeps $\beta_b'$ within $|\beta_b'(0)|/2$ of $\beta_b'(0)$. Integration on segments gives injectivity. Different centers already have disjoint parameter disks. On the periodic orbit through zero for each letter list there is exactly one visit to zero.

## 3. Residues

At a root $c_0=\beta_b(\omega^l t)$ mark the first point zero at phase $l$, so the letters start with $F_l$. The return has derivative zero there. Its fixed point $y(c)$ through zero is regular by the implicit function theorem, with $y'(c_0)=\partial_c X_n(c_0,\omega^l t)$. The derivative of the multiplier of this continuation is $2y'(c_0)D(c_0,\omega^l t)$. Moving the starting phase gives a bijection of the marked fixed points, preserving the multiplier. Every zero multiplier appears in this way, with a unique such phase by §2. Other fixed points, even if they collide at multiplier one, make a bounded contribution to the symmetric sum near $c_0$. Thus $H_n$ has at most simple poles, and their residues are the sums of the corresponding $R_b(\omega^l t)/n$.

For $|c|$ large the least absolute value of a point on any cyclic orbit tends to infinity. In fact the largest modulus $L$ satisfies $L^2\le L+|c|+|t|$ and every modulus squared is at least $|c|-L-|t|$. Hence $H_n$ is proper rational. All poles lie inside the disk of integration and the integral of $1/(c-u)$ there is $-\bar u$. This proves (1).

At zero forcing the ordinary [periodic orbit formula](CenterResidues.md#the-periodic-orbit-interpretation) gives $H_n(c,0)=L_n(c)$ in the notation of OrbitPhase. In particular its residue at $b$ is $[v^k]g_b(v)$. Integration on the disk deleting small circular holes gives $C_n$ in the limit. For example use $\bar\partial(\bar c H_n)=H_n$ away from the poles. The outer integral is zero by properness, and only the simple residue paired with $\bar b$ survives at each small circle. Integrating $H_n$ on a fixed circle about $b$ within its component shows that
$$
 \lim_{t\to0}\frac1n\sum_{l=0}^{n-1}R_b(\omega^l t)
            =\operatorname{Res}_{c=b} H_n(c,0).
$$
Indeed the functions converge uniformly on the circle by continuity of the symmetric sum away from zero multipliers. Since $k-1<n$, the limit on the left is exactly the Laurent constant $[t^0]R_b$.

## 4. Two directions and the error

Expand $\overline{\beta_b(t)}R_b(t)$ in terms $a_{ij} t^i\bar t^j$, with $i\ge1-k$, $j\ge0$. By (6) and Cauchy, using $r_p/2$ if necessary,
$$
           |a_{ij}|\le e^{Cn}(2/r_p)^{i+j+k-1}.
$$
Averaging over the $n$ phases retains just $n\mid i-j$. For $i=j$ the lone constant has coefficient $\bar b\,[v^k]g_b(v)$ by §3. If $i-j\ge n$, then $i+j\ge n$. If $i-j=-mn$ for $m\ge1$, then
$$
                      i+j=2i+mn\ge 2-2k+mn.
$$
To have degree below two on this last side one must have $m=1$ and $k>n/2$, hence $p=1$, $k=n$, $b=0$. This proves the claimed localization and frequency. Taking the two directions in (2) retains only $2n\mid i-j$, so every nonconstant term has degree $d=i+j\ge2$. For each degree there are at most $d+k$ pairs of indices. Since $pk=n$, the coefficient bound is at most $e^{C'n}(2/r_p)^d$. For $|t|\le r_p/4$ the total error is at most $e^{C''n}|t|^2$ for each center. There are at most $2^{n-1}$ centers. This proves (2), including the indicated dependence on $n$.

For $b=0$, (5) gives $\beta_0(t)=-\omega^{-1}t+O_n(t^2)$ and
$$
 D(\beta_0(t),t)=
  2^{n-1}t^{n-1}\prod_{j=0}^{n-2}(\omega^j-\omega^{-1})+O_n(t^n)
  =2^{n-1}(-1)^{n-1}n\omega t^{n-1}+O_n(t^n).
$$
Also $\partial_c X_n(0,0)=1$. The unique term at frequency $-n$ of lowest degree comes from multiplying the first Laurent coefficient of $R_0$ by the conjugate of the linear coefficient of $\beta_0$. Including the minus sign in (1) gives (3). In particular the exceptional center is needed even though $\bar b$ itself vanishes there.

## 5. What was recovered

The integral at zero would require pole subtractions up to growing order. Formula (2) instead uses a smooth dependence on the external choice of $t$ away from zero and absolutely integrable simple poles in the parameter. The leading cost of taking just one direction is the explicit term (3). The speed in (2) comes from separating the returns in each period-$p$ block, without paying for $k$ inverse spacings at each of the $k$ visits.

After eliminating these effects the surviving terms are exactly $\bar b\,[v^k]g_b(v)$. In particular, for every primitive center at period $n$ the constant is the very same pairing of its position with its first multiplier velocity that was present at $t=0$. The filtering gives no new constraint on these constants. A finite evaluation of their total logarithmic coefficient is still needed.
