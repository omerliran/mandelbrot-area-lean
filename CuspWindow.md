# The center and the cusp in the paired interpolation

Informal mathematics for review. In [Chords](Chords.md) write $d=2^{n+1}$, $q(z)=z^{-1}+\sum_{k=1}^{d-1}x_k z^k$ for the first matched Laurent polynomial, $C_n(t)=-2\bar x_1$ and $\beta_k=k(1-k/d)$. The continuous seam solution at $t=0$ is $q_0(z)=z^{-1}(1-z^d)$. Here are three effects on the scale $t=s/d$ for $n\to\infty$.

$$
 \sup_{0\le s\le \pi}
 \sum_{k=1}^{d-1}\beta_k |x_k(s/d)+\mathbf1_{k=d-1}|^2
        \le \frac{C}{\log(2+n)},                                      \tag{1}
$$
$$
 \frac{d}{ds}\bigg|_{s=0+} C_n(s/d)\longrightarrow \frac{2}{\pi}.
                                                                        \tag{2}
$$

In particular $C_n$ tends uniformly to the center zero in this shrinking range. By [continuity](Connectivity.md) the exterior map tends to the cusp $1/4$. The derivative in (2) persists despite (1), so this scaling has no nonconstant limit and the slopes do not converge uniformly. Below we also identify a narrower transition by a finite-grid equation.

## 1. Matching on the first chamber

Let $0<t\le\pi/d$, $0\le j\le n$, $m=2^j$. Write points in angles. The rank $j$ pairs are
$$
 \big((2\pi l+t)/m,(2\pi l-\pi+t)/m\big),\qquad 0\le l<m.               \tag{3}
$$
Indeed at earlier times $i$ the two angles multiplied by $2^i$ give endpoints of an interval of length $\pi/2^{j-i}$. In units of this length their displacements from the seam $t$ are $2l-(2^{j-i}-1)t/\pi$ and $2l-1-(2^{j-i}-1)t/\pi$. No multiple of the even integer $2^{j-i}$ lies between these, and neither endpoint equals such a multiple. Thus their earlier signs agree.

The unshifted grid points in (3) form a tree on the $d$th roots, each new midpoint attached to the old right endpoint of its cell. For distinct ranks $j<k$, if the unshifted points coincide their shifted distance in angle is at least $t/(2m)$. Otherwise it is at least $2\pi/d-t\ge\pi/d$. In particular every shift at rank $j$ has distance at least $ct/m$ from all other shifted points.

## 2. Cutoffs at the dyadic points

For each integer $L\ge2$ there exists $h\in H^1$ on the circle, $\|h\|_\infty\le1$, with
$$
 \begin{aligned}
 \|h-z^{-1}\|_{H^{1/2}}^2&\le C 2^{-L},&
 \|h'\|_\infty&\le \exp(C4^L),\\
 \operatorname{Var} h&\le C2^L/L,&
 \sum_{j\ge0}2^{-j}\sum_{l=0}^{2^j-1}
    |h(e^{2\pi i l/2^j})-h(e^{(2l-1)\pi i/2^j})|^2&\le C/L.          \tag{4}
 \end{aligned}
$$
Here $\operatorname{Var}$ is total variation. For a $2^L$th root $v$ let $r(v)$ be the least nonnegative $r$ with $v^{2^r}=1$. Make a dip of depth $b_v=1-r(v)/L$ in the constant one. Use disjoint planar disks centered at these points of radius $R=2^{-L-3}$ and put
$$
   h(z)=z^{-1}\left(1-\sum_v b_v\chi(|z-v|)\right),\quad
   \chi(u)=\max(0,\min(1,4^{-L}\log(R/u))).
$$
Use $\chi(0)=1$. The planar Dirichlet integral of one cutoff is $2\pi/4^L$, and the supports are disjoint. Harmonic extension from the circle minimizes disk Dirichlet energy. Thus the squared homogeneous $H^{1/2}$ seminorm of the sum is $O(2^{-L})$. Its squared $L^2$ norm is $O(4^{-2L})$ by integrating the logarithm squared in each arc. Multiplication by $z^{-1}$ is bounded on the inhomogeneous space. The derivative bound follows from the inner radius, and total variation from $\sum_v b_v\le C2^L/L$.

For $j<L$ the new endpoint in each pair has depth $j+1$, and the old endpoint has depth $r\le j$. Among $2^j$ old points the fraction with $j-r\ge k$ is at most $2^{-k}$. Thus the mean squared difference of the two amplitudes is at most $C/L^2$. The mean squared contribution of the factor $z^{-1}$ is at most $C((j+1)/L)^2 4^{-j}$. For $j\ge L$ the pair arcs have disjoint interiors, so the unaveraged sum of squares at this level is at most $2\operatorname{Var}h$. These estimates imply (4).

## 3. Proof of (1)

Take $L=\lfloor(\log_2 n)/3\rfloor$ for sufficiently large $n$, so the derivative bound in (4) is $o(d^{1/4})$. First try $g=(1-z^d)h$. Use the full weight $\omega_k=|k||1-k/d|$. Since $\omega_k,\omega_{k+d}\le |k|+k^2/d$,
$$
       \sum_{k\in\mathbb Z}\omega_k |(g-q_0)_k|^2
           \le C\|h-z^{-1}\|_{H^{1/2}}^2+C(1+\|h'\|_2^2)/d
           \le C2^{-L}.
$$
For a rank $j$ pair $(a,b)$ the mismatch is $(1-e^{is/m})(h(a)-h(b))$. Correct it at the first endpoint alone by a linear tent, height minus this difference and half-width $ct/m$, using a sufficiently small absolute $c>0$. These tents have disjoint supports missing all other endpoints. Write $u$ for their sum. With derivatives taken in angle, $\omega_k\le |k|+k^2/d\le d+2k^2/d$. Thus
$$
 \begin{aligned}
    \sum_k\omega_k |u_k|^2
       &\le d\|u\|_2^2+2d^{-1}\|u'\|_2^2\\
       &\le C\sum_{j,l} \left(s/m+m/s\right)
                             (s/m)^2 |h(a)-h(b)|^2\\
       &\le Cs\left(1/L+\|h'\|_\infty^2t^2\right).
 \end{aligned}
$$
The last step uses (4) with the displacement $t/m$ in both arguments and sums $m^{-2}$ over dyadic $m$. This proof is for $s>0$. At zero the formula for $q_0$ is exact.

Finally $q-g-u$ matches on every chord. By the loop inequality its squared $\omega$ norm on the middle powers $1,\ldots,d-1$ is bounded by its squared $\omega$ norm on the others. On those other powers $q=q_0$ coefficientwise. The displayed estimates and the triangle inequality on the middle powers give (1).

## 4. The finer scale

Use turns in $[0,1)$ for grid points in the rest of this note. Write $\mathcal D_m=\{l/m:0\le l<m\}$ modulo one, $\mathcal D=\bigcup_{j\ge0}\mathcal D_{2^j}$ and $b(v)=e^{-2\pi i v}$. Consider the bounded operator on $\ell^\infty(\mathcal D)$
$$
   (\Lambda H)(v)=
   \sum_{\substack{m=2,4,8,\ldots\\v\in\mathcal D_m}}
                   \frac{H(v)-H(v+1/m)}{m}.
$$
The positive off-diagonal weights of $-\Lambda$ sum to at most one, so $I-\Lambda$ preserves constants and has operator norm one. Put
$$
 H_y=(I+y\Lambda)^{-1}b
    =\frac1{1+y}\sum_{l\ge0}\left(\frac{y}{1+y}\right)^l(I-\Lambda)^l b
 \quad(y\ge0),\quad
 S(y)=\sum_{m=2,4,8,\ldots}
       \frac1m\sum_{v\in\mathcal D_m} (b(v)-b(v-1/m))H_y(v).        \tag{5}
$$
These sums converge absolutely, since $\|H_y\|_\infty\le1$ and the differences of $b$ are $O(1/m)$. Then, uniformly for $y$ in compact subintervals of $[0,\infty)$, at $s=2\pi y/\log d$,
$$
      \boxed{\displaystyle
         \frac{C_n(s/d)}{s}=\frac{\overline{S(y)}}{\pi}+o(1).}      \tag{6}
$$
Use right derivatives in the quotient at zero. In (5) only $m=2$ contributes when $y=0$, so $S(0)=2$, proving (2). The large-$y$ limit of $S$ is zero. We show this in §6.

## 5. The discrete equation and its limit

At rank $j$, $m=2^j$, take the $m$ dyadic cells with left endpoint $l$, midpoint $v$ and right endpoint $r$ modulo one. Write $e$ for such a cell. The unshifted tree joins $v$ to $r$. For each cell put $I_e=(l,v]$. Use the Banach space $E$ of arrays $\xi$ on all cells with norm
$$
          \sup_{m,e}\sqrt{m}\,|\xi_e|<\infty ,
$$
and write
$$
  U\xi=\sum_e\xi_e\big(\mathbf1_{I_e}-1/(2m)\big),\quad
  J\xi(w)=U\xi(w-)-U\xi(w+),\quad
  (RH)_e=\frac{H(v)-H(r)}m .                                       \tag{7}
$$
The series for $U$ converges uniformly by the summability of $m^{-1/2}$ over dyadic $m$. These are bounded maps to functions on the circle, to $\ell^\infty(\mathcal D)$ and to $E$, respectively. For $\xi$ supported on $m<d$, $U\xi$ has zero mean on the $d$-grid and $U\xi(v)-U\xi(r)=\xi_e$. At earlier ranks the two points are in the same right-closed half-cell, and no later half-cell contains either. These differences and the mean uniquely specify the grid data by the tree.

There is a useful telescoping identity
$$
                    JR=\Lambda .                                     \tag{8}
$$
In fact let $G_m H$ equal $H(u)-H(u+1/m)$ on $\mathcal D_m$ and zero elsewhere. A single cell contributes $(H(v)-H(r))(\delta_v-\delta_l)/m$ to $JRH$, with $\delta$ the indicator at one point. Summing over a rank gives $(G_{2m}-G_m)H/m$. As $G_1=0$, (8) follows. Hence $I+yRJ$ has inverse $I-yR(I+y\Lambda)^{-1}J$.

Let $T_{d,h}$ move grid data by $h/d$ radians after interpolation with frequencies $0,\ldots,d-1$. If $P_d$ keeps only ranks $m<d$, define
$$
 \begin{aligned}
  (D_{d,y}\xi)_e&=\big[(T_{d,s/m}-I)U P_d\xi\big](v)
                 -\big[(T_{d,s/m}-I)U P_d\xi\big](r),\\
  g_{d,y,e}&=\frac{e^{is/m}-1}{is}e^{-is/(dm)}(b(v)-b(r))
 \end{aligned}
$$
for those ranks, zero on the rest. At singular arguments take the limit. The grid samples of $(q-q_0)/(is)$ are precisely $U\xi_{d,y}$ where
$$
                  (I+D_{d,y})\xi_{d,y}=g_{d,y}.                       \tag{9}
$$
In fact the samples have zero average, and moving each endpoint by $s/(dm)$ radians gives (9) from the match (3) and the formula for $q_0$.

We have $g_{d,y}\to Rb$ in $E$ and $D_{d,y}\to y RJ$ in operator norm for bounded $y$. To verify the latter, for a fixed grid location use the interpolation weights
$$
        K_a(h)=\frac{1-e^{ih}}{d(1-e^{i(h+2\pi a)/d})},
                \qquad -d/2<a\le d/2 ,
$$
applied to the data $a$ grid steps to the left. The zero-step weight is $1+O(|h|)$ and for $|h|\le1$ the others are
$$
        \frac{h}{2\pi a}+O\left(\frac{h^2}{|a|}+\frac{|h|}d\right).
$$
This follows by expanding the numerator and using $(1-e^{iu})^{-1}=i/u+O(1)$ in the relevant real interval. Thus the difference operator is bounded in supremum norm by $C|h|\log d$. Output ranks $m\ge M$ cost at most $C y/\sqrt M$ in operator norm, and omitting input ranks $m\ge M$ costs the same order by (7). For fixed input and output cells there are fixed one-sided intervals of constancy at each sample point. The two harmonic sums from the nonzero weights give $h\log d/(2\pi)$ times the difference of left and right values, with error $O(|h|+h^2\log d)$ for those cells. This is exactly the stated limit. The limiting operator has the same tail bounds. This argument proves uniformity on compact ranges of $y$.

Equation (9) therefore gives $\xi_{d,y}\to R H_y$. The first discrete Fourier coefficient of $U\xi_{d,y}$ tends to the first Fourier coefficient of $U R H_y$, by uniform approximation with finitely many steps and then Riemann sums. Integrating each step gives that coefficient as $-S(y)/(2\pi i)$ by the telescoping in (8), tested against $b$. Indeed the individual rank contributions converge absolutely after pairing with the difference of $b$ at the two ends of each interval. As $q_0$ has first coefficient zero for $d>2$, this proves (6).

## 6. Reality and decay of the profile

The quantity $S(y)$ is real. In fact truncate $\Lambda$ at $m=M$ and call this operator $\Lambda_M$. On the $M$-grid reflection $v\mapsto-v$ conjugates the matrix to its transpose and sends $b$ to its complex conjugate. Thus the bilinear expression
$$
    b^{\mathsf T}\Lambda_M(I+y\Lambda_M)^{-1} b
$$
equals its conjugate. For fixed $y$ it tends to (5), since $\|\Lambda_M-\Lambda\|_{\infty\to\infty}=O(1/M)$ on all dyadic points, and transferring each difference in $\Lambda_M$ to $b$ gives the uniform summable bound of (5).

To see decay, every pointwise subsequential limit of the uniformly bounded $H_y$ as $y\to\infty$ satisfies $\Lambda H=0$. This follows by the absolutely summable row bounds and the equation for $H_y$. Such a limit exists along a further subsequence of any sequence since the grid union is countable. It changes sign under the shift $v\mapsto v+1/2$, because the operator commutes with that shift.

Every bounded solution $\Lambda H=0$ is constant. Indeed let $L(v)=1/m$ for the smallest dyadic $m\ge2$ with $v\in\mathcal D_m$. Then $H(v)$ is the mean after a move forward by $L(v)2^{-k}$ with probability $2^{-k-1}$, $k\ge0$. From such a vertex, the probability of ever reaching the right end $v+L(v)$ of its cell is a common number $p$. The walk cannot overshoot that end before hitting it. The law up to the hit is independent of this cell after scaling, since the denominators in its interior scale exactly. The first move either goes to the right end, or, conditionally on not doing so, starts a scaled walk to the midpoint. From the midpoint a second such passage is required. Thus $p=(1+p^2)/2$, giving $p=1$. Bounded convergence for the stopped martingale gives $H(v)=H(v+L(v))$. These moves reach zero in finitely many steps by decreasing the denominator down to two and, if necessary, moving once more. This proves constancy. The sign change forces the constant to vanish. Consequently $H_y$ tends pointwise to zero and (5) gives $S(y)\to0$.

## 7. Elimination to scalars and a closed coefficient

The fine-scale profile is positive, and has the following explicit leading term:
$$
     \boxed{\displaystyle
       \lim_{y\to\infty}(\log y)^2 S(y)=
             \frac{16(\log 2)^2}{\pi^2}.}                             \tag{10}
$$
Here are the elimination and the limiting calculation. Work on the $M$-grid as in §6, $M\ge4$. Eliminate successively the vertices of odd index at sizes $m=M,M/2,\ldots,4$. Write $T_m$ for forward shift by one position on the $m$-grid. The effective matrix at size $m$ is
$$
       c_m I-\alpha_m T_m+y\sum_{2\le k<m}G_k/k ,
$$
where all size indices in this section run over powers of two. Initialize $c_M=1+y/M,\ \alpha_M=y/M$, and put $p_m=\alpha_m/c_m$. Schur complementation of the odd-index diagonal $c_m I$ gives
$$
        c_{m/2}=c_m+2y/m,\qquad
        \alpha_{m/2}=c_m p_m^2+2y/m .                                \tag{11}
$$
Thus $c_m=1+(2/m-1/M)y$ and $0\le p_m<1$.

In the bilinear form $b^{\mathsf T}(I+y\Lambda_M)^{-1} b$, elimination at size $m$ adds the sum of the $b^2$ values at odd vertices divided by $c_m$, with all previously accumulated multipliers. The left and right sources on the remaining grid are multiplied respectively by $1+p_m e^{2\pi i/m}$ and $1+p_m e^{-2\pi i/m}$, since each retained vertex is flanked by the two eliminated neighbors. The additive terms vanish except at $m=4$, where the sum is $-2$. The last grid has source $(1,-1)$ with inverse quadratic form $2/(c_2+\alpha_2)$. Also $b^{\mathsf T} b=0$ on the original grid. It follows that for $y>0$
$$
 \begin{aligned}
 b^{\mathsf T}\Lambda_M(I+y\Lambda_M)^{-1}b
     &=\frac2y
       \left(\frac1{c_4}-\frac{1+p_4^2}{c_2+\alpha_2}\right)
                    \prod_{8\le m\le M}|1+p_m e^{2\pi i/m}|^2\\
     &=\frac{2}{c_4(c_2+\alpha_2)}
                    \prod_{8\le m\le M}|1+p_m e^{2\pi i/m}|^2.
 \end{aligned}                                                       \tag{12}
$$
Use $c_2+\alpha_2=c_4(1+p_4^2)+y$. Now $D_m=c_m-\alpha_m$ satisfies $D_{m/2}=D_m(1+p_m)$ and $D_M=1$.

Let $M\to\infty$. For each fixed $m$ we have $c_m\to 1+2y/m$ and $p_m\to p(y/m)$, where $0\le p\le1$ is the unique solution with $p(u)=O(u)$ near zero of
$$
            p(u)=\frac{u+(1+u)p(u/2)^2}{1+2u}.                       \tag{13}
$$
Indeed $D_m\ge1$ gives $0\le p_m\le2y/m$. Every subsequential limit along all fixed indices has this bound and satisfies (13) at the corresponding arguments. Uniqueness follows by iterating the difference equation toward small arguments, where the factor on the difference is at most $2u$ and hence eventually below $1/2$. This also shows $p(u)\le 1-1/(1+2u)$.

Writing $p_m=p(y/m)$ for the limits, (12) and telescoping the $1+p_m$ factors give
$$
 S(y)=
    \frac{2(1-p_4)^2}{1+p_4^2+y/(1+y/2)}
    \prod_{m\ge8}\left(1-\frac{4p_m}{(1+p_m)^2}
                                      \sin^2(\pi/m)\right).            \tag{14}
$$
This is strictly positive and continuous also at zero. The product converges uniformly for all $y\ge0$, since the subtracted terms are at most $\sin^2(\pi/m)$. Continuity of the scalar factors follows also by compactness and uniqueness in (13).

To find the asymptotic let $Z=1/(1-p)$. Equation (13) is equivalent to
$$
        Z(u)=\frac{1+2u}{2+2u}
             \left(Z(u/2)+\frac1{2-1/Z(u/2)}\right).
$$
Thus $1\le Z(u)=O(1+\log(1+u))$, starting on $1\le u\le2$ and doubling. The difference $Z(u)-Z(u/2)$ is at least $1/2-O(\log(u)/u)$ and then tends to $1/2$. Consequently $Z(u)\sim\log(u)/(2\log 2)$. In the product of (14) take the limit term by term. The result is
$$
          \prod_{m\ge8}\cos^2(\pi/m)=
           \left(\frac{\sin(\pi/4)}{\pi/4}\right)^2=\frac8{\pi^2}.
$$
This proves (10). These limits describe the interpolated passage near the cusp. They do not evaluate the area of the parameter set.

The next steps treat [fixed positive displacements in the first chamber](CuspProfile.md), [each fixed change in the pairing](CuspPeaks.md) and [a growing range](GrowingChambers.md). The [exact checks](check_cusp.py) include both last-grid conventions in the scalar calculation.
