# Comparing the error of an inverse moment with the Laurent tail

Informal proof for review, 31 December 2026. The inverse moment from [JumpMeasure](JumpMeasure.md) can be evaluated as a convergent sum of moments of a positive contraction. Here we compare the **remaining errors** on two different scales. At moment order $k$ the effective cutoff in the ordinary area series is on the scale $\log k$. We give both a pointwise estimate and an absolute integrability result which does not assume a rate for the area series.

Use $a=|M|/\pi$, $\Psi(w)=w-1/2+\sum_{n\ge1} b_n w^{-n}$ for the inverse parameter map, and $\Phi=\Psi^{-1}$. Write
$$
 f(w)=\Psi(-1/w)+1/w+1/2,\qquad
 h(u)=-1/\Phi(-2/u),\qquad T v=v\circ h .
$$
Both disk functions are extended at zero. Work in the Dirichlet space of analytic functions vanishing at zero, with squared norm $\|v\|^2=\int_{\mathbb D}|v'|^2\,dm=\sum_{n\ge1}n|v_n|^2$ and $dm=dA/\pi$. Thus $\|f\|^2=1-a$. The operator $S=2T^*T$ satisfies $0\le S\le I$ by [TipContraction §5](TipContraction.md#5-sharp-squared-norm-and-strictness). Let $\nu$ be its spectral measure at $f$. This measure has no mass at zero by injectivity.

For $L\ge1$ set
$$
 \begin{aligned}
 A(L)&=\sum_{n>L}n b_n^2,&
 H(L)&=\int_{(0,1]}\frac{1}{1+e^L x}\,d\nu(x),\\
 B(L)&=\nu((0,e^{-L}]),&
 R(L)&=\int_{(0,1]}(1-x)^{\lfloor e^L\rfloor}\,d\nu(x).
 \end{aligned}
$$
Thus $R$ is the residual in [JumpMeasure §6](JumpMeasure.md#6-a-lower-bound-for-the-cost-of-recovering-the-inverse-moment). Our comparison is
$$
 \boxed{\displaystyle
    \int_1^\infty
     \big(|H(L)-A(L)|+|B(L)-A(L)|+|R(L)-A(L)|\big)\frac{dL}{L}
       <\infty .}                                                  \tag{1}
$$
In particular, even if logarithmic moments diverge, the two distributions of $\log n$ and $\log\max(1,\log(1/x))$, with masses $n b_n^2$ and $d\nu(x)$, have integrably close tails.

For fixed $p>0$ we also have, for large $L$ and $C L\le m\le e^L$,
$$
 \boxed{\displaystyle
   A(m)-C_p\big((L/m)^4+L^{-p}\big)
       \ \le\ H(L)\ \le\ A(c L)+C e^{-cL} .}                      \tag{2}
$$
Here $c,C>0$ are absolute constants. Both $B$ and $R$ obey bounds of the same form, changing constants. In particular $m=L(\log L)^2$ gives an additive error $O((\log L)^{-8})$ on the lower side, smaller than the unavoidable order $(\log L)^{-5}$ from the main cusp.

## 1. The variational problem and the upper bound

Put $t=e^{-L}$, $g=S(S+t)^{-1}f$. Completing the square gives
$$
 \begin{aligned}
  1-a-H(L)
    &=\min_v\left(\|v\|^2+\frac2t\|T(v-f)\|^2\right)
      =\|g\|^2+\frac2t\|T(g-f)\|^2,\\
 H(L)&\ge \|f-g\|^2,\qquad
 g=T^*\xi,\qquad \xi=2T(S+t)^{-1}f,\qquad \|\xi\|\le C e^{L/2}.
 \end{aligned}                                                       \tag{3}
$$
The second line follows directly from spectral calculus. In particular $\|g\|\le1$. The analytic inverse of the germ $h$ maps a fixed small disk into a compact disk in $\mathbb D$, since $h'(0)=1/2$. There $|g-f|\le C e^{-L/2}$ by the first line and the Dirichlet evaluation bound on $T(g-f)$. Cauchy's estimates show that through order $c L$ the norm of the coefficient difference is $O(e^{-cL})$ for some sufficiently small $c>0$. Using $\|g\|^2\le1-a-H(L)$ proves the upper bound.

## 2. Angular localization for the minimizing function

The only contact of $\overline{h(\mathbb D)}$ with the circle is $1$, and
$$
                   |1-h(u)|\le C(1-|h(u)|) .                        \tag{4}
$$
Indeed by [JumpMeasure §1](JumpMeasure.md#1-the-exact-random-tree) the positive Taylor coefficients of $h$ sum to one and include the first two degrees. This gives continuity and strict inequality elsewhere on the closed disk. Near one use $h=e^{-Z}$ and $|Z|\le C\Re Z$ from [TipContraction (2)](TipContraction.md#1-sector-and-shift-of-the-fixed-point).

The derivative $G=g'$ has the representation
$$
       G(z)=\int_{\mathbb D}
         \frac{\xi'(u)\overline{h'(u)}}{(1-z\overline{h(u)})^2}\,dm(u) .
$$
This follows by testing $T^*$ against monomials. For $|z|\le1$ and $|1-z|\ge\delta$, $0<\delta\le1$, (4) implies $|1-z\overline{h(u)}|\ge c\delta$. The bound persists, with a smaller constant, in a disk of radius $c_0\delta$ around $z$. Thus $G$ is holomorphic there and bounded by $C e^{L/2}\delta^{-2}$ by (3), since $h$ is univalent into the disk. The same conclusion holds for $\theta\mapsto G(r e^{i\theta})$ in a complex neighborhood of real angles with $|1-r e^{i\theta}|\ge\delta$, of width $c_1\delta$.

Here and below $\Pi_{\ge m}$ cuts to angular Fourier frequencies $|n|\ge m$ at each radius, acting on plane $L^2$ of the disk. Let $0\le\varphi\le1$ be a smooth angular cutoff at a fixed radius, supported where $|1-r e^{i\theta}|\ge\delta$, with
$$
         \|\partial_\theta^j \varphi\|_\infty\le C_j \delta^{-j},
             \qquad \|\partial_\theta^j \varphi\|_1\le C_j\delta^{1-j}
                         \quad(j\ge1).
$$
For $e^{-2L}\le\delta\le1$ and $m\ge C_0 L/\delta$ we claim, for any $p>0$,
$$
 \|\Pi_{\ge m}(\varphi G)\|_{L^2(d\theta)}
     \le C_p L^{-p}\big(1+\|G(r e^{i\theta})\|_{L^2(d\theta)}\big). \tag{5}
$$
Constants are uniform for a family with fixed cutoff bounds.

To prove this, first take a cutoff $\chi$ identically one on $\operatorname{supp}\varphi$, between zero and one and supported where $|1-r e^{i\theta}|\ge\delta/2$. With $J=\lfloor L\rfloor$, arrange derivative bounds $(C J/\delta)^j$ through order $J$. Convolve the indicator of a $\delta/4$ neighborhood of the support with $J+1$ normalized interval kernels of width $\delta/(8(J+1))$. Each differentiation can be assigned to a separate kernel whose derivative has total variation $O(J/\delta)$. Hence by Cauchy's estimate and the product rule,
$$
     \|\partial_\theta^J(\chi G)\|_\infty
         \le C e^{L/2}\delta^{-2}(C'J/\delta)^J .
$$
The $L^2$ tail of $\chi G$ above $m/2$ is $O(e^{-L})$ by taking $C_0$ sufficiently large. After multiplying by $\varphi$, the low frequencies of $\chi G$ can reach the desired tail only through frequencies of $\varphi$ above $m/2$. These have total absolute coefficient sum $O_p((m\delta)^{-p})$ by integration by parts at a sufficiently high fixed order. This proves (5).

## 3. The lower estimate at one scale

Write $F=f'$. Two bounds at the contact point will be useful. For $0<\delta<1$,
$$
   \int_{|1-w|<\delta}|F(w)+1|^2\,dm(w)\le C\delta^4,\qquad
   \int_{|\arg w|<\delta}|F(w)|^2\,dm(w)\le C\delta .               \tag{6}
$$
All disk integrals are within $\mathbb D$. For the first, the image of the disk portion under the univalent map $w\mapsto\Psi(-1/w)$ lies within $O(\delta^2)$ of $-2$ by [TipMass (9)](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches) for small $\delta$. Its derivative therefore has the required squared integral, and $1-w^{-2}=O(\delta)$ there. For the angular estimate split at $1-|w|=\delta$. The outer part uses the first bound with a larger disk. In the inner part $F$ is bounded on the indicated angles by the same quadratic expansion and Cauchy's estimate at distance comparable to $1-|w|$, and by regularity near zero. This proves (6).

Take a smooth even angular multiplier $Q_m$ with symbol $q(n/m)$ equal to zero on $[-1/2,1/2]$, equal to one outside $(-1,1)$ and with $0\le q\le1$. The kernel of $I-Q_m$ has $L^1$ norm outside angular distance $\delta$ bounded by $C_p(m\delta)^{-p}$ for $m\delta\ge1$. Indeed summation by parts $j$ times gives $C_j m(1+m|\theta|)^{-j}$ for $|\theta|\le\pi$, using the absolute sum of the $j$-th differences and also the trivial sum.

For integer $m$ in (2) set $\delta=K L/m$ with fixed $K$ sufficiently large, increasing the constant in $m\ge C L$ so $\delta\le1/20$. Then
$$
       \|\mathbf1_{|1-w|\ge2\delta}\,Q_m G\|_2\le C_p L^{-p} .
$$
To see this, take a smooth cutoff zero on $|1-w|\le\delta$ and one for $|1-w|\ge3\delta/2$, with the bounds of §2 at every radius. The derivatives in angle are supported on arcs of total length $O(\delta)$. Apply (5) with threshold $m/2$ and integrate in radius, using $\|G\|_2\le1$. The complementary input is separated from the output region by at least $\delta/2$ in angle at each radius, so the kernel bound suffices.

Similarly
$$
       \|\mathbf1_{|1-w|<2\delta}\,Q_m F\|_2\le C\delta^2+C_p L^{-p}.
$$
Indeed $Q_m F=Q_m(F+1)$, and on $|1-w|<3\delta$ apply (6) before the contraction. The remaining input again uses the kernel bound. Now
$$
     H(L)\ge\|F-G\|_2^2
       \ge\|\mathbf1_{|1-w|\ge2\delta}\,Q_m(F-G)\|_2^2
       \ge\|Q_m F\|_2^2-C\delta^4-C_p L^{-p}.
$$
All terms $n>m$ in $f$ have derivative frequency $n-1\ge m$, so this proves the lower bound. Rounding $m$ down and adjusting constants covers real $m$.

## 4. Summation without assuming any logarithmic moment

For the absolute comparison the cost of using a smaller cutoff near the contact point has to be paid locally. Use a smooth real partition $\sum_{l\ge0}\varphi_l(\theta)^2=1$ away from $\theta=0$, where $0\le\varphi_l\le1$. Take angular distances to zero comparable to $\delta_l=2^{-l}$ on each support, with bounded overlap and the derivative bounds in §2. Such a partition follows by normalizing smooth bumps on dyadic annuli, including a cutoff on the large arc. Then put $m_l=K L/\delta_l$. By (3), orthogonal angular projection and (5), with a sufficiently large fixed $K$,
$$
      H(L)\ \ge\
        \sum_{l\ge0}\|\Pi_{\ge m_l}(\varphi_l F)\|_2^2-O(L^{-2}).    \tag{7}
$$
Indeed take first $l\le L$ and use (5) at a fixed multiple of $\delta_l$ in place of $\delta$, since $|1-r e^{i\theta}|\gtrsim\delta_l$ on the support. Sum the squared errors for $G$ and apply Cauchy–Schwarz, taking $p=4$. The omitted terms with $l>L$ cost $O(2^{-L})$ by (6).

For $X\ge2$ let $D_X$ be the angular multiplier
$$
         \min(\log X,\log\max(1,|n|)).
$$
Integrate (7) in $1\le L\le X$ against $dL/L$. On every angular frequency, passing from threshold $L$ to $K L/\delta_l$ reduces the integral by at most $\log(K/\delta_l)$. Since $\sum_l\log(K/\delta_l)\|\varphi_l F\|_2^2<\infty$ by (6), we obtain
$$
        \int_1^X H(L)\frac{dL}{L}
               \ge\sum_l\langle D_X(\varphi_l F),\varphi_l F\rangle-O(1).
                                                                    \tag{8}
$$
The constants are independent of $X$.

The right side equals $\langle D_X F,F\rangle+O(1)$. Indeed up to a bounded multiplier error the quadratic form on any $Y$ is
$$
           \frac12\int_{1/X}^1\|Y(r e^{i(\theta+t)})-Y(r e^{i\theta})\|_2^2
                         \frac{dt}{t}.
$$
For a frequency $n$ this uses the integral of $(1-\cos(nt))/t$. Split at $1/|n|$ and integrate the cosine by parts on the large side. For the localized forms the difference in squared increments is bounded in modulus by
$$
  |F(r e^{i(\theta+t)}) F(r e^{i\theta})|
           \sum_l|\varphi_l(\theta+t)-\varphi_l(\theta)|^2 .
$$
The sum is at most $C\min(1,t^2/d(\theta,0)^2)$ by the support and derivative bounds, and likewise with $\theta+t$ in place of $\theta$. Split the product by the arithmetic mean of the two squares and integrate. The error is at most a constant times
$$
              \int |F(w)|^2(1+\log^+(1/|\arg w|))\,dm(w)<\infty ,
$$
again by (6). This proves the assertion about (8).

As $F=f'$ the difference between $\langle D_X F,F\rangle$ and $\int_1^X A(L)\,dL/L$ is uniformly bounded, since changing $n-1$ to $n$ in the clipped logarithm costs at most $\log 2$. Therefore the signed integral of $A-H$ is bounded above. The negative part has finite integral by the upper bound in (2), since
$$
            \int_1^\infty(A(cL)-A(L))\,dL/L\le \|f\|^2|\log c|
$$
for $0<c<1$, extending the same sum $A$ down to zero. This proves the first absolute estimate in (1).

## 5. Spectral tails, powers and logarithmic moments

For large $L$,
$$
 \begin{aligned}
  H(2L)-e^{-L}&\le B(L)\le H(L/2)+e^{-L/2},\\
  B(2L)-e^{-L}&\le R(L)\le B(L/2)+\exp(-e^{L/2}/2).
 \end{aligned}
$$
Split the spectral integrals at the indicated thresholds and use $\|\nu\|\le1$. In the second line use $1-kx\le (1-x)^k\le e^{-kx}$. The integral of the difference of any two constant dilations of a bounded monotone function under $dL/L$ is finite. This proves the rest of (1), and (2) transfers with changed constants.

For any $\alpha>0$ and any of these tails put
$$
        M_\alpha(Y,X)=\alpha\int_1^X(\log L)^{\alpha-1}Y(L)\,dL/L .
$$
For $A$ and $B$ these are respectively the $\alpha$-moments clipped at $\log X$ of the two log variables following (1). Either all four moments stay bounded, or
$$
     M_\alpha(Y,X)\sim M_\alpha(A,X)
                 \qquad(Y=H,B,R,\quad X\to\infty).                 \tag{9}
$$
For any fixed $0<\epsilon<1$, (2) bounds each $Y(L)$ between $A(L^{1+\epsilon})$ and $A(L^{1-\epsilon})$ up to an error integrable for this weight. In particular the lower bound for the moment is $(1+\epsilon)^{-\alpha}M_\alpha(A,X)-O_\epsilon(1)$ by substitution and monotonicity of the integral in its endpoint. The upper bound is $(1-\epsilon)^{-\alpha}M_\alpha(A,X)+O_\epsilon(1)$. This proves (9) by sending $\epsilon$ to zero after $X$ tends to infinity. For example there is divergence for $\alpha\ge5$ by [JumpMeasure (9)](JumpMeasure.md#6-a-lower-bound-for-the-cost-of-recovering-the-inverse-moment).

In particular,
$$
    \int_1^\infty\left|
       \sum_{n>L}n b_n^2-
       \left(1-a-2\sum_{j<\lfloor e^L\rfloor}
                     \langle p,(I-P)^j p\rangle\right)
                  \right|\,\frac{dL}{L}<\infty ,
$$
where $p=-Tf$ and $P=2TT^*$ as in [JumpMeasure (8)](JumpMeasure.md#5-an-inverse-moment-of-a-positive-walk). The logarithmic scale is forced here by the analytic extension of the adjoint through the circle away from a single contact. Even though the two sets of coefficients are obtained in different ways, this comparison gives no second normalization of their common total $1-a$. A finite area evaluation remains open.
