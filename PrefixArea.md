# An area formula from the logarithmic derivative of a finite orbit ratio

1 January 2027. Informal proof. A single rational function of the parameter distinguishes a primitive cusp from a satellite contact. Its inverse logarithmic derivative reads out the **incoming multiplier derivative**, including the complex phase. We use the first five eighths of a critical orbit and the same rule at every periodic angle. Summing over the entire grid gives a rational trace at each finite stage. The trace survives averaging over the cyclotomic field.

[Section 7](#7-one-universal-rational-function-gives-the-single-target-area) also gives a formula along factorials without averaging. [Section 8](#8-a-version-with-only-one-parameter-derivative) uses just three iterates and one derivative. The limits still require evaluation. This is a reduction of the area problem and a test of the quadratic recurrence. We do not know a finite expression for the resulting constant. The new argument has not been formalized in Lean.

## 1. The computation

Use $f_c(z)=z^2+c$, the parameter exterior inverse $\Psi(w)=w+\sum_{k\ge0}b_k w^{-k}$ and $e(t)=\exp(2\pi i t)$. Set
$$
 P_0=c,\quad P_{k+1}=P_k^2+c,\qquad
 D_0=1,\quad D_{k+1}=2P_kD_k,\qquad
 S_k=P_k'/D_k=\sum_{j=0}^k D_j^{-1}.
$$
Here $D_k$ is the spatial derivative of $f_c^k$ at $c$. A prime differentiates with respect to the parameter, including the starting value. For $L=8u$ put
$$
 A=S_{3u}-2S_{2u}+S_u,\qquad B=S_{5u}-2S_{4u}+S_{3u},
 \qquad F_L=B/A,\qquad
 Y_L=-\frac L4\frac{F_L}{F_L'}
     =-\frac L4\frac{A B}{A B'-B A'}.                             \tag{1}
$$
Both $A$ and $B$ may be multiplied by the same $D_{5u}$ before forming the quotient. This gives polynomial inputs even for the differentiated calculation.

For $n\ge1$ use the entire grid $G_n=\{j/(2^n-1):0\le j<2^n-1\}$. Put
$$
                       c_L(\theta)=\Psi(e(\theta)\exp(2^{-L})).
$$
Let $L$ increase through multiples of $8n$. For a ray of exact period $m\mid n$, let $V$ be the period-$m$ component at its landing point $b=g_V(1)$ with inverse multiplier $g_V$. This includes the main component and its ray at zero. Then
$$
           \boxed{\displaystyle
            Y_L(c_L(\theta))\ \longrightarrow\ m g'_V(1).}          \tag{2}
$$
At the two period-two rays the limit is $1/2$ on **both** sides. At every primitive root the limit is zero. At a satellite, the values of $F_L$ itself tend to $-i$ and $i$ in increasing angular order. Its limit at a primitive cusp is zero.

For a finite rational computation use
$$
 \widetilde c_L(z)=(1+2^{-L})z+
               \sum_{k=0}^{2^{2L}}b_k(1+2^{-L})^{-k}z^{-k}.
$$
In the algebra $\mathbb Q[z]/(z^{2^n-1}-1)$ multiply by
$$
              -\tfrac12\widetilde c_L(z^{-1}) Y_L(\widetilde c_L(z))
$$
and call the trace of this linear map $T_{n,L}$. Take zero if a denominator in the polynomial version of (1) is not invertible. For fixed $n$ this convention affects only finitely many $L$. Define
$$
       T_n=\lim_{\substack{L\to\infty\\8n\mid L}}T_{n,L},
       \qquad \mathcal T(x)=\sum_{n\ge1}e^{-nx}T_n
                               \quad(x>0).                         \tag{3}
$$
Writing $a=|M|/\pi$ for the normalized area, we obtain
$$
 \boxed{\displaystyle
  a=\lim_{x\downarrow0}\frac{x\mathcal T(x)}{\log(1/x)}
    =\lim_{N\to\infty}\frac4{N\log N}
                 \sum_{n<N}(1-n/N)^3 T_n.}                         \tag{4}
$$
The outer series converges absolutely at positive $x$. In the second expression one can use a common $L$ divisible by $8N!$ and send it to infinity first. No uniform choice of a stopping depth is assumed. Section 6 gives the connection to the Laplace recurrence and a test in which the normalized trace limit vanishes.

## 2. Radial inputs at the periodic rays

We use the periodic ray and characteristic point descriptions of [Schleicher, Theorem 1.1](https://arxiv.org/pdf/math/9711213#page=2) and [Milnor, §§2, 4, 6](https://arxiv.org/pdf/math/9905169#page=11). The parabolic point used below is the limit of the critical **value** under the return of length $m$. Every root of ray period $m>1$ has exactly two parameter rays of that period. The contact law and the zero of $g_V'$ at a primitive root are as in [RadialSum](RadialSum.md#the-cancellation-law).

Let $N=L/m$. At a satellite, write $m=pq$ with parent $U$ of period $p$, parent multiplier $\eta$ of exact order $q>1$, and $b=g_U(\eta)$. Then
$$
 g'_V(1)=-\eta g'_U(\eta)/q^2,\qquad
 c_L(\theta^\sigma)=b+\frac{\sigma\,2\pi i\,\eta g'_U(\eta)}{Nq^2}
                                  +o(N^{-1}),                      \tag{5}
$$
where $\sigma=-1$ at the smaller angle and $+1$ at the larger. For the second assertion use [VelocityPairs §§2–4](VelocityPairs.md#2-inverting-at-a-contact) directly with log height $2^{-L}$. The nearest admissible index of its formula (11) is $L/p+O(q)$, and the strip gradient costs $O(pq^3)$ to reach that radius.

At a primitive root, including $1/4$, write $C=g_V''(1)/2\ne0$. We need
$$
               c_L(\theta)=b-4\pi^2 C/N^2+o(N^{-2}).               \tag{6}
$$
Here are details of a proof using the same angular estimates. Write $b_0^*=g_V(0)$ and on the parameter exterior including infinity take a holomorphic branch of
$$
                  J(c)=\left(\frac{C}{b-b_0^*}
                                \frac{c-b_0^*}{c-b}\right)^{1/2}.
$$
It exists by simple connectivity on the sphere and is one-to-one since its square is. We have $|\Re J|\le C_1$. Indeed near $b$ write $c=b+C v^2$. The two solutions of $g_V(w)=c$ near $1$ are $1\pm v+O(v^2)$ by inversion after taking a local square root. Both are outside the unit disk, so $|\Re v|=O(|v|^2)$. Use $J=\pm(1/v+O(v))$. Away from $b$ the assertion follows from the formula.

Set $Y(x+iy)=|\Im J(\Psi(e(\theta)\exp(x+iy)))|$ for $x>0$. Its local gradient is $O(1/x)$ by the strip bound and harmonic gradient estimate. The truncation $T$ of $Y$ to any interval of length $h$ has Dirichlet integral $O(h)$ over $x>0, |y|<\pi$ by univalence and the area of the corresponding two rectangles. Constants here may depend on the root.

Use the wake $(a_0,a_0+W)$ of $V$, taking $(0,1)$ for the main component. Put $d=2^m$, $r_j=2\pi W(d-1)^2 d^{-j}$. For an irrational internal turn $1/j<v<1/(j-1)$ the angular displacement from the left endpoint has size between $r_j$ and $C_2 r_j$ in radians. This follows from the first changed floor in [the angular series](VelocityPairs.md#3-boundary-samples-at-separated-scales). At the right endpoint use $1-v$. The corresponding value of $Y$ at the boundary is $j/(2\pi)+O(1)$ by the expansion of $g_V$ at one. Use the probability on those angles from separately interpolating numerators and denominators of $1/j,1/(j-1)$ with a uniform interpolation parameter. Since the cross determinant is one, the proofs of (9) and (10) in VelocityPairs give
$$
 \big|\operatorname{avg}_{B_j}T-\textstyle\int T(0^++iy)\,d\nu_j(y)\big|^2
        \ \lesssim\ j\int_{\mathcal B_j}|\nabla T|^2\,dA.
$$
Here $\nu_j$ is that probability in angular displacement, $B_j$ the disk of radius $r_j/4$ about $r_j(1\pm i)$ on the indicated side, and $\mathcal B_j$ the containing rectangle $0<x<3r_j$, $r_j/2<\pm y<(C_2+2)r_j$. The rectangles have bounded overlap.

Put $E=|Y(r_j)-j/(2\pi)|=O(j)$ by the radial gradient bound. If $E$ exceeds a sufficiently large constant, truncate to $[j/(2\pi)-E,j/(2\pi)+E]$. For $j\le k\le j+cE$ with $c$ sufficiently small, all disk values on $B_k$ stay within $E/4$ of $Y(r_j)$ and the sampled values within $E/4$ of $j/(2\pi)$. Thus $E^3\lesssim j E$ by the last inequality and the common truncation bound. This gives $E=O(\sqrt j)$. Taking $j=N$ and moving a fixed factor in height gives $Y(2^{-L})=N/(2\pi)+O(\sqrt N)$. By $J^2=C/(c-b)+C/(b-b_0^*)$ and the real-part bound this proves (6).

For later use, (5) and (6) remain true with $\widetilde c_L(e(\theta))$. The radius change costs $O(2^{-L})$ by Cauchy on the bounded exterior image of $1<|w|\le3$. The tail beyond $J_0=2^{2L}$ at $R=1+2^{-L}$ costs at most $R^{-J_0}/\sqrt{J_0(1-R^{-2})}$ by Cauchy–Schwarz and the exterior area theorem $\sum k b_k^2\le1$.

## 3. The first part of a satellite passage

Only the incoming part of the critical orbit is needed. For the return $f_c^m$ use the local variable $a=N q^2\log(\lambda(c)/\eta)$, where $\lambda$ is the continued parent multiplier and the logarithm vanishes at $b$. Thus $c=c(a)=g_U(\eta\exp(a/(Nq^2)))$ and (5) says $a\to\sigma 2\pi i$. We will prove, with local uniform convergence near either value and also at zero, that
$$
                 F_L(c(a))\longrightarrow \exp(a/4).               \tag{7}
$$

In a coordinate $y$ centered at the continued parent point the return is
$$
        y\longmapsto r y+\beta y^{q+1}+O(y^{q+2}),
               \qquad r=\lambda^q,\qquad \beta(b)\ne0 .
$$
Indeed eliminate degrees $2$ through $q$ from $f_c^p$ by successively conjugating by $y+d_j y^j$ using $\eta^j\ne\eta$. The first resonant coefficient of the return is nonzero by [Milnor, Lemma 4.2](https://smf.emath.fr/system/files/filepdf/AST_2000__261__277_0.pdf#page=23). All coordinates and coefficients are holomorphic in $c$. Put $W=-r^{q+1}/(q\beta y^q)$. The local iteration in each determination satisfies
$$
 W_{\rm new}=\mu W+1+O(|W|^{-1/q}),\qquad
 \partial_W W_{\rm new}=\mu+O(|W|^{-1-1/q}),\qquad
 \mu=r^{-q}=e^{-a/N}.                                               \tag{8}
$$
The derivative estimate follows from the convergent expansion in $y$. For $c=b$, the critical value eventually enters an attracting petal, with $W_j=W(f_b^{jm}(b))$ asymptotic to $j$. No point on this orbit is critical, since that would give a superattracting cycle.

Write $X_j=f_c^{jm}(c)$, and $W_j=W(c,X_j)$ with the parameter dependence explicit. Uniformly on $|a|\le 5\pi/2$ we have, for a sufficiently large fixed $J$ and $J\le j\le5N/8$,
$$
        W_j=\sum_{\ell<j}\mu^\ell+O(j^{1-1/q}).                    \tag{9}
$$
Indeed the reference sum is comparable in modulus to $j$ because $(1-e^{-as})/(as)$ has no zero for $0\le s\le5/8$ on that disk. At $b$ the error up to $J$ is $O(J^{1-1/q})$ by (8), which suffices for entry by continuity at fixed $J$. While $|W_j|$ is at least half the lower comparison, summing the errors with bounded factors $\mu^{j-1-\ell}$ proves (9), with constants independent of sufficiently large $J$. Increasing $J$ makes the bound self-sustaining. The local iterate stays in the chart since $|y|\asymp j^{-1/q}$ there and consecutive $y$ values have ratio close to one.

For $s\in\{1/8,2/8,3/8,4/8,5/8\}$ take $j=sN$. With $\partial_X$ denoting the spatial derivative, we get
$$
 \frac{W_j}{N}\to h_s(a)=\frac{1-e^{-as}}a,\qquad
          \partial_X W(c,X_j)D_{jm}(c)\to e^{-as}d_*,\quad d_*\ne0.
$$
The second limit follows by differentiating from the initial mark at fixed parameter. After division by $\mu$ the factors in (8) have a product tail $1+O(J^{-1/q})$. The fixed initial product has its limit at $b$ and all factors after entry are nonzero, which gives a common $d_*$. The first convergence can be differentiated in $a$ on a smaller disk by holomorphy.

The derivative $\partial_c W(c,X_j)$ at fixed spatial input costs $O(N^{1+1/q})=o(N^2)$, since the point at the center of the coordinate moves with bounded derivative. Use $da/dc\sim N q^2/(\eta g'_U(\eta))$ and the parameter chain rule on $W_j$. It follows that
$$
 \frac{S_{sL}}{N^2}\longrightarrow
    \frac{q^2}{d_*\eta g'_U(\eta)} e^{as} h_s'(a)
     =\frac{q^2}{d_*\eta g'_U(\eta)}
                   \frac{1+as-e^{as}}{a^2}.                        \tag{10}
$$
In (1) the two second differences kill the affine terms in $s$. The first has limiting factor $-e^{a/8}(e^{a/8}-1)^2/a^2$, nonzero at both target phases and also at zero with the removable value. The second has exactly the additional factor $e^{a/4}$. This proves (7), including convergence of $a$-derivatives on smaller neighborhoods. Consequently
$$
       Y_L(c(a))\longrightarrow
                   -m\,\eta g_U'(\eta)/q^2=m g'_V(1).
$$
This works for any approaching sequence of scaled parameters in those neighborhoods for which $a$ tends to one of the indicated points. In particular, using only incoming dynamics has removed the need to find the constant term in the transit time.

## 4. Primitive return and its different scaling

At a simple parabolic point use a local coordinate $y$ and parameter $\epsilon=\epsilon(c)$ with $\epsilon(b)=0$ such that the return $f_c^m$ has the form
$$
         y\longmapsto y+y^2+\epsilon
                   +O(|y|^3+|\epsilon y|+|\epsilon|^2),\qquad
               \epsilon'(b)=-1/(4C).
$$
For example use the midpoint of the two nearby fixed points as origin and normalize the quadratic coefficient at $b$ to one, as in [RationalTurns §6](RationalTurns.md#6-local-passage-and-normalization). The simple parabolic unfolding gives a local parameter with the two fixed points at $\pm i\sqrt\epsilon$. Their multipliers are $1\pm2i\sqrt\epsilon+O(\epsilon)$. Substitution into $g_V$ gives the stated derivative. The main cusp also follows at once in the coordinate $y=z-1/2$.

Now $a=N^2\epsilon(c)$, tending to $\pi^2$ by (6). We claim locally uniformly there and also at zero
$$
               F_L(c(a))\longrightarrow 2\cos(\sqrt a/2).           \tag{11}
$$
The proof uses a comparison that stays regular when the incoming orbit crosses $y=0$. Work on $|a|\le(5\pi/4)^2$, set $r^2=a/N^2$, and use the reference orbit and factors
$$
 Y_j=-r\cot(rj),\qquad E_j=(\sin(rj)/r)^2 .
$$
All expressions are independent of the square root and regular at $a=0$. For $1\le j\le5N/8+1$ and large $N$, $|Y_j|\lesssim1/j$ and $|E_j|\asymp j^2$ since $|\sqrt a\,j/N|$ stays strictly below $\pi$. The fractional linear map
$$
       M(y)=\frac{y+r^2 t}{1-ty},\qquad t=\tan(r)/r,
$$
sends $Y_j$ to $Y_{j+1}$ and has derivative $E_j/E_{j+1}$ there.

Set $y_j=y(c,X_j)$ and $e_j=E_j(y_j-Y_j)$. For sufficiently large fixed $J$ the estimate $e_J=O(\log J)$ holds as $N\to\infty$. Indeed at $b$ the incoming variable $-1/y$ advances by $1+O(|y|)$ and hence is $j+O(\log j)$, and we use continuity through the first $J$ steps. At $Y_j$ the actual return differs from $M$ by $O(j^{-3})$ and its derivative differs by $O(j^{-2})$. Taylor's formula gives
$$
      |e_{j+1}-e_j|\lesssim j^{-1}+(|e_j|+|e_j|^2)/j^2 .
$$
Thus $|e_j|\le C_3\log j$ through $5N/8$. In fact choose $C_3$ large enough for the initial bound and the sum of the $j^{-1}$ errors, then $J$ large enough for the summable remainder under this bound. This induction keeps $y_j=O(1/j)$ in the coordinate domain.

The derivative of the true return at $y_j$ divided by $E_j/E_{j+1}$ is $1+O((1+\log j)/j^2)$. As in §3, convergence at fixed indices and the summable tail give a common nonzero $d_0$ such that at $j=sN$ for the five fractions in §3,
$$
    N y_j\to -\sqrt a\cot(s\sqrt a),\qquad
    E_j\,\partial_X y(c,X_j)D_{jm}(c)\to d_0.
$$
In particular the derivatives used as divisors do not vanish for large $N$. Differentiate the first limit in $a$ on a smaller disk, using boundedness of the explicit parameter derivative of the chart. Since $da/dc=N^2\epsilon'(c)$, this gives
$$
 \frac{S_{sL}}{N^3}\longrightarrow
       \frac{\epsilon'(b)}{2d_0 a}
            \left(s-\frac{\sin(2s\sqrt a)}{2\sqrt a}\right).        \tag{12}
$$

The second differences give the ratio $\sin(\sqrt a)/\sin(\sqrt a/2)$ with nonvanishing second difference in the denominator near $\pi^2$. At zero the divided power series in (12) is a nonzero multiple of $s^3$, so the denominator there is nonzero too. This proves (11). The $a$-derivative of its right side is nonzero at both target points. Consequently $F_L'$ in the parameter has order $N^2$ there, and $Y_L=O(N^{-1})\to0$. This proves (2). It also proves the same readout by evaluating (1) directly at the landing parameters if they are given, in which case both §§3 and 4 use $a=0$.

## 5. Summing the whole grid

Let
$$
       H_m=-\sum_{V:\,p_V=m}\overline{g_V(1)}\,g'_V(1).
$$
The sum is real by reflection. This is [the uncorrected root statistic](DoublingCorrection.md). The algebra trace is the sum over $G_n$ by evaluation at the distinct roots of unity. Formula (2) and its proof for the rational truncation show
$$
                       T_n=\sum_{m\mid n}m H_m .                   \tag{13}
$$
Indeed the two ray contributions at each root coincide and $H_1=0$. Using all the angles counts every smaller period once. This is where the factor $1/2$ in (3) enters.

Here is the input to the averaging argument, with $(x)_+=\max(x,0)$,
$$
          Q(X)=\sum_m(1-m/X)_+ H_m=a\log X+o(\log X).              \tag{14}
$$
To see it, replace $\overline{g_V(1)}$ by $\overline{g_V(0)}$ with total absolute error $O(\sum_V|g'_V(0)|^2)=O(1)$ by [uniform chart bounds](UniformContacts.md#1-the-check-for-fact-b-and-the-denominator-step). Then differentiate [LinearPhase (1)](LinearPhase.md#1-the-result) at $w=1$ using its uniform convergence on a larger disk. The use of $a$ there invokes the [joint exceptional-nullity proof](swarm/exceptional/ZeroExceptional.lean). For noninteger $X$ interpolate $XQ(X)$ linearly. In particular $H_m=O(m\log(2m))$ by taking two differences, so all Laplace sums below converge absolutely for positive argument.

For any of the kernels $g$ below,
$$
       g(t)=\int_0^\infty u g''(u)(1-t/u)_+\,du,\qquad
                         \int_0^\infty u g''(u)\,du=g(0).         \tag{15}
$$
First take $g(t)=t/(e^t-1)$, so $g(0)=1$. By (13),
$$
      x\mathcal T(x)=\sum_m g(mx)H_m
                    =\int_0^\infty u g''(u)Q(u/x)\,du.
$$
Integration by parts gives (15), and polynomial growth and exponential decay justify the exchange. Divide by $\log(1/x)$ and apply dominated convergence using $Q(y)=O(\log(2+y))$ and bounded $g''$ near zero. This proves the first equality in (4). The same proof for $g(t)=(1+e^t)^{-1}$ gives $a/2$ with $g(0)=1/2$ in (15), a form used in [the orbit rank calculation](OrbitRank.md).

For the second take
$$
             g(t)=4t\sum_{k\ge1}(1-kt)_+^3.
$$
It is zero from one onwards, tends to $g(0)=1$ at zero by the Riemann sum and is twice continuously differentiable for $t>0$. For $j=\lfloor 1/t\rfloor$,
$$
            g''(t)=12j(j+1)(1-jt)((j+1)t-1).
$$
This follows by the three elementary power sums and is nonnegative and bounded. Thus (15) follows first for $t>0$ and then at zero by dominated convergence. Substitution of (13) into the cubic sum gives $\sum_m g(m/N) H_m$ after including the factor $4/N$. Apply (15) and (14) again. Neither assertion requires one to decide whether the uncorrected statistic has the stronger first Cesàro asymptotic discussed in DoublingCorrection.

## 6. What the Laplace recurrence computes

Use the exact convolution recurrence of [OrbitCharacter §1](OrbitCharacter.md#1-selecting-one-translate-difference). With $d_j=P_j(1/4)$,
$$
 h_0(t)=t/4,\qquad h_{j+1}=2d_j h_j-h_j*h_j+t/4,\qquad
 P_j(1/4-1/(4v^2))=d_j-\int_0^\infty h_j(t)e^{-vt}\,dt .
$$
The last integral sends $t^k$ to $k!/v^{k+1}$ for $\Re v>0$. Thus one recovers the exact polynomials, their differentiated orbit and all of (1) from the recurrence. To obtain the rational coefficients in (3) take $j=2L+2$, $d=2^j$. For $1\le k\le 2^{2L}$ use
$$
           b_0=-1/2,\qquad b_k=-\frac1k[c^{-1}]P_j(c)^{k/d}.
$$
This follows from the Laurent calculation in [CuspCharacter §1](CuspCharacter.md#1-exact-coefficient-comparison), since $P_j=\Phi^d+O(c^{1-d})$ for the exterior map $\Phi=\Psi^{-1}$. The indicated fractional power has leading term $c^k$ and uses only the binomial theorem. No transcendental analytic input is required for the finite trace. Its size grows very rapidly.

Here is a limitation of the calculation. Replace $\widetilde c_L(z^{-1})$ in (3) by $P(\widetilde c_L(z))$ for any fixed complex polynomial $P$. The two limits in (4) are now **zero**. Indeed (13) holds with
$$
            H_m(P)=-\sum_{V:p_V=m} P(g_V(1))\,g'_V(1).
$$
This vanishes for $m>2(\deg P+1)$. By [the exact-period partial fractions](PeriodTrace.md#2-all-the-weak-multipliers-together) the sum without the minus sign is the coefficient of $c^{-1}$ in
$$
      P(c)\sum_{C:p_C=m}(\lambda_C(c)-1)^{-1}.
$$
For fixed $m$ each multiplier has modulus comparable to $|c|^{m/2}$ at infinity. Thus only finitely many $H_m(P)$ contribute, giving the assertion by (14)–(15) with zero leading coefficient.

## 7. One universal rational function gives the single-target area

The logarithmic derivatives in (10) and (12) give a shorter observation. It uses one common row for every grid, recovers the attachment denominator and removes the outer logarithmic average. Put
$$
     s_j=\frac{S_j'}{S_j},\qquad d_j^*=\frac{D_j'}{D_j},\qquad
     U_j=-\frac{j}{3s_j},\qquad
     Z_j=\frac j2\left(\frac1{3s_j+2d_j^*}-\frac1{3s_j}\right).       \tag{16}
$$
Only $P'_j,P''_j,D_j,D'_j$ are needed as $s_j=P''_j/P'_j-d_j^*$. For fixed $n$ take $j$ through multiples of $n$, and use the deeper radial sample at $L=j^2$. At any exact landing parameter $b$ in $G_n$, or at $c_L$ or $\widetilde c_L$ on that ray, we have
$$
 \boxed{\displaystyle
      U_j\longrightarrow m g'_V(1),\qquad
      Z_j\longrightarrow \tfrac m2(1-q)g'_V(1).}                    \tag{17}
$$
Use $q=1$ at primitive cusps. In fact the divisibility requirement on $j$ can be omitted, as shown below. Thus in the same rational algebra as before,
$$
 \boxed{\displaystyle
       a=\lim_{k\to\infty}\lim_{j\to\infty}\,
           \frac1{k!}\operatorname{Tr}_{z^{2^{k!}-1}=1}
             \left(\widetilde c_{j^2}(z^{-1})
                         Z_j(\widetilde c_{j^2}(z))\right).}          \tag{18}
$$
The rational formula uses no comparison of angles, root labels, period filters or choices of logarithm. Again use zero if an inverse fails at a finite stage. This possibility disappears for all sufficiently large $j$ at each fixed grid.

### 7.1. Two logarithmic derivatives

Write $J=\lfloor j/m\rfloor$. In §§3 and 4 use the large index $J$ instead of $N$, and time $s=1$. This time a small fixed disk of $a$ about zero suffices in both proofs. The reference sums and sine factors satisfy exactly the same comparisons there, including up through $J+O(1)$ steps. The scaled parameters of all three samples above tend to zero by (5) and (6). At a satellite put $\alpha(c)=q^2\log(\lambda(c)/\eta)$, $a=J\alpha(c)$. By (10) the limiting shape of $S_{mJ}/J^2$ is a nonzero constant times $(1+a-e^a)/a^2$. That of $J^{1+1/q}D_{mJ}$ is a nonzero constant times
$$
                 e^{-a}\left(\frac{1-e^{-a}}a\right)^{-1-1/q}.
$$
Indeed use the limit of $\partial_X W\,D_{mJ}$ and $W_J/J$ in §3. The spatial derivative $\partial_X W$ is a nonzero factor times $W_J^{1+1/q}$ on the chosen branch, with that factor tending locally uniformly to a constant. The branch is fixed on the small $a$-disk by continuity from the unperturbed incoming orbit. Taking logarithmic derivatives at the approaching values gives
$$
                  \frac{s_j}{J\alpha'(b)}\to\frac13,\qquad
             \frac{d_j^*}{J\alpha'(b)}\to\frac{1/q-1}{2}.           \tag{19}
$$
For the change from $mJ$ to $j$, the bounded number of extra derivative factors in $D_j$ tend locally uniformly to nonzero constants. Each extra summand in $S_j$ costs $O(J^{1+1/q})=o(J^2)$. All limits are holomorphic on a neighborhood and Cauchy justifies differentiation.

At a primitive cusp $a=J^2\epsilon(c)$. By (12) and the limit with $E_J$, the shapes of $S_{mJ}/J^3$ and $J^2 D_{mJ}$, up to nonzero factors, are
$$
    \frac{1-\sin(2\sqrt a)/(2\sqrt a)}{a},\qquad
                      \frac{a}{\sin^2\sqrt a}.
$$
The extra summands cost $O(J^2)$ here, so in exactly the same way
$$
                 \frac{s_j}{J^2\epsilon'(b)}\to-\frac15,\qquad
            \frac{d_j^*}{J^2\epsilon'(b)}\to\frac13.                 \tag{20}
$$
Thus in (19) the two scaled denominators $3s_j$ and $3s_j+2d_j^*$ have limits $1$ and $1/q$. In (20) they have limits $-3/5$ and $1/15$, both nonzero. This proves (17), using $g'_V(1)=-1/\alpha'(b)$ at satellites.

### 7.2. Why the coefficient is the right one

For fixed $n$ the inner limit with normalization $1/n$ is
$$
       \sum_{m\mid n}\sum_{V:p_V=m}
                 \frac mn(1-q)\,\overline{g_V(1)}\,g'_V(1)
       =\sum_{p\mid n}\sum_{U:p_U=p}\frac pn
                       \sum_{\eta^{n/p}=1}
                        \overline{g_U(\eta)}\,\eta g'_U(\eta).       \tag{21}
$$
Indeed a nontrivial mark $\eta$ on the right has exact order $q>1$ and shares its location with the mark $1$ on a child of period $m=pq$. The two terms have weights $p/n$ and $m/n$ respectively. Substitute $\eta g'_U(\eta)=-q^2g'_V(1)$. Every nonzero term belongs to exactly one such pair.

The right side of (21) is precisely the multiplier derivative sum at target one in [SingleTarget §§3 and 5](SingleTarget.md#3-root-sums), counting both analytic labels at a collision. In that notation, for $K=n/p$ a label $g_U(v)$ with $v^K=\eta_0$ has $\eta_0$ times its derivative equal to $v g'_U(v)/K$. By (11) there, (21) equals $\sum_{p\mid n}a_p+o(1)$, with $a_p$ the normalized period area. The factorial limit and the joint nullity theorem give (18).

Here is a further consequence of using the same function on every grid. The change of $Z_j$ in (16) to $2Z_j-Z_{2j}$ preserves (17) and (18). At a fixed escaping parameter $c$ with $S'(c)\ne0$, where $S=\sum_{k\ge0}D_k^{-1}$, this new function tends to zero. In fact $s_j$ converges to $S'/S$ with a doubly exponential error locally there. The function $S$ is nonzero by the [exterior identity](ExteriorDisk.md), and $d_j^*/2^j\to\Phi'/\Phi$ by the spatial Böttcher equation. Thus $Z_j=-jS/(6S')+o(1)$. The possible exceptions here form a discrete set, since $S=1+1/(2c)+O(c^{-2})$ at infinity.

At a fixed parameter inside a period-$p$ component with nonzero multiplier $\lambda$, away from the eventually periodic critical orbits and zero derivatives of the limiting cycle points, one has
$$
        d_j^*/j\to \lambda'/(p\lambda),\qquad
                   s_j/j\to-\lambda'/(p\lambda).
$$
Indeed in each residue class the orbit converges locally uniformly to a holomorphic cycle point. Each whole block of $p$ spatial derivative factors tends to $\lambda$, so its logarithmic derivative tends to $\lambda'/\lambda$. The parameter derivatives $P_j'$ converge to nonzero values in each class, giving the second limit. The excluded sets are null by analyticity. No periodic point can be constant on a parameter disk by the polynomial equation.

Consequently $2Z_j-Z_{2j}$ tends almost everywhere in the component to $-p\lambda/(3\lambda')$. Neither pointwise limit justifies integration of the rational functions, whose poles can move. There is, however, an immediate bounded alternative on $|c|\le2$,
$$
      \lim_{j\to\infty}\int_{|c|\le2}
            \frac{|s_j|^2}{|s_j|^2+|s_j+d_j^*|^2}\,\frac{dA}{\pi}
                     =a .                                         \tag{22}
$$
Use any values in $[0,1]$ at isolated undefined points. This is dominated convergence, since $s_j+d_j^*=P_j''/P_j'$. The two entries in this formula form a rational map to the projective line. The extra integral in (22) still needs evaluation.

## 8. A version with only one parameter derivative

One can also use the grid index $n$ in the observed function to shorten the list of derivatives. For $j$ divisible by $n$, with the same sample depth $L=j^2$, put
$$
 \begin{aligned}
        R_j&=P_{j+n}-P_j,\\
        U_{j,n}^*&=\frac{j^2}{2n}\frac{R_j}{P'_j},&
        B_{j,n}&=\frac jn\left(1-\frac{R_{j+n}}{R_j}\right)-1,\\
        Z_{j,n}^*&=\frac12 U_{j,n}^*\left(1-\frac1{B_{j,n}}\right).
 \end{aligned}                                                       \tag{23}
$$
The index $n$ in $R_j$ is suppressed. Then $U_{j,n}^*$ and $Z_{j,n}^*$ may replace $U_j$ and $Z_j$ respectively in (17) and (18), with this divisibility restriction, and $B_{j,n}\to 1/q$ including at primitive cusps.

To check this, put $J=j/m$ and $\ell=n/m$. At a satellite the proof in §7 gives $W_J\sim J$ and
$$
     \partial_X W(c,X_J)P'_j
           =-\frac{J^2 q^2}{2\eta g'_U(\eta)}+o(J^2).
$$
The time increment by $\ell$ returns changes $W$ by $\ell+o(1)$ from (8) since $J\alpha(c)\to0$. The spatial coordinate $y$ changes by $O(J^{-1-1/q})$, a relative $O(1/J)$, so $\partial_X W(c,X_J)R_j=\ell+o(1)$. This proves the limit of $U_{j,n}^*$ with its factor $1/2$. For the ratio note that
$$
        \frac{R_{j+n}}{R_j}=(f_c^n)'(P_j)+O(|R_j|).
$$
Here the error is $o(J^{-1})$ since $n$ is fixed. A single return has derivative in $y$ at $y_J$
$$
         r+(q+1)\beta y_J^q+O(y_J^{q+1})
                =1-\frac{1+1/q}{J}+o(J^{-1})
$$
by the definition of $W$, with $r=1+o(J^{-1})$. A coordinate change back to $X$ alters the derivative by a factor $1+O(J^{-1-1/q})$. On multiplying over $\ell$ returns the coefficient of $1/J$ is multiplied by $\ell$, as needed.

At a primitive cusp $y_J\sim-1/J$ and $\epsilon=o(J^{-2})$. The same calculation gives a spatial displacement $\ell/J^2+o(J^{-2})$ in the $y$ coordinate, with return derivative $1-2/J+o(J^{-1})$. Moreover $\partial_X y(c,X_J)P'_j\sim J\epsilon'(b)/3$ by differentiating $-\sqrt a\cot\sqrt a$ at zero as in §4. Hence $U_{j,n}^*\to0$ and $B_{j,n}\to1$. This proves all the assertions about (23).

[Two fixed point traces](MultiplierPoles.md) recover the scalar in (21) without a radial limit. [The singularities](PrefixBoundary.md) of the Laplace series in (3) also give obstructions to low-order differential equations.

The accompanying [exact checks](check_prefix_area.py) include the finite orbit identities, the two primitive and satellite series calculations, the cubic kernel and finite arithmetic checks on the rank construction. These tests concern algebra and indexing. The limiting arguments and the finite-value problem are separate.
