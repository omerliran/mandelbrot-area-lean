# A return process for the exterior Mandelbrot map

Informal proof, December 30, 2026. This process comes from the binomial factors of [the marked multiplier equations](CycleArrays.md#7-a-local-integer-formula-for-arbitrary-moments). We also prove its connection to the exterior map directly from the critical orbit.

The probability laws in §§1–4 give a signed diagonal for area. The main analytic results are (15)–(16) on exponential divergence off the physical interval, (24)–(28) on continuation after summation, and (30)–(33) on cancellation at the endpoint. A finite closed form for the endpoint remains open.

## 1. A fair-coin process

Start in state $0$. From state $l\ge0$ reset to zero with probability $1/2$. Otherwise toss a fair coin until the $(2l+1)$st head and use the number $m$ of tosses as the next state. Use fresh independent coins for every choice. Equivalently, with generalized binomial coefficients,
$$
          P(l,m)=2^{-m-1}\binom{m-1}{2l},\qquad m\ge0.              \tag{1}
$$
A transition to $m$ costs $m+1$, including a cost of one at the reset. Write $T$ for the first positive return time to zero and $A$ for the total cost through this return. Put
$$
  U(x,z)=\mathbb E[x^A z^T],\quad
  u_j(x)=\mathbb E[x^A\mathbf1_{\{T=j\}}],\quad
  P_x(l,m)=x^{m+1}P(l,m).
$$
These are well-defined on the closed unit disks. In particular $u_j(1)=2^{-j}$. Between resets the state increases at least by $l+1$, so $A\ge2^T-1$.

Use $\Phi$ for the parameter exterior map normalized by $\Phi(c)/c\to1$ and write
$$
            B(x)=-1/\Phi(-2/x),\qquad B(0)=0.
$$
On $|x|<1$ we have
$$
 \boxed{\displaystyle
   \frac{x B'(x)}{B(x)}
       =\frac{1-U(x,1/2)}{1-U(x,1)}
       =1+\frac{\mathbb E[(1-2^{-T})x^A]}{1-\mathbb E[x^A]} .}    \tag{2}
$$
This gives the logarithmic derivative of the actual exterior map. We will also recover the probabilities in (1) from the signed moments of the marked arrays.

### 1.1. Proof from the orbit

Put $c=-2/x$, $X_0=c$, $X_{i+1}=X_i^2+c$ and $d_j=2^j\prod_{i<j}X_i$. For $0<x<1$,
$$
                        u_j(x)=-2^j/d_j,\qquad j\ge1.              \tag{3}
$$
Indeed the sum of $P_x(l,m)y^m$ over strictly positive $m$ is
$$
                    \frac x2 \left(\frac{xy}{2-xy}\right)^{2l+1}.
$$
Start at the final reset, with weight $x/2$ independent of the previous state. Define $y_0=1$, $r_i=xy_i/(2-xy_i)$, $y_{i+1}=r_i^2$. Each nonreset step summed backwards takes $y_i^m$ to $(x/2)r_i y_{i+1}^l$. At initial state zero this gives $(x/2)^j\prod_{i=0}^{j-2}r_i$. But $r_i=2/(x X_{i+1})$ by the quadratic recurrence. This proves (3) and gives equality as analytic functions on the disk, with removable values at zero.

For completeness, the finite sums through $j=k$, including $d_0=1$, satisfy
$$
      \sum_{j=0}^k\frac1{d_j}=\frac{X_k'}{d_k},\qquad
      \sum_{j=0}^k\frac{2^j}{d_j}
                     =\frac{2^k X_k}{c\,d_k}.
$$
Here the prime differentiates in $c$. Both identities follow by induction. By (3) their ratio tends to the middle expression in (2), since $|U(x,1)|\le U(|x|,1)<1$. The same ratio is $c X_k'/(2^k X_k)$. This converges to $c\Phi'(c)/\Phi(c)$ by the exterior Green function limit, as in [CenterResidues](CenterResidues.md#the-periodic-orbit-interpretation). This is the left side of (2).

## 2. Every inverse power of the multiplier

For $n\ge1$, $D=2^n$ and $c=-2/x$ put
$$
        Z_{n,j}(x)=\sum_{f_c^n(y)=y}\frac1{((f_c^n)'(y))^j}.
$$
Each point is counted, including all markings of shorter orbits. For $b=2r+e$, $r\ge0$ and $e\in\{0,1\}$, define
$$
    P_{b,x}(l,m)=
          (x/2)^{m+1+r+e}\binom{m-r-1}{2l+e}.
$$
Thus $P_{0,x}=P_x$. Use $\operatorname{tr}_{\rm cyc}$ to mean the sum of products over closed paths with a distinguished starting time. No operator trace-class assertion is needed on the boundary. Then on $|x|\le1$,
$$
 \boxed{\displaystyle
        \sum_{j=1}^{b+1} Z_{n,j}(x)
               =-D^{-b-1}\operatorname{tr}_{\rm cyc}P_{b,x}^n .}    \tag{4}
$$
At $x=0$ use limiting values. For even $b$ all path weights are nonnegative at $0\le x\le1$. In particular every coefficient on the left at zero is nonpositive for even $b$.

To prove (4), denote by $C$ the parameter indeterminate in the polynomial basis of [CycleArrays](CycleArrays.md), to distinguish it from the external argument $c$. Expand the rational identity from its §2 at infinity,
$$
   \sum_{f_c^n(y)=y}\frac1{(f_c^n)'(y)-t}
       =\sum_i\frac{v_i}{c-c_i}
       =\frac{(-1)^n(t-1)}D
                    \sum_{k\ge0} c^{-k-1}\mathcal L(C^k).
$$
Divide by $1-t$ and extract $t^b$. In (15) there the constraint forces $a_i=2m_i+e$ at every site, with
$$
                   k+1=\sum_i m_i+n(1+r+e).
$$
The sign from $c^{-k-1}=(-x/2)^{k+1}$ cancels the $k$-dependent sign. The local product is precisely the one from $P_{b,x}$ after reversing the cycle. This proves the formula near zero.

Each nonzero closed path visits a state $m\le r$, since a transition to $m>r$ requires $m\ge2l+e+r+1$. Cut at such a visit. For $|x|\le1$ the absolute row sum with an extra factor $(1+m)^d$ for integer $d\ge0$ is bounded by a polynomial in $l$. Indeed the finitely many terms $m\le r$ grow at most as $(1+l)^r$, and for $m>r$ the index $m-r$ under the weights at $x=1$ is distributed up to a constant as the time for $2l+e+1$ heads. Its moment of order $d$ is $O_d((1+l)^d)$ by the sum of independent geometric variables. Iterating a fixed number of times from the bounded state proves absolute uniform convergence of the cyclic sum. The rational left side has no poles on this disk, since the dynamical multipliers can vanish only at centers and those parameters have modulus strictly below two. This gives (4) on the stated disk.

For $b=0$ the paths are concatenations of independent returns. In formal series in $z$,
$$
    \sum_{n\ge1}\frac{z^n}n\operatorname{tr}_{\rm cyc}P_x^n
                   =-\log(1-U(x,z)).
                                                                    \tag{5}
$$
Indeed on a path with $j$ returns, marking one visit to zero and then rotating it to the starting time gives a factor $n/j$. The $j$ successive excursions sum to $U^j$. This also follows by truncating the states at a finite height and then taking each coefficient to its limit. Equations (3)–(5) connect the positive return law with the signed periodic trace without an assumed correspondence between real centers and real cycles.

### 2.1. The full boundary check at $x=1$

The orbit map for $c=-2$ gives $D/2$ multipliers $-D$, $D/2-1$ multipliers $D$ and one multiplier $D^2$, by doubling angles and including the fixed point $2$. Thus with $q=D^{-1}$,
$$
         Z_{n,j}(1)=q^{2j}-q^j+\mathbf1_{\{2\mid j\}}q^{j-1}.
$$
For example $\operatorname{tr}_{\rm cyc}P_1^n=1-q$ for the chain (1), agreeing with $U(1,z)=z/(2-z)$. More generally
$$
  \operatorname{tr}_{\rm cyc}P_{b,1}^n
   =\begin{cases}
         (1-q-q^2+q^{b+3})/(1-q^2),&b\text{ even},\\
         -q^2(1-q^{b+1})/(1-q^2),&b\text{ odd}.
     \end{cases}
$$
These are evaluations for all $b,n$ using only finite geometric sums.

## 3. Two probability laws and a signed diagonal

Let $L(x)=xB'(x)/B(x)=1+\sum_{m\ge1}\ell_m x^m$. The coefficients $\ell_m$ are nonnegative by (2). More precisely, if $(A_i,T_i)$ are independent copies of the excursion data, then
$$
      \ell_m=\sum_{j\ge1}
        \mathbb E\left[(1-2^{-T_j})
                      \mathbf1_{\{A_1+\cdots+A_j=m\}}\right]\le1.
$$
The events for different $j$ are disjoint. As $x\uparrow1$ the Green function tends to zero, and $B(x)>0$ on $(0,1)$, so $B(x)\to1$. Integration of (2), using $B'(0)=1/2$, gives
$$
   \boxed{\displaystyle
          \sum_{m\ge1}\ell_m/m=\log2,\qquad
          B(x)=x\exp\left(\sum_{m\ge1}\frac{\ell_m}m(x^m-1)\right).} \tag{6}
$$
Thus the law with generating function $B$ is one plus a compound Poisson variable of intensity $\log2$ with jump probabilities $\ell_m/(m\log2)$.

A different law is given by
$$
                    D(x)=2-x/B(x).
$$
Here $D(x)$ denotes a function, separate from the count $2^n$ in §2. The coefficients of $D$ are nonnegative and sum to one. To prove this, put $F_0=1$ and
$$
      F_{j+1}=F_j^2-(x/2)^{2^{j+1}-1},\qquad
         \eta_j=F_j^{2^{-j}},\qquad D_j=2(1-\eta_j).
$$
Use the branch at zero. These are $F_j=X_j/c^{2^j}$, and $\eta_j\to\Phi(c)/c=x/(2B(x))$ near zero. The latter follows on the negative real ray from the Green function, and locally by the convergent expansion of the logarithms, or the normalized exterior map. Setting $m=2^{j+1}$ gives
$$
     D_{j+1}-D_j
       =2\sum_{l\ge1}(-1)^{l+1}\binom{1/m}{l}
                     (x/2)^{(m-1)l}(1-D_j/2)^{1-ml}.               \tag{7}
$$
Every term has nonnegative coefficients by induction. Also $F_j(1)=2^{1-2^j}$ by substitution, so
$$
             D_j(1)=2-2^{2^{-j}},\qquad
             \sum_k [x^k](D-D_j)=2^{2^{-j}}-1.
$$
These evaluations hold by monotone summation since the binomial argument at one in each step of (7) is $1/2$. The coefficients through degree $2^{j+1}-2$ already agree with their limits.

Consequently $B(x)=x/(2-D(x))$ also describes one plus the sum of $J$ independent jumps of law $D$, where $\Pr(J=j)=2^{-j-1}$ for $j\ge0$. An additional exact relation follows by writing $xB'/B=1+xD'/(2-D)$ in (2),
$$
      \frac{xD'(x)}{2-D(x)}
        =\frac{U(x,1)-U(x,1/2)}{1-U(x,1)} .
$$

### 3.1. The exterior coefficient and the area

Write $\Psi=\Phi^{-1}$ on the exterior disk. For $|q|$ small,
$$
                \frac2{B^{-1}(q)}=-\Psi(-1/q).
$$
For $n\ge1$ let $G_n$ be its degree-$n$ coefficient. By Laurent inversion,
$$
       G_n=-\frac2n[x^{n+1}](2-D(x))^n .
$$
Indeed change variables $q=B(x)$ in the residue for the coefficient and integrate the derivative of $B^{-n}$ by parts. With real coefficients the area theorem now gives
$$
  \boxed{\displaystyle
   \frac{|M|}{\pi}
       =1-4\sum_{n\ge1}\frac1n
                    \left([x^{n+1}](2-D(x))^n\right)^2 .}          \tag{8}
$$
This uses only the exterior map, independently of the exceptional-area theorem. In particular the diagonal in (8) is absolutely summable after squaring. Before squaring it is a signed convolution power with one-step mass $2$ at zero and total mass $-1$ away from zero. Discarding signs gives no convergence argument.

In fact $D_1(x)=2(1-\sqrt{1-x/2})$ gives $[x]D=1/2$ and $[x^k]D\ge c\,2^{-k}k^{-3/2}$ for some $c>0$ and all $k\ge1$, using the central binomial formula. Choose $j$ steps of size one, one jump of size $n+1-j$, and the rest zero in $(2+D)^n$. For $0\le j<n$ these choices are disjoint, so
$$
 [x^{n+1}](2+D)^n
      \ge c'\, n^{-1/2}\sum_{j=0}^{n-1}\binom{n-1}j 2^{-j}
      =c'\,n^{-1/2}(3/2)^{n-1}.
$$
The signs therefore cannot be discarded before even a single diagonal extraction.

## 4. The large cost and an exact cancellation of the scales

Although the return time has a geometric law, the mean cost is infinite. For the law of (1) we have
$$
        \boxed{\displaystyle
         1-U(e^{-s},1)\sim\frac2{\sqrt3}\sqrt s
                                  \qquad(s\downarrow0).}            \tag{9}
$$
The scales of the excursions grow by four in distribution. The constant in (9) has no periodic dependence on the logarithm of the scale. The cancellation is exact in the limiting profile.

To prove it, force every transition to be a nonreset, obtaining states $Y_0=0,Y_1,\ldots$. Given state $l$, the next state is the sum of $2l+1$ independent waiting times for one head, with mean and variance both $2$ per waiting time. Thus $(Y_k+2/3)/4^k$ is a nonnegative martingale bounded in $L^2$. Indeed the mean is $2/3$ and the sum of the squared increment norms is
$$
          \sum_{k\ge0}4^{-2k-2}\mathbb E[4Y_k+2]<\infty .
$$
It follows that $Y_k/4^k$ converges in $L^2$ to a variable $W$. The cost conditional on $T=k+1$ has the law of $A_k=1+\sum_{j=1}^k(Y_j+1)$. Hence $A_k/4^k\to4W/3$ in $L^2$ by geometric summation.

The generating function for the waiting time is $\rho(z)=z/(2-z)$. Let $\phi(z)=\rho(z)^2$. Then
$$
      \mathbb E[z^{Y_k}]
          =\prod_{j=0}^{k-1}\rho(\phi^{\circ j}(z)).
$$
At $z=\operatorname{sech}^2 u$, $\phi(z)=\operatorname{sech}^2(2u)$. The product becomes $2^k\sinh(2u)/\sinh(2^{k+1}u)$. Taking $z=e^{-v/4^k}$ gives
$$
      \mathbb E[e^{-vW}]=\frac{2\sqrt v}{\sinh(2\sqrt v)}.
$$

In fact $\|Y_k/4^k-W\|_2=O(2^{-k})$ from the same increment bound. Thus $\|A_k/4^k-4W/3\|_2=O(2^{-k})$ too, by summing the geometric progression backwards. In
$$
      1-U(e^{-s},1)=
          \sum_{k\ge0}2^{-k-1}(1-\mathbb E[e^{-s A_k}])
$$
replace $A_k$ by $4^k(4W/3)$. The absolute error per term is $O(\min(s,2^{-k}))$, by the Lipschitz bound and the range of the exponential. This costs $O(s\log(1/s))$ in total for $0<s<1/2$.

Put $u=2\sqrt{s/3}$ and $H(v)=v\coth v-1$. The bracket after replacement is exactly
$$
       1-\frac{2^{k+1}u}{\sinh(2^{k+1}u)}
                     =H(2^{k+1}u)-2H(2^k u).
$$
The weighted sum telescopes to $u-H(u)$, proving (9) with error $O(s\log(1/s))$ in the displayed leading term. Also $U(1,1/2)=1/3$ and $U(1,1/2)-U(e^{-s},1/2)=O(s\log(1/s))$ by $\mathbb E A_k=O(4^k)$. Equation (2) gives
$$
  L(e^{-s})=\frac1{\sqrt{3s}}+O(\log(1/s)).
$$
Integrating from zero and using $D=2-x/B$ gives, for all three probability generating functions $F(x)=U(x,1),B(x),D(x)$,
$$
             1-F(e^{-s})=
                     2\sqrt{s/3}+O(s\log(1/s)).                    \tag{10}
$$

If $V$ has any of these three laws, a consequence is
$$
               \sqrt n\,\Pr(V>n)\longrightarrow
                                      \frac2{\sqrt{3\pi}}.          \tag{11}
$$
For a short proof, the measures
$\nu_n=n^{-1/2}\sum_{j\ge0}\Pr(V>j)\delta_{j/n}$ have Laplace transforms tending at every $v>0$ to $2/\sqrt{3v}$ by dividing $1-F(e^{-v/n})$ by $(1-e^{-v/n})\sqrt n$. This is the transform of $2\,dy/\sqrt{3\pi y}$. Multiplication by $e^{-y}$ and pushforward by $e^{-y}$ give finite measures on $[0,1]$ with all moments converging to those of the stated weighted limit, including the total mass. Polynomial approximation proves convergence on intervals away from zero of the original variable with bounded endpoints. Apply this on intervals of width $\epsilon$ immediately to either side of one and bound the monotone tail by its two neighboring averages. Taking $\epsilon\downarrow0$ gives (11).

## 5. A continuous deformation on which the signed diagonal converges

Replace $2-D$ by $1+\lambda-\lambda D$ with $0\le\lambda\le1$. This changes both the mass at zero and the negative law. The entire real path stays convergent and gives nested compact sets. Write $dm=dA/\pi$ and use
$$
      F_\lambda(c)=(1-\lambda)c/2+\lambda\Phi(c)
                         \qquad(c\notin M),\qquad
      K_\lambda=M\cup\{c\notin M:|F_\lambda(c)|\le1\}.
$$
Here $K_0$ is the closed disk of radius two and $K_1=M$. Then
$$
  \boxed{\displaystyle
     m(K_\lambda)=\frac4{(1+\lambda)^2}
       -4\sum_{n\ge1}\frac1n
           \left([x^{n+1}](1+\lambda-\lambda D(x))^n\right)^2 .}    \tag{12}
$$
The sum converges uniformly on this interval.

First, $F_\lambda$ is univalent on the open set where $|F_\lambda|>1$ in the exterior of $M$, mapping it onto the full exterior disk. For $|w|>1$ solve
$$
          \lambda z+(1-\lambda)\Psi(z)/2=w,\qquad |z|>1 .
$$
On circles just outside the unit circle the left side has modulus less than $|w|$, since the upper limit of $|\Psi|$ at the circle is at most two by compactness and the exterior parametrization. On large circles the left side is $(1+\lambda)z/2+O(1)$. The argument principle on the annulus gives exactly one simple root. Thus there is a holomorphic inverse $\Psi_\lambda(w)$ with leading coefficient $2/(1+\lambda)$. Near infinity we have
$$
      -1/F_\lambda(-2/x)=\frac{x}{1+\lambda-\lambda D(x)} .
$$
This proves (12) by the same Laurent inversion and area calculation as in §3.

Next $K_\lambda\subseteq K_0$. Indeed for $|c|>2$, (6)–(7) give $2\Phi(c)/c=2-D(-2/c)$ with real part strictly greater than one, so $|F_\lambda(c)|>1$. For $c\in K_0\setminus M$, the parameters $\lambda$ such that $|F_\lambda(c)|\le1$ form an interval containing zero by convexity. This proves the nesting. Also $m(K_\lambda)$ is continuous by dominated convergence. For each fixed $\lambda$ the exterior level set $|F_\lambda|=1$ has zero planar area by nonconstancy and analyticity, and membership of points of $M$ is constant. Dini's theorem on the nonnegative series now gives uniform convergence.

### 5.1. A positive integral and a triangular evolution

Put $q=-1/w$, $u_\lambda(q)=\Psi_\lambda(w)/(2w)$ and
$$
        h_\lambda(q)=\frac{1-u_\lambda(q)}{\lambda},\qquad
        h_0(q)=1-D(q).
$$
On $|q|<1$ the expression at zero time is the continuous extension, by differentiating $F_\lambda(\Psi_\lambda(w))=w$ at $\lambda=0$. We have $|u_\lambda|\le1$ by the same estimate for $|c|>2$ as above, and hence $\Re h_\lambda\ge0$. Implicit differentiation gives
$$
 \begin{aligned}
    \partial_\lambda\Psi_\lambda(w)
        &=-w h_\lambda(-1/w)\Psi_\lambda'(w),\\
    \partial_\lambda h_\lambda
        &=q h_\lambda\,\partial_q h_\lambda-h_\lambda^2,\\
    \partial_\lambda h_{\lambda,n}
        &=(n/2-1)\sum_{j=0}^n h_{\lambda,j}h_{\lambda,n-j},
        \qquad h_{\lambda,j}=[q^j]h_\lambda .                       \tag{13}
 \end{aligned}
$$
The equation with $q$ is a form of the inviscid Burgers equation. For example $h_{\lambda,0}=1/(1+\lambda)$, $h_{\lambda,1}=-1/(2(1+\lambda))$, and $h_{\lambda,2}=-1/16$ throughout.

The real evolution determines a nonnegative density of area loss,
$$
 \boxed{\displaystyle
        4-\frac{|M|}{\pi}=
         2\int_0^1 \int_0^{2\pi}
              \big|\Psi_\lambda'(e^{i\theta})\big|^2\,
                   \Re h_\lambda(-e^{-i\theta})
                              \frac{d\theta}{2\pi}\,d\lambda .}     \tag{14}
$$
Here the inverse continues across $|w|=1$ at every $w\ne-1$ for $0<\lambda<1$. Indeed as $w$ approaches that circle, any accumulation point $c$ of the inverse on $M$ must satisfy $|c|=2$ by strict convexity of the disk and $|\Phi|\to1$. This forces $c=-2$ by escape, then $w=-1$. Every remaining limit point is in the exterior and has $F_\lambda'(c)\ne0$. Otherwise some nearby exterior value of modulus greater than one would have multiple inverse images. The same argument precludes two distinct limit points. This proves the continuation.

Every $c$ in the open radius-two disk outside $M$ has a unique $0<\lambda<1$ with $|F_\lambda(c)|=1$, since $|c/2|<1<|\Phi(c)|$. Conversely the inverse on that circle lies strictly inside the radius-two disk except possibly at $w=-1$. For $|c|=2$, $c\ne-2$, one has $\Re D(-2/c)<1$ by the probability law with positive first coefficient, so $|F_\lambda(c)|>1$. In fact $F_\lambda(c)=-1$ has no such exterior solution. A nonreal one would also give its conjugate, contradicting local injectivity of the exterior inverse near modulus greater than one. A real solution in the open radius-two disk outside $M$ must lie to the right of $1/4$, where both terms are positive. Thus the map $(\lambda,\theta)\mapsto\Psi_\lambda(e^{i\theta})$ covers the required region once up to a null set. Its absolute Jacobian by (13) is $|\Psi_\lambda'|^2\Re h_\lambda$, giving (14).

## 6. The convergent diagonal has zero complex width on the physical interval

Write
$$
      p_n(\lambda)=[x^{n+1}](1+\lambda-\lambda D(x))^n,\qquad
      R(\lambda)=\limsup_{n\to\infty}|p_n(\lambda)|^{1/n}.
$$
Thus (12) subtracts $4\sum_n p_n(\lambda)^2/n$ from the disk term. In contrast with the uniform real convergence, for $\Re\lambda>0$ we have
$$
     \boxed{\displaystyle
       R(\lambda)=1\quad (0<\lambda\le1\text{ real}),\qquad
       R(\lambda)>1\quad\text{otherwise}.}                          \tag{15}
$$
There is a sharp local version, uniform for $\alpha$ in a compact subinterval of $(0,1)$ as $\gamma\to0$ through real values,
$$
     \boxed{\displaystyle
       R(\alpha+i\gamma)
         =1+\frac{\gamma^2}{2(1-\alpha)(\alpha+3/2)}
                         +O(|\gamma|^3).}                           \tag{16}
$$
In particular the series itself cannot be used in any open complex neighborhood of the physical interval. This conclusion does not preclude analytic continuation of a function obtained **after** summation.

### 6.1. An obstruction on every small arc near the negative tip

Use the [uniform estimate including tangential approaches](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches)
$$
       \Psi(-e^Z)=-2-\tfrac32 Z^2+O(|Z|^3),\qquad
                                  \Re Z>0,\quad Z\to0 .             \tag{17}
$$
There is a neighborhood of $-1$ on the unit circle such that $\Psi$ cannot continue analytically through any nonempty open subarc of it. We include the local argument to avoid assuming a global description of the boundary.

Take $z_*$ on the arc with $z_*^{2^k}=1$ for some fixed $k\ge1$. Write $c(h)=\Psi(z_*e^h)$, $h>0$. By (17) the parameters are close to $-2$ for small $h$ and the chosen arc small enough. Let $\beta(c)$ be the analytic fixed point near $2$. Then for some $\delta>0$,
$$
      X_k(c(h))-\beta(c(h))=O_k(h^{1+\delta}).                      \tag{18}
$$

Indeed the dynamical inverse Böttcher map $\psi_c$ sends $z_*e^h$ to $c$ and $e^{2^k h}$ to $X_k(c)$. It is defined for moduli above $e^{h/2}$ since the critical height is $h/2$. On a fixed positive height interval $[u_0,2u_0]$ with $u_0$ small, $\psi_c(e^u)$ lies in a small disk around $2$ for $c$ near $-2$. This follows from the model $\psi_{-2}(e^u)=2\cosh u$ and continuity on these compact positive-height rays. One can see the continuity by starting at large height and taking a fixed number of square roots, all near positive model values. On that disk the inverse branch $z\mapsto\sqrt{z-c}$ near $2$ maps the disk into itself with derivative bounded by a constant $q<1/2$, uniformly after shrinking the parameter neighborhood. Halving the height repeatedly uses this branch. The first step is fixed by continuity on the compact model intervals, and every further step agrees at the shared endpoint with the preceding interval and then by continuation. The number of halvings down to $2^k h$ is $\log_2(1/h)+O_k(1)$, which proves (18).

Every zero of $X_k-\beta$ sufficiently near $-2$ is simple. Indeed
$$
              X_{k+1}-X_k=c^2\prod_{j=1}^k (X_j+X_{j-1}).
$$
At a nonzero root of one factor the orbit becomes fixed and nonzero, so no other factor vanishes. Such a root is an algebraic integer. Modulo any prime over two it reduces to zero because $X_j+X_{j-1}\equiv c^{2^j}$ in characteristic two. For $j\ge2$ the derivative of that factor divided by two is
$$
         1+X_{j-1}X'_{j-1}+X_{j-2}X'_{j-2},
$$
a unit at the chosen prime. For $j=1$ the quotient is $c+1$, also a unit. The other fixed point stays away from $\beta$, proving simplicity.

The continuous curve $c(h)$ must therefore converge to one of finitely many simple zeros, with error $O_k(h^{1+\delta})$. If $\Psi$ were analytic across any subarc, its derivative there would vanish at every such $z_*$. Their density would make it constant, a contradiction.

### 6.2. Upper and lower radius tests

Write
$$
         H_\lambda(z)=\lambda z+(1-\lambda)\Psi(z)/2
$$
and assume $\Re\lambda>0$. The inverse germ at infinity of $F_\lambda$ is $\Psi_\lambda$, with exterior Laurent radius $R(\lambda)$ by the residue calculation of §5, valid for the germ at any such complex $\lambda$. Near infinity
$$
     \Psi_\lambda(H_\lambda(z))=\Psi(z),\qquad
     Z_\lambda(H_\lambda(z))=z,\qquad
     Z_\lambda(w)=\frac{w-(1-\lambda)\Psi_\lambda(w)/2}{\lambda}.
                                                                    \tag{19}
$$
The argument principle from §5 gives
$$
       R(\lambda)\le \limsup_{|z|\downarrow1}|H_\lambda(z)| .       \tag{20}
$$
Indeed every $w$ above that radius has exactly one simple inverse by $H_\lambda$, and composition with $\Psi$ gives the requisite extension of $\Psi_\lambda$.

Conversely, suppose there are a small open interval of angles $I$ near zero and $h_0>0$ such that the strip $z=-e^{h+i\theta}$ with $\theta\in I$, $0<h<h_0$ is connected to infinity in $|z|>1$, $|H_\lambda(z)|>r$. Then
$$
                               R(\lambda)\ge r .                   \tag{21}
$$
Otherwise (19) holds throughout the strip by continuation. Choose a point $z_*$ in the relative interior of the unit circle arc, avoiding the critical values of $Z_\lambda$ on $|w|>R(\lambda)$, possible since these are countable. A radial sequence approaching $z_*$ has a subsequence on which $H_\lambda$ tends to some finite $w_*$ with $|w_*|\ge r$. Then $Z_\lambda(w_*)=z_*$ and $Z_\lambda'(w_*)\ne0$. The analytic local inverse of $Z_\lambda$ gives the continuation of $H_\lambda$ across a neighborhood of $z_*$, by agreement in a small open neighborhood of a subsequence point and then the identity theorem. By the first identity in (19) this continues $\Psi$ across a subarc, contradicting §6.1.

For accessibility, on the negative real exterior ray
$$
                  1<|\Psi(-e^h)|/2\le e^h .
$$
The upper bound follows by the maximum principle applied to $\Psi(z)/z$ and the lower by the real tip. Hence $|H_\lambda(-e^h)|>1$ for all $h>0$. On $h\ge h_0$ it is uniformly above one, also uniformly in $\lambda$ on any compact subset of the right half-plane.

### 6.3. Sharp quadratic opening

Let $\lambda=\alpha+i\gamma$. By (17), uniformly for $\lambda$ in compact sets,
$$
 H_\lambda(-e^Z)
       =-1-\lambda Z-\left(\tfrac34-\tfrac{\lambda}4\right)Z^2
                                             +O(|Z|^3).
$$
For $Z=h+i\theta$ this gives
$$
 \begin{split}
 |H_\lambda(-e^Z)|
  &=1+\alpha h-\gamma\theta
           -\kappa_\alpha\theta^2
                    +O(h^2+h|\theta|+|\theta|^3),\\
  &\hspace{16mm}\kappa_\alpha=(1-\alpha)(\alpha+3/2)/2 .
 \end{split}                                                        \tag{22}
$$
The square of the imaginary part contributes $\alpha^2\theta^2/2$ to this modulus expansion. If $\gamma\ne0$, a small interval with $-\gamma\theta>0$ makes the boundary values strictly larger than one, uniformly up to a small positive height. The same conclusion holds if $\gamma=0$ and $\alpha>1$ by the quadratic term. Indeed choose the height cutoff small enough that errors involving $h$ cost at most $\alpha h/2$, then choose the angle interval sufficiently small and off zero. At the cutoff the strip joins the negative ray by varying $\theta$ to zero, with modulus bounded away from one on the high side. Thus (21) applies for some $r>1$. For $0<\lambda\le1$ the same test near zero works with every $r<1$ close to one, while (12) gives $R\le1$. This proves (15).

Finally take $\alpha$ in a compact subinterval of $(0,1)$ and let $\gamma\to0$. Away from any fixed neighborhood of $z=-1$ the right side of (20), restricted to those angles, is uniformly below one for small $\gamma$. Otherwise a limit at $\gamma=0$ would have $|\Psi|=2$ with boundary limit $-2$ and the two vectors aligned, forcing $z=-1$. Near the tip the boundary upper estimate is
$$
              1-\gamma\theta-\kappa_\alpha\theta^2+O(|\theta|^3).
$$
To reach one requires $|\theta|=O(|\gamma|)$ after first restricting to a sufficiently small fixed angle. Maximizing the displayed quadratic gives an upper bound $1+\gamma^2/(4\kappa_\alpha)+O(|\gamma|^3)$ for (20). For the reverse inequality take a narrow open interval about $\theta=-\gamma/(2\kappa_\alpha)$ of width $|\gamma|^2$. Equation (22) gives the same lower value up to $O(|\gamma|^3)$ throughout the strip up to a fixed sufficiently small positive height. It joins the real ray there as above. Applying (21) proves (16).

## 7. An exactly summable value at the opposite end

For $\lambda=-s$ with $0<s\le1$, the quantity $p_n(-s)$ is the probability that $n$ independent steps sum to $n+1$, each step having law $D$ with probability $s$ and otherwise zero. We have
$$
        R(-s)<1,\qquad
        \boxed{\displaystyle
           4\sum_{n\ge1}\frac{p_n(-1)^2}n=\frac1{36}.}               \tag{23}
$$
Indeed $D$ has infinite mean by (10), so $(1-s+sD(x))/x<1$ at some $0<x<1$ close to one. Nonnegativity of the coefficients bounds $p_n(-s)$ by $x^{-1}((1-s+sD(x))/x)^n$. The bound persists locally at complex $\lambda$ by replacing $1-s,s$ with $|1+\lambda|,|\lambda|$ on the right. At $s=1$, all steps are positive so exactly one must be two and all others one. Thus $p_n(-1)=(n/16)2^{1-n}$, giving (23). Only the diagonal series is evaluated here. The leading term of (12) has a pole at $-1$.

### 7.1. How much information is in the negative rates?

For $0<s<1$ put $J_s(x)=1-s+sD(x)$. In fact
$
   r(s):=R(-s)=\min_{0<x<1}J_s(x)/x,\qquad
   p_n(-s)\sim\frac{r(s)^n}{x_s\sqrt{2\pi n v_s}},
$
where $x_s$ minimizes the ratio and $v_s=(x\partial_x)^2\log J_s(x)$ at $x_s$. Indeed the law with generating function $J_s(xu)/J_s(x)$ in $u$ has mean $xJ_s'(x)/J_s(x)$. Its derivative in $\log x$ is its strictly positive variance. The mean increases from zero to infinity, so there is a unique point $x_s$ of mean one and it minimizes the ratio. At that point subtract one from each step in the new law. Its characteristic function is $1-v_s\theta^2/2+O_s(|\theta|^3)$ with strict modulus deficit away from zero in $[-\pi,\pi]$, since the steps include consecutive integers. Fourier inversion at one for the sum of $n$ centered steps now gives $(2\pi n v_s)^{-1/2}(1+o(1))$ by Gaussian scaling and domination. Undoing the tilt proves the formula.

The whole rate curve already determines the whole jump law. Differentiating at the minimum gives
$
       x_s=(r-sr')^{-1},\qquad D(x_s)=1+r'/(r-sr').
$
The equation $x_sD'(x_s)-D(x_s)=(1-s)/s$ visits every $x_s\in(0,1)$.

### 7.2. A control retaining the tip asymptotic

The constant (23) only sees the first two probabilities, in contrast with the target at $+1$. To test whether even keeping the tip behavior would detect area, one can vary the exterior geometry while fixing data at infinity and at the tip. We give a calculation below.

In fact one can keep an arbitrarily long initial list of probabilities, the leading tail law, the compound Poisson property, (15)–(16) and the value (23) simultaneously while changing the area. This tests which of the above conclusions still need the specific return process.

Take integers $k\ge3$, $m\ge k+2$ and set
$$
    R_0(c)=\frac{(c+2)^k}{c^m},\qquad
     G_\epsilon(c)=c+\epsilon R_0(c),\qquad
     \Psi^\epsilon=G_\epsilon\circ\Psi
$$
for small real $\epsilon$. Fix $r>0$ with the closed disk of radius $r$ inside $M$. Every negative integer power has bounded divided differences for $|c|,|d|\ge r$ by factoring $c^{-j}-d^{-j}$. Thus $G_\epsilon$ is injective on this region with inverse Lipschitz there. The exterior map $\Psi^\epsilon$ is univalent and normalized. Its omitted set lies in the closed radius-two disk, meeting its circle only at $-2$. Indeed any cluster point $c$ of $\Psi$ at the unit circle belongs to $\partial M$ and satisfies
$$
             |c|^2|c+2|^2\le(4-|c|^2)(2+|c|^2),
$$
by $|c(c+1)|\le2$. Hence the correction is bounded by $C|\epsilon|(2-|c|)$ at those points. Every boundary point of the new omitted set is a cluster value there. The point $-2$ is retained, as is the real exterior ray to its left. Also (17) is preserved since the added term is $O(|Z|^{2k})$. The dense flat radial approaches in §6.1 are unchanged in order.

Write $\Phi^\epsilon$ for the new inverse exterior map and use superscript $\epsilon$ also on $B,D$. By inversion at infinity, $D^\epsilon-D=O(x^{m-k+1})$ at zero. We next check positivity for **all** indices. In a sector
$|\arg(1-x)|\le\vartheta$ with $\pi/2<\vartheta<2\pi/3$ near one, [the tip estimate](TipContraction.md#1-sector-and-shift-of-the-fixed-point) gives
$$
       D(x)=1-\frac2{\sqrt3}\sqrt{1-x}
              +O(|1-x|).
$$
The same estimate holds uniformly for $D^\epsilon$. Indeed the inverse of $G_\epsilon$ at $-2/x$ differs from $-2/x$ by $O(|\epsilon||1-x|^k)$ and the resulting argument of $B$ stays in the larger sector. Elsewhere on the closed unit disk there is analytic continuation across each boundary point other than one by the strict modulus inequality and the inverse function theorem. These continuations have uniform neighborhoods on compact subarcs for small $\epsilon$.

It follows that, uniformly for small $\epsilon$,
$$
             [x^n]D^\epsilon
                =\frac1{\sqrt{3\pi}}n^{-3/2}+O(n^{-2}).
$$
For the remainder use Cauchy's integral on a contour indented at one. On the two short rays $1-x=v e^{\pm i\vartheta}$ the bound is a constant times $\int_{1/n}^{v_0} v e^{-c n v}\,dv$. The arc $|1-x|=1/n$ costs $O(n^{-2})$ too and the rest is exponentially small. The square root term uses the central binomial coefficient. Thus the tail is positive and all remaining nonconstant coefficients are positive by continuity from (7), decreasing $|\epsilon|$ further if needed. Since $D^\epsilon(1)=1$ it is still a probability law. The identity $B^\epsilon=x/(2-D^\epsilon)$ gives the same compound Poisson intensity by expanding $-\log(1-D^\epsilon/2)$. The arguments of §§5–6 apply to these maps with the same radius asymptotics, and (23) only needs the first two coefficients and infinite mean.

By the exterior area formula the new normalized area is a quadratic in $\epsilon$ with strictly negative quadratic coefficient
$$
             -\sum_{j\ge1} j\left|[w^{-j}]R_0(\Psi(w))\right|^2 .
$$
The sum is finite by taking a nonzero allowed $\epsilon$ and using the area formula on both maps. It is strictly positive before the minus sign because the added function is nonconstant and vanishes at infinity. This proves the claimed variation.

The controls do not preserve the actual coin law (1)–(2). That law determines every coefficient. It is the extra input still needed in trying to evaluate the diagonal at $+1$. The calculation at $-1$, the cancellation in (9) and the real interpolation give no finite value for the physical diagonal by themselves.

## 8. The summed area is real analytic in the open interval

There is a way around the zero complex width in §6. It uses the two factors of the square **together**. We obtain real analyticity throughout the open interval and an explicit logarithmic singularity at zero. In particular the elementary value at the negative endpoint cannot be extended along the real axis by a single analytic function covering zero.

Take exterior boundary values of $\Psi$ on $|z|=1$ and write
$$
       \langle f\rangle=\int_{-\pi}^{\pi}\int_{-\pi}^{\pi}
          f(-e^{i\theta},-e^{i\varphi})\,
                            \frac{d\theta\,d\varphi}{(2\pi)^2}.
$$
The boundary function can be taken as an $L^2$ limit by the exterior area theorem, and almost everywhere along a sequence of exterior circles. This suffices for every integral below. Use $H_\lambda(z)=\lambda z+(1-\lambda)\Psi(z)/2$ as in §6 and put
$$
 \begin{aligned}
    S(\lambda)&=\sum_{n\ge1}p_n(\lambda)^2/n,\\
    J(\lambda)&=-\left\langle
          zw\log\big(1-H_\lambda(z)H_\lambda(w)\big)\right\rangle .
 \end{aligned}
$$
For $0\le\lambda<1$, and also for real negative $\lambda$ sufficiently close to zero,
$$
           \boxed{\displaystyle
                   S(\lambda)=\frac{\lambda^2}{(1-\lambda)^2}
                                                   J(\lambda).}     \tag{24}
$$
For real $0<\lambda<1$, $J$ extends holomorphically to a neighborhood of $\lambda$. Consequently $S$ and $m(K_\lambda)$ are real analytic on $(0,1)$.

### 8.1. The two residues

For $\lambda\ne1$ we have
$$
               p_n(\lambda)
                  =\frac{(-1)^n\lambda}{1-\lambda}
                                    [z^{-1}]H_\lambda(z)^n .        \tag{25}
$$
Indeed the coefficient of $w^{-n}$ in $\Psi_\lambda(w)$ is $2(-1)^n p_n/n$. Change variables $w=H_\lambda(z)$ on a sufficiently large circle and integrate by parts to get the same coefficient as
$$
                -\frac1n[z^{-1}]\Psi'(z) H_\lambda(z)^n .
$$
Now $\Psi'=2(H_\lambda'-\lambda)/(1-\lambda)$, and $H_\lambda'H_\lambda^n$ has zero residue. This proves (25) first for the inverse germ at infinity and then by the polynomial identity after multiplication by $1-\lambda$.

For the real parameters in (24), the boundary values obey
$$
          |H_\lambda(-e^{i\theta})|\le1-c_\lambda\theta^2
                 \quad\text{almost everywhere},\qquad c_\lambda>0. \tag{26}
$$
Near the tip this follows from (22). To see the uniform gap away from the tip even at $\lambda=0$, use [TipMass (14)](TipMass.md#6-uniform-angular-expansion-including-tangential-approaches). It keeps the boundary values of $\Psi$ a positive distance from $-2$ there, and no other point of $M$ has modulus two. This also gives (26) uniformly in a small real neighborhood of zero. Thus the absolute values of the products of powers in the two residue integrals have means $O_\lambda(1/n)$. Summing with the factor $1/n$ gives the principal logarithm by absolute integrability and proves (24).

### 8.2. Why the sum continues

Write $Q_\lambda=1-H_\lambda(z)H_\lambda(w)$ and $\rho^2=\theta^2+\varphi^2$. For fixed real $0<\alpha<1$ we have, near $(0,0)$,
$$
 \begin{aligned}
       |Q_\alpha|&\ge c(\rho^2+|\theta+\varphi|),\\
       |\partial_\lambda Q_\alpha|+|\partial_\lambda^2 Q_\alpha|
                      &\le C(\rho^2+|\theta+\varphi|).
 \end{aligned}                                                       \tag{27}
$$
Indeed (26) gives the first quadratic lower bound. The expansion (17) gives $Q_\alpha=-i\alpha(\theta+\varphi)+O(\rho^2)$, yielding the other one. The same expansion in the affine factors gives the derivative estimates. Away from this neighborhood (26) keeps the denominator separated from zero.

Since $Q_\lambda$ is quadratic in $\lambda$, (27) proves $|Q_\lambda/Q_\alpha-1|\le1/2$ uniformly almost everywhere for all sufficiently small complex changes of parameter. Continue the log by adding $\log(Q_\lambda/Q_\alpha)$ to its old value. The added power series converges uniformly and hence can be integrated. This proves the holomorphic continuation claimed in §8. The linear angular term in (27) involves $\theta+\varphi$ for **both** the denominator and its first variation. Bounding the two factors separately would leave an error of order $|\theta|+|\varphi|$ and would lose this conclusion.

### 8.3. The singularity at zero

For real $\lambda$ tending to zero from either side,
$$
 \boxed{\displaystyle
     J(\lambda)=J(0)+J'(0)\lambda
           -\frac4{9\pi}\lambda^2\log(1/|\lambda|)
                       +O(\lambda^2).}                             \tag{28}
$$
In particular the first logarithmic term in $S(\lambda)$ is
$-4\lambda^4\log(1/|\lambda|)/(9\pi)$. The nonzero coefficient excludes a real analytic extension across zero.

To verify (28), put $A=3/4$ in this calculation. Near zero angle pairs,
$$
       Q_0=A\rho^2+O(\rho^3),\qquad
       Q'_0=-i(\theta+\varphi)+O(\rho^2),\qquad Q''_0=O(\rho^2).
$$
In particular $-zw Q'_0/Q_0$ is integrable. Subtract the constant and this linear integrand times $\lambda$ from $-zw\log Q_\lambda$. The region $\rho\le C_0|\lambda|$ costs $O(\lambda^2)$ for any fixed $C_0$. Indeed (26) gives a uniform lower bound $|Q_\lambda|\ge c\rho^2$, and the upper bound is $C(\rho^2+|\lambda|\rho)$. Thus the log difference is at most a constant times $1+\log(1+|\lambda|/\rho)$ in modulus, and the linear term costs $O(|\lambda|/\rho)$.

On $C_0|\lambda|<\rho<\rho_0$, with $C_0$ sufficiently large and $\rho_0$ sufficiently small, expand the logarithm of the ratio. The subtracted integrand is
$$
       -\frac{\lambda^2(\theta+\varphi)^2}{2 A^2\rho^4}
               +O\left(\frac{\lambda^2}{\rho}
                               +\frac{|\lambda|^3}{\rho^3}\right).
$$
Here $zw=1+O(\rho)$. Both error terms integrate to $O(\lambda^2)$. The angular integral of $(\cos t+\sin t)^2$ is $2\pi$ on a full turn, so the main term has log coefficient $-1/(4\pi A^2)=-4/(9\pi)$. Outside this fixed neighborhood the log has a uniform Taylor remainder $O(\lambda^2)$. This also justifies the linear derivative used above.

This gives a genuine difference between continuing the squared series and continuing its individual terms. It still leaves $S(1)$ undetermined.

## 9. A bounded complex approach to the area

The continuation in §8 can be made bounded all the way to the desired endpoint in an open sector. The factor $(1-\lambda)^{-2}$ in (24) is large there. We remove it by cancelling three integrals **before** passage to the endpoint. Write $d\sigma$ for probability on the unit circle.

There is a constant $c>0$ such that $S$ extends to a bounded holomorphic function on
$$
   \mathcal O=\bigcup_{0<\alpha<1}
        \{\lambda:|\lambda-\alpha|<c\alpha(1-\alpha)\},
                                                                    \tag{29}
$$
and $S(\lambda)\to S(1)$ as $\lambda\to1$ in $\mathcal O$. Thus $(1-4S(1))\pi$ can also be approached through this complex continuation. In view of (15), at **every nonreal point** of (29) the original series fails even the term test.

For the holomorphic extension, the estimates in (27) hold with a uniform constant in the upper bound and an extra factor $\alpha(1-\alpha)$ in the lower. In fact (26) holds with $c_\alpha\ge c_0(1-\alpha)$ by convexity from $\alpha=0$. Thus $|Q_\alpha|\gtrsim (1-\alpha)\rho^2$ on the whole torus. Combine this with $\alpha|\theta+\varphi|\le |Q_\alpha|+C\rho^2$ near the tip, and use the quadratic bound alone away from the tip. The log-ratio construction of §8.2 works throughout (29), agreeing on overlapping disks by agreement on their common real interval. It gives boundedness away from $\lambda=1$, including on approach to zero by (28).

### 9.1. The four logarithms

Change variables from $w$ to $\bar v$ on the boundary circle in $J$. For $z=-e^{i\theta}$, $v=-e^{i\phi}$ put
$$
       t=z\bar v,\quad \delta=1-\lambda,\quad
       h(z)=1-\frac{\Psi(z)}{2z},\qquad
       E(z,v)=\frac{|h(z)-h(v)|^2}{|z-v|^2}.
$$
Here $h$ is a function of the exterior variable, with only nonpositive Fourier modes. Use four denominators, keeping the **same** $t$ in each one,
$$
         Q_{ab}=1-t(1-\delta h(a))(1-\delta\overline{h(b)}),
                                  \qquad a,b\in\{z,v\}.
$$
For real $0<\delta<1$ one has
$$
 \boxed{\begin{aligned}
    J(1-\delta)&=-\iint t\,\log\frac{Q_{zv}Q_{vz}}{Q_{zz}Q_{vv}}
                                           \,d\sigma(z)d\sigma(v),\\
     \frac{Q_{zv}Q_{vz}}{Q_{zz}Q_{vv}}
         &=1+\frac{t\delta^2 |h(z)-h(v)|^2}{Q_{zz} Q_{vv}} .
 \end{aligned}}                                                       \tag{30}
$$
In the first formula take the sum and difference of the individual logarithms, continued from real $\delta$. In the second formula the bars always act on the boundary values alone.

The integral with $Q_{zv}$ is the original one by real symmetry of $\Psi$. For $Q_{zz}$ expand the log, then integrate the nonzero powers $\bar v^{n+1}$, and similarly with $z^{n+1}$ for $Q_{vv}$. For $Q_{vz}$ the integral in $z$ contains $z^{n+1}(1-\delta\overline{h(z)})^n$ with zero mean, since the second factor has only nonnegative modes. These integrations are justified by (26), which bounds the absolute integrated series by a constant times $\sum_{n\ge1}n^{-3/2}$. The product formula in (30) follows by multiplication.

### 9.2. Domination at the endpoint

Put $d=|1-t|$, $\rho^2=\theta^2+\phi^2$. For small $\delta$ in a fixed sufficiently narrow sector about the positive real ray, all four denominators satisfy
$$
                       |Q_{ab}|\asymp d+|\delta|\rho^2.             \tag{31}
$$
Indeed (17) gives $h(-e^{i\theta})=i\theta+O(\theta^2)$, so
$$
     |h(a)+\overline{h(b)}|\le C(d+\rho^2),\qquad
                   |h(a)h(b)|\le C\rho^2 .
$$
These bounds hold globally by boundedness away from the small angle pairs. First let $\delta>0$ be real. In the two mixed cases (26) gives $|Q_{ab}|\gtrsim\delta\rho^2$. The upper estimates just given imply $d\le |Q_{ab}|+C\delta(d+\rho^2)$ and hence the mixed lower bound in (31). For $Q_{zz}$ the same proof uses $\theta^2$ instead of $\rho^2$ initially, since $2\Re h(z)=O(\theta^2)$ and $|h(z)|^2=O(\theta^2)$. Then $\rho^2\le C(\theta^2+d^2)$ by the circle triangle inequality. The $vv$ case is identical. This proves (31) for real $\delta$. A change of size $\epsilon|\delta|$ changes each denominator by at most $C\epsilon|\delta|(d+\rho^2)$, proving (31) also in a fixed sector. Shrink (29) to stay in it near one.

The combined logarithm in (30) is uniformly bounded. Its real part is bounded by (31) and its imaginary part by the choice of four branches, each starting in the right half-plane and changing by a small log ratio. Where $|\delta|^2 E$ is small enough, the second line of (30) and (31) bound the log by $C|\delta|^2 E$ as well. There is no additive branch constant since the ratio stays near one while shrinking $\delta$ along its ray to zero, for almost every fixed pair. For larger $|\delta|^2 E$ the uniform bound suffices. Thus
$$
         \left|\log\frac{Q_{zv}Q_{vz}}{Q_{zz}Q_{vv}}\right|
                     \le C |\delta|^2 E(z,v).
$$
This proves (30) by continuation in the sector and gives integrable domination after dividing by $\delta^2$. Indeed, for $h(z)=\sum_{k\ge0}h_k z^{-k}$, orthogonality of the divided differences gives
$$
   \iint E\,d\sigma\,d\sigma=\sum_{k\ge1}k|h_k|^2<\infty,\qquad
   \iint t E\,d\sigma\,d\sigma=\sum_{k\ge1}(k-1)|h_k|^2 .           \tag{32}
$$
For a single monomial the divided difference has $k$ different Fourier modes, of which $k-1$ overlap after the shift $t$. Different $k$ have different total frequencies even after the shift. Finiteness follows from the exterior area theorem and permits passage from polynomials in $L^2$ for the divided differences.

For $t\ne1$ we have $t/(1-t)^2=-1/d^2$. Equations (24), (30) and dominated convergence now give
$$
       \lim_{\lambda\to1,\ \lambda\in\mathcal O} S(\lambda)
              =\iint t E\,d\sigma\,d\sigma
              =\tfrac14\sum_{j\ge1}j|[z^{-j}]\Psi(z)|^2=S(1).
                                                                    \tag{33}
$$
In fact the error is bounded by
$$
        C\iint E(z,v)\min(1,|\delta|/d)\,d\sigma(z)d\sigma(v).
$$
For $d$ larger than a large fixed multiple of $|\delta|$ replace $Q_{zz}$ and $Q_{vv}$ by $1-t$ with relative error $O(|\delta|/d)$ and use the linear term of the log with relative error $O(|\delta|^2/d^2)$. Elsewhere use domination. This proves the quantitative statement.

The last equality in (33) identifies the unresolved trace. The analytic continuation genuinely bypasses the divergence at nonreal parameters. Its endpoint is still the same weighted exterior norm. The controls in §7.2 satisfy the continuation and can have different values of (33).

## 10. Checks

The [exact coefficient script](check_return_process.py) requires `python-flint`. It computes the law by dynamic programming over the states and costs. It compares (2) and (6) with the critical orbit series through degree $100$, and checks the two Laurent inversions and the opposite endpoint from the same data. Independently it lifts each sign pattern of the periodic orbit at infinity by successive square roots and checks (4) for $n\le5$, $b\le4$ through degree $17$ in $x$. All calculations use rational coefficients. The analytic arguments and limiting statements here are informal.
