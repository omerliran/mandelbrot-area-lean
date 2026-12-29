# The area as an inverse moment of a walk

Informal proof, 29 December 2026. For the exterior coordinate $\Phi$ of the Mandelbrot set with inverse $\Psi$, write
$$
 h(u)=-1/\Phi(-2/u)=\frac u{2-Q(u)}=\frac u2\exp K(u),\quad
 \Psi(z)=z+b_0+\sum_{n\ge1}b_n z^{-n},\qquad b_0=-1/2 .
$$
Write $a=|M|/\pi$. The [sharp norm estimate](TipContraction.md) gives a reversible process on the positive integers with loss of mass at some states. We can sum the loss in closed form. The area requires a different statistic, one inverse moment of a positive measure on $[0,1]$. The reciprocal weight at zero is essential. We prove a lower bound on the cost of approaching this endpoint by polynomial filters. We do not know a finite area evaluation.

Use $P_0(c)=c$, $P_{r+1}(c)=P_r(c)^2+c$. At the origin, the singularity of $h$ is removed by $h(0)=0$. Both $h,Q$ are probability generating functions, and $K/\log 2$ is another one.

## 1. The exact random tree

Start $W_0(u)=u$ and put
$$
    W_{r+1}=u\left(\frac{W_r}{2-W_r}\right)^2,\qquad
    K(u)=\sum_{r\ge0}2^{-r-1}\log\frac1{1-W_r(u)/2}.                 \tag{1}
$$
Indeed $W_r=4/(uP_r(-2/u)^2)$ and $P_{r+1}=P_r^2(1-W_r/2)$ at this parameter. Taking logs at infinity gives (1). Each $W_r$ is the probability generating function of the population through and including generation $r$ of a tree with one founder and offspring probabilities $(k-1)2^{-k}$ for $k\ge2$, of mean four. In particular $K(1)=\log 2$. A jump of law $K/\log 2$ is obtained by sampling depth $r$ with mass $2^{-r-1}$ and, independently, an initial number $s\ge1$ of founders with mass $2^{-s}/(s\log 2)$. Return the sum of the $s$ independent through-depth populations at this common depth. Then $h$ is the probability generating function of one plus the sum of a Poisson$(\log 2)$ number of such jumps.

For completeness $Q$ is also a probability generating function. In passing from $g_r$ to $g_{r+1}=g_r(1-W_r/2)^{1/2^{r+1}}$, where $g_r=2\exp(-\sum_{j<r}2^{-j-1}\log(1-W_j/2)^{-1})$, the decrement is positive coefficientwise. Indeed $g_r W_r^s$ is positive coefficientwise for $s\ge1$, since $W_r$ is a monomial times a constant times $\prod_{j<r}(1-W_j/2)^{-2^{r-j}}$ and the exponents stay negative upon multiplying by $g_r$. Use the ordinary binomial expansion of $1-(1-W_r/2)^{1/2^{r+1}}$. The $r=0$ decrement alone gives strict positivity in every positive degree. Now $g_0=2$ and $\lim_r g_r(1)=1$. This also describes $h$ as one plus the sum of a geometric number of independent $Q$-jumps with count probabilities $2^{-k-1}$ for $k\ge0$.

Inverting $w=h(u)$ as a germ gives $2/h^{-1}(w)=-\Psi(-1/w)$. Laurent inversion yields
$$
      b_n=\frac{2(-1)^n}{n}d_n,\qquad
               d_n=[u^{n+1}](2-Q(u))^n .
$$
For $N$ Poisson of mean $n\log2$ and $S$ the sum of $N$ independent jumps of law $K/\log2$,
$$
                  d_n=4^n\,\mathbb E[(-1)^N\mathbf1_{S=n+1}].
$$
This follows by expanding $\exp(-nK(u))$. The factor $4^n$ and the two independent signs in $d_n^2$ make the direct probability formula sensitive to cancellation.

## 2. An exact reduction to ordinary balanced words

A more concrete cancellation rule produces the jump law without a random tree. For each $m\ge1$ take a uniformly random balanced binary word $w$ of length $2m$, with $m$ zeros and $m$ ones. Pair its letters in order from the left. Erase $01,10$, replace $00$ by $0$ and $11$ by $1$, and concatenate the surviving letters in order. Repeat until the word is empty. Each pass gives a balanced word of at most half the preceding length. Write $A(w)$ for the total number of pairs processed on all passes, including the first $m$. Then
$$
 \boxed{\displaystyle
  K(u)=\sum_{m\ge1}\frac1{2m}\frac{\binom{2m}{m}}{4^m}
                      \mathbb E_m[u^{A(w)}].}                        \tag{2}
$$
In particular $m\le A(w)\le2m-1$. No assumption of independence between passes is needed.

For the proof take the tree of §1. Conditional on $k$ parents, $j$ children have probability $\binom{j-1}{2k-1}2^{-j}$ for $j\ge 2k$. Reverse a tree population path ending with $m$ individuals, using
$$
       \frac{1}{2k}\binom{j-1}{2k-1}=\frac1j\binom{j}{2k}.
$$
At each step the factor $1/2$ in the depth law is used up. Thus the contribution to $K$ over paths ending at $m$ is $R_m(u)/(2m)$ with
$$
       R_0=1,\qquad R_j=(u/2)^j
                 \sum_{0\le k\le j/2}\binom j{2k}R_k \quad(j>0).
$$
Here the $k=0$ term accounts for the founder weight $2^{-j}$ in (1). Equivalently start with $2j$ independent fair bits. Each pair survives independently with probability $1/2$ and yields a fair bit if it survives. The original word is balanced exactly if the surviving word is balanced, because each unequal pair contributes zero imbalance while each equal pair doubles the imbalance of its output bit. An odd number of survivors precludes balance. This gives the same recursion for $R_j=\mathbb E[u^A{\bf1}_{\rm balanced}]$, proving (2).

There is a closed-form check that separates the role of the later passes. Charge only the first $m$ pairs. Then (2) gives
$$
  K_{\rm first}(u)=\log\frac2{1+\sqrt{1-u}},\qquad
  h_{\rm first}(u)=1-\sqrt{1-u},\qquad h_{\rm first}^{-1}(w)=2w-w^2.
$$
Thus $2/h_{\rm first}^{-1}(w)=w^{-1}+1/2+\sum_{n\ge1}2^{-n-1}w^n$, giving area defect $\sum_{n\ge1}n4^{-n-1}=1/9$. The actual defect already exceeds this in its first two summands, $b_1^2+2b_2^2=9/64$. Also no independent, identically distributed positive integer holding times for the original pairs can absorb the subsequent passes. An identity $K=K_{\rm first}\circ T$ with a probability generating function $T$ vanishing at zero forces $[u]T=1$ since both linear coefficients are $1/4$. It would give $T=u$, already false in degree two. In fact the forced $T=2Q-Q^2$ has coefficient $-1/8$ in degree two.

## 3. An exact first-return interpretation, with a geometric average

There is a distinction between a positive first-return probability generating function and the function produced by the actual dynamics. It appears at the fourth cost unit.

Take a sequence of bits $b=(b_0,b_1,\ldots)$ and nested grids
$$
       \Gamma_r=(b_0+2b_1+\dots+2^{r-1}b_{r-1})+2^r\mathbb Z,
       \qquad \Gamma_0=\mathbb Z .
$$
Use a simple symmetric walk from zero until its first return, restricted to excursions whose first step is positive. For an excursion of length $2m$, take all visits to $\Gamma_r$ in order and erase consecutive repetitions of the same site. The number of transitions remaining is $2m_r$. It is zero if there is no visit, and otherwise even since the first and last visits are to the same least nonnegative grid site. In particular $m_0=m$, and sufficiently high grids give zero. Let
$$
       J_b(u,v)=\sum_E 2^{-|E|}v^{m_0(E)}u^{m_1(E)+m_2(E)+\cdots}
$$
over these positive first returns. The sum at $(1,1)$ is $1/2$ by recurrence, also by the ordinary one-sided walk count. The higher-level costs are additive on concatenations of positive excursions at a common minimum. At each grid the nonempty visit lists of the separate excursions all start and end at the same first grid point.

Write $b'$ for the suffix after dropping the first bit and $v'=u(v/(2-v))^2$. There are exact relations
$$
 \begin{aligned}
 J_{0b'}(u,v)&=v/4+(1-v/2)J_{b'}(u,v'),\\
 J_{1b'}(u,v)&=\frac{v/4}{1-J_{0b'}(u,v)} .                       \tag{3}
 \end{aligned}
$$
For the first identity a two-step return gives $v/4$. Otherwise the walk compressed onto the even sites gives a positive excursion of length $2k$. Every step of this compressed excursion costs $v/4$ in the original walk, and at each of the $2k-1$ intermediate positions there can be any number of two-step returns costing $v/2$ each in total. They never hit zero. Thus the ordinary factor is $(v/4)^{2k}(1-v/2)^{1-2k}$, with the new $u^k$ for grid one. The remaining grids are exactly the suffix grids. This proves the first identity. For the odd grid remove the initial and final steps and translate down by one. The intervening walk is any concatenation of positive excursions relative to a grid whose first bit is zero, retaining the suffix. The two deleted steps contribute $v/4$ with no higher transitions, giving the second identity.

Put $L_b=1-J_b$. Then (3) gives
$$
         L_{0b'}(u,v)L_{1b'}(u,v)=(1-v/2)L_{b'}(u,v').
$$
For independent fair bits this telescopes to
$$
   -\mathbb E_b\log L_b(u,u)=K(u),\qquad
        1-Q(u)/2=\exp\big(\mathbb E_b\log(1-J_b(u,u))\big).           \tag{4}
$$
The logs are unambiguous since $|J_b|\le1/2$ on the closed bidisk, so the bounded tail after averaging through $r$ bits costs $O(2^{-r})$. This is a positive first-return realization of the logarithm at precisely the quadratic dynamics.

In particular $Q/2$ is not the direct mean of these first-return laws. For every choice of the suffix, the two $J$ in (3) at $u=v$ start as $u/4+O(u^3)$ and $u/4+u^2/16+O(u^3)$. Expanding (4) gives
$$
         Q(u)/2-\mathbb E J_b(u,u)=u^4/2048+O(u^5) .
$$
It is half the variance of the second coefficient at this order. The two functions agree at one. Replacing the geometric mean by an arithmetic one before extracting a coefficient of its $n$th power therefore loses a signed correction even though all first-return masses agree at the endpoint.

## 4. Exact transport of a consecutive block

Take the bits of a nonnegative integer $b$ starting with its least significant bit, with trailing zeros. Write $x=2/u$, $Y_0=x$, $Y_{r+1}=Y_r^2-x$, so $Y_r=P_r(-x)$ for $r\ge1$. Define
$$
  M_b^{(r)}=Y_r L_b(u,W_r(u)),\qquad V_n=\prod_{b=0}^{n-1}M_b^{(0)} .
$$
For any $k\ge1$ let $d=2^r$ be the largest power of two dividing $k$. Then
$$
 \boxed{\displaystyle
            V_{k+d}=Y_r V_k-\frac{x}{2}V_{k-d}.}                     \tag{5}
$$
These identities can be read on $0<u<1$ or as Laurent series. Indeed $W_r=2x/Y_r^2$, so (3) gives
$$
       Y_r M_{2b}^{(r)}=\frac x2+M_b^{(r+1)},\qquad
       M_{2b}^{(r)} M_{2b+1}^{(r)}=M_b^{(r+1)} .
$$
The second equality groups a consecutive aligned block of length $d$ into a single factor. The first then gives (5). Also $V_0=1$ and
$$
                 V_1=\frac x2\left(1+\prod_{r\ge0}(1-W_r/2)\right).
$$
For this, $2L_0(u,W_r)-1=(1-W_r/2)(2L_0(u,W_{r+1})-1)$ and $W_r\to0$ for $0<u<1$.

Addition of an integer to an infinite bit sequence is defined by carrying from the first bit. It preserves the fair product measure, as is immediate on every fixed-length prefix. Thus (4) shows that the geometric mean of the product of $n$ consecutive factors $M_{b+j}^{(0)}$ with a random starting sequence $b$ is $((2-Q(u))/u)^n$. Its coefficient of $u$ is $d_n$. The recurrence (5) describes aligned products. It does not by itself evaluate that coefficient after the geometric average.

## 5. An inverse moment of a positive walk

Recall $\Psi(z)=z+b_0+\sum_{n\ge1} b_n z^{-n}$, $b_0=-1/2$, $a=|M|/\pi$. In the Dirichlet space of functions vanishing at zero let
$$
 Tf=f\circ h,\qquad S=2T^*T,\qquad P=2TT^*,\qquad
 f(w)=\Psi(-1/w)+1/w-b_0 .
$$
Both $S$ and $P$ are positive selfadjoint contractions by [TipContraction §5](TipContraction.md#5-sharp-squared-norm-and-strictness). Using $h=u/(2-Q)$ one has
$$
 Tf=-p,\qquad p(u)=Q(u)/u-1/2=\sum_{j\ge1}Q_{j+1}u^j,
        \qquad \|f\|^2=\sum_{n\ge1}n b_n^2=1-a .                     \tag{6}
$$
In particular $p$ has positive coefficients by the decrement argument of §1.

Under the isometry $v\mapsto (i v_i)_{i\ge1}$ to $\ell^2$ with mass $1/i$ at $i$, the operator $P$ acts by the substochastic kernel
$$
 W_{ij}=2i\sum_{\nu\ge1} T_{i\nu}T_{j\nu}/\nu,\qquad
           T_{i\nu}=[u^i]h^\nu.
$$
The sum of row $i$ is $2g_i\le1$, and $W_{ij}/i=W_{ji}/j$. Thus every moment $\langle p,P^k p\rangle$ is a sum of nonnegative walk weights, with initial and terminal test $iQ_{i+1}$. The total missing row mass weighted by $1/i$ has the closed value
$$
                \sum_{i\ge1}\frac{1-2g_i}{i}=2\ell(1)=\log(4/3).    \tag{7}
$$
Here $g_i=i[u^i](-\log(1-h))$ and $\ell=\log((1-h)/\sqrt{1-u})$. Use monotone convergence and the sector estimate of [TipContraction](TipContraction.md).

Let $\mu_p$ be the spectral measure of $P$ at $p$ and $\nu_f$ the spectral measure of $S$ at $f$. The intertwining $PT=TS$ gives $d\mu_p=x\,d\nu_f/2$. The operator $T$ is injective by the identity theorem, so $\nu_f$ has no atom at zero. Consequently
$$
 \boxed{\sum_{n\ge1}n b_n^2
      =2\int_{(0,1]}x^{-1}d\mu_p(x)
      =2\sum_{j\ge0}\langle p,(I-P)^j p\rangle .}                   \tag{8}
$$
Each term in the last series is nonnegative as a quadratic form. The matrix $I-P$ itself has negative off-diagonal entries, so individual path contributions to the last representation can have either sign. The positive walk gives the ordinary moments of $\mu_p$. Equation (7) concerns a different observable from the inverse moment (8).

## 6. A lower bound for the cost of recovering the inverse moment

The positive contraction provides a monotone convergent scheme for the target, but the convergence is exceptionally slow. If
$$
 R_N=1-a-2\sum_{j=0}^{N-1}\langle p,(I-P)^j p\rangle
           =\langle f,(I-S)^N f\rangle ,
$$
then
$$
 \boxed{\displaystyle
  \liminf_{N\to\infty}(\log\log N)^5 R_N
              \ \ge\ \frac45(\pi\log2)^4 .}                        \tag{9}
$$
This is specific to the inverse moment scheme and leaves other algorithms for area open. The obstruction is at the opposite end of the parameter set from the sector used for the upper norm bound.

First, $h$ is continuous on the closed disk because its coefficients are summable, and the only contact with the unit circle is $h(1)=1$ by strict positivity of all its coefficients. Thus every $T^*\xi$ extends analytically across a common neighborhood of $w=-1$, with derivative bounded there by $C\|\xi\|$. Indeed the image under $T$ of the Dirichlet evaluation kernel at $w$ is $-\log(1-\bar w h(u))$. It remains an antiholomorphic Dirichlet-valued kernel for $w$ in that neighborhood, by the uniform lower bound on $|1-\bar w h(u)|$. Its derivative in $\bar w$ has $u$ derivative $h'(u)/(1-\bar w h(u))^2$ of bounded area norm, since $h=T(u)$ has finite Dirichlet norm.

Put $L=\log N$, $H=\log L$ and
$$
 F_N=(I-(I-S)^N)f=T^*\xi_N,\qquad
 \xi_N=2T\sum_{j=0}^{N-1}(I-S)^j f .
$$
One has $\|F_N\|\le\|f\|$ and $\|\xi_N\|^2\le2N\|f\|^2$ by $(1-(1-x)^N)^2/x\le N$. On a disk centered at $-1+\delta$ of radius $2\delta$ for fixed sufficiently small $\delta>0$, the extension thus has $|F_N'|\le C\sqrt N$. On the concentric disk of radius $\delta-1/L$ use ordinary Dirichlet derivative evaluation to get $|F_N'|\le CL$. Hadamard three circles at radius $\delta$ yields $|F_N'|\le C' L$, since the outer interpolation weight is
$$
       \frac{\log(\delta/(\delta-1/L))}{\log(2\delta/(\delta-1/L))}
             =O(1/L).
$$
In particular between any fixed list of points $w(q)=-\exp(-L^{-q})$, $q>1$, the variation of $F_N$ is $o(H^{-2})$.

At the same points the real positive parameter ray gives
$$
 f(w(q))=-\frac14+\frac{(\pi\log2)^2}{q^2 H^2}+o(H^{-2}).
$$
For this, at $c=1/4+\eta$ the orbit $z\mapsto z+z^2+\eta$ in coordinates centered on $1/2$ crosses a fixed large threshold after $(\pi+o(1))/\sqrt\eta$ steps. This is the real passage calculation of [TwoSheets §4](TwoSheets.md#4-bounds-for-the-ratio) with $t=2\sqrt\eta$. The crossing value is bounded above and away from the escape boundary. Thus $\log(1/G(c))=(\pi\log2+o(1))/\sqrt\eta$ by doubling. Substitute $G=L^{-q}$ and use $1/w(q)=-1+O(L^{-q})$.

For a fixed partition $1<q_0<\cdots<q_l<\infty$ take consecutive differences of the Dirichlet kernels at $w(q_i)$. Their Gram matrix divided by $H$ tends to the diagonal matrix of the increments $q_i-q_{i-1}$, because
$$
  -\log(1-w(q_i)w(q_j))=\min(q_i,q_j) H+O(1).
$$
Project $f-F_N=(I-S)^N f$ onto their span. The evaluation differences just computed give
$$
 \liminf H^5 R_{2N}
 \ge(\pi\log2)^4
       \sum_{i=1}^l
       \frac{(q_i^{-2}-q_{i-1}^{-2})^2}{q_i-q_{i-1}} .
$$
Refine the partition, then send the lower endpoint to one and the upper endpoint to infinity. The supremum on the right is $(\pi\log2)^4\int_1^\infty4q^{-6}dq$. This is (9) for even indices, and monotonicity supplies all indices.

It follows also that $\liminf_{\eta\downarrow0}(\log\log(1/\eta))^5\nu_f([0,\eta])\ge4(\pi\log2)^4/5$, by $R_N\le\nu_f([0,\eta])+\|f\|^2 e^{-N\eta}$ with $N=\lceil\eta^{-2}\rceil$. Thus every higher inverse moment $\int x^{-1-\epsilon}d\mu_p$ diverges for $\epsilon>0$. In particular the function $2\int (x+t)^{-1}d\mu_p(x)$ has a finite value at zero but no positive Hölder rate there, since its deficit is $\int t/(x+t)d\nu_f$. This observation will also rule out a linear differential equation.

The same constant in (9) is a lower bound for the normalized error of **any** polynomial filter $Q_N$ of degree at most $N$ with $Q_N(0)=0$ and $0\le Q_N\le1$ on $[0,1]$, applied as $\int Q_N\,d\nu_f=2\int(Q_N/x)\,d\mu_p$. Indeed the real Markov polynomial inequality gives $|Q_N'|\le2N^2$ there. On $[0,N^{-3}]$ the residual $1-Q_N$ is therefore at least $1-2/N$. Apply the small-interval bound above. This still permits signed, unbounded or rational extrapolation outside this normalized class.


## 7. The regularized function satisfies no linear polynomial differential equation

For $t>0$ put
$$
 F(t)=2\int\frac{d\mu_p(x)}{x+t},\qquad
 H(t)=F(0)-F(t)=\int\frac{t}{x+t}\,d\nu_f(x),
 \qquad F(0)=1-a.
$$
Then $F$ is not D-finite. In fact, suppose it satisfied a nonzero linear differential equation with polynomial coefficients. Then $H$ would satisfy one too, since the derivatives of $H$ would be in a finite-dimensional vector space over the rational functions. Put $D=t\partial_t$. Substituting $t^k\partial_t^k=D(D-1)\cdots(D-k+1)$ and removing a common power of $t$ gives
$$
               \sum_{j=0}^m t^j P_j(D)H=0,\qquad P_0\ne0 .
$$
For $L=t/(x+t)$ one has $DL=L(1-L)$, so $D^k L$ is a polynomial in $L$ vanishing at zero, bounded on $0\le L\le1$. Differentiation and dominated convergence show $D^kH(t)\to0$ as $t\downarrow0$ at every order, since $\nu_f$ has no atom at zero. Hence $P_0(D)H=O(t)$.

Writing $y(v)=H(e^{-v})$ yields $P_0(-\partial_v)y=O(e^{-v})$ with all derivatives of $y$ tending to zero. Factor the polynomial over the complex numbers. Each partial product applied to $y$ also tends to zero. If $z'-\lambda z=O(e^{-b v})$ for some $b>0$ and $z\to0$, then $z$ decays exponentially. For $\Re\lambda<0$ integrate forward from a fixed point, and for $\Re\lambda\ge0$ integrate the equation for $e^{-\lambda v}z$ backwards from infinity. Removing the factors one at a time gives $H(t)=O(t^\epsilon)$ for some $\epsilon>0$, contrary to §6.

Consequently the ordinary walk moments $a_j=\langle p,P^j p\rangle$ obey no nontrivial linear recurrence with polynomial coefficients, even eventually. Such a recurrence, multiplied by powers of $z$ and summed, gives an inhomogeneous polynomial differential equation for $A(z)=\sum_j a_j z^j$ with polynomial right side, via $z\partial_z$. Different shifts yield distinct powers of $z$ after clearing denominators. Differentiation sufficiently many times kills the polynomial right side. But $F(t)=2A(-1/t)/t$ for $t>1$, and rational substitution and multiplication preserve finite-dimensional derivative span. The resulting equation for $F$ holds on the whole positive axis by analyticity, a contradiction.

The inverse moment formula and this obstruction also hold, with rescaling, using only $\|T\|\le1$ and operators $TT^*,T^*T$. That weaker bound follows from univalence and change of variables. The sharp half bound in [TipContraction](TipContraction.md) supplies the particular walk normalization in (7) with finite total weighted loss. Neither the loss nor the absence of a differential equation settles the possible closed forms of $F(0)$.
