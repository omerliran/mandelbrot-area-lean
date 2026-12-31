# The area from tree probabilities and the precision it requires

We use the law $L_n$, its probability generating polynomial $W_n$ and the orbit $p_n(c)$ from [TreeHeights](TreeHeights.md). Set $d=2^{n-1}$, $m(E)=|E|/\pi$ and $a=m(M)$. The following statements are informal proofs.

* The normalized area is recovered exactly by a limit using the probability laws.
* For some fixed $\delta>0$ we can keep **all moments up to degree $\lfloor\delta d\rfloor$ exactly** at each $n$, preserve the first and last fixed fractions of the integer orbit coefficients and change every probability by at most an exponentially small relative amount, yet change the area limit by a strictly positive amount.
* The changed laws fail the exact quadratic iteration. Thus the moment evaluation in [TreeHeights (4)](TreeHeights.md#3-the-limiting-law-and-its-moments) needs additional dynamical information to evaluate the area.

## 1. A polynomial test for the set

We have
$$
       \boxed{\displaystyle
          a=\lim_{n\to\infty}m\{ |c|\le2:\ |W_n(4c)|\le d^{20}\}.}     \tag{1}
$$
In fact the indicators converge at **every** point. The exponent 20 is only a convenient choice.

For $c\ne0$ use [TreeHeights (2)](TreeHeights.md#1-a-probability-law-from-the-two-fixed-points) in the form
$$
 W_n(4c)=\frac1{2\sqrt c}\int_0^c
      \left(p_n'(v)-\frac{1-4v}2 p_n''(v)\right)
                         \frac{dv}{\sqrt{c-v}} .                    \tag{2}
$$
We may use any piecewise smooth path avoiding $c$ up to the endpoint, continuing the square root from $\sqrt c$. Indeed substitution of $\sqrt{c-v}$ makes the integrand a polynomial differential with prescribed initial and final points.

On $|c|\le1/4$ use $|W_n(4c)|\le1$ by positivity. For $c\in M$ elsewhere take $\epsilon=12^{-n}$. On the $3\epsilon$ neighborhood of $M$, $|p_j|\le3$ for $j\le n$ for large $n$. Compare with the orbit over a point of $M$, bounded by two, and bound the difference by $3\epsilon\sum_{k<j}5^k$ by induction. Thus the parenthesis in (2) is $O(\epsilon^{-2})$ on the $2\epsilon$ neighborhood by Cauchy estimates.

We can join zero to $c$ in the latter neighborhood by a polygonal path of length $O(1/\epsilon)$. Indeed the closed grid squares of side $\epsilon/2$ intersecting the compact connected $M$ form a connected chain system with $O(1/\epsilon^2)$ squares. Use a path without repeated squares through their centers, joining the endpoints in their own squares. Stop at the first hit of the circle of radius $\epsilon$ about $c$, then go straight to $c$. The integral of $|dv|/\sqrt{|c-v|}$ is $O(\epsilon^{-3/2})$. Thus $|W_n(4c)|=O(12^{7n/2})$, eventually less than $d^{20}$.

For $c\notin M$ write $\Phi$ for the exterior uniformization normalized by $\Phi(c)/c\to1$ at infinity, $\Psi$ for its inverse, $G=\log|\Phi|$ extended by zero on $M$ and $H=\Phi'/\Phi$ in the exterior. Then
$$
       |W_n(4c)|\sim
        \frac{\sqrt\pi\,|1-4c|}{4\sqrt{|c|}}\,|H(c)|^{3/2}
                                      d^{3/2}|\Phi(c)|^d .            \tag{3}
$$
Here we use the usual facts that $d^{-1}\log^+|p_n|\to G$ locally uniformly and that in compact exterior neighborhoods
$$
              p_n=\Phi^d(1+O(e^{-\alpha d}))
$$
for some $\alpha>0$, also with derivatives of the relative error on smaller neighborhoods. To see the first convergence, successive normalized functions differ on bounded sets by $O(1/d)$ by the recursion. For the second, from any sufficiently late index take the product for $\Phi^d/p_n$ of $(1+c/p_j^2)^{2^{n-1-j}}$ over $j\ge n$, using the branches near one. The product holds first near infinity, and then along any compact exterior path to the point by continuation and uniform escape. Its error is exponentially small there. The exterior map here is the classical parameter Böttcher map.

Fix $0<\eta<G(c)$ small and finish the path by
$$
     v(t)=\Psi(e^{-t}\Phi(c)),\qquad \eta\ge t\ge0 .
$$
The earlier part can stay inside $G<G(c)-\eta/2$, the connected interior of an equipotential. Its integral is exponentially smaller than (3) by the first convergence and Cauchy estimates on a fixed neighborhood. On the last part the parenthesis in (2) equals
$$
      d^2 e^{-dt}\Phi(c)^d
                    \left(-\tfrac12(1-4v)H(v)^2+O(1/d)\right).
$$
Here $c-v=t/H(c)+O(t^2)$, and $-v'(0)=1/H(c)$. No leading factor vanishes. The elementary integral $\int_0^\infty e^{-dt}t^{-1/2}dt=\sqrt{\pi/d}$ therefore gives (3), by scaling $t$ and dominated convergence. This proves (1).

## 2. Changing the integer polynomials

Put $\kappa=7/8$, $\sigma=1/1000$. For sufficiently large $n$ set
$$
 k=\kappa d,\qquad s=\lfloor\sigma d\rfloor,\qquad
 U=\binom{k+s}s .
$$
Change the coefficients $t_{n,j}=[c^j]p_n$ only at $j=k,\ldots,k+s$, by adding
$$
          \Delta t_{n,k+r}=2U(-1)^r\binom sr
                           \frac{C_{k+r-1}}{C_{k-1}}\quad (0\le r\le s),       \tag{4}
$$
where $C_i$ are the Catalan numbers. Leave small $n$ unchanged. The new polynomials are monic of the same degree with integer coefficients, unchanged modulo two. Indeed for rising factorials,
$$
 \frac{C_{k+r-1}}{C_{k-1}}=\frac{4^r(k-1/2)_r}{(k+1)_r},\qquad
 U\binom sr/\binom{k+r}r=\binom{k+s}{s-r}.
$$
Also $4^r(k-1/2)_r/r!$ is integral by the power series of $(1-4z)^{-k}\sqrt{1-4z}$. The bound $U\le(e(k+s)/s)^s$ gives
$$
                  |\Delta t_{n,j}|\le 2U8^s\le e^{0.012d}
$$
for large $n$. We could multiply (4) by a further power of two of exponent proportional to $d$ with a small enough proportionality constant if stronger modular agreement were desired.

Apply exactly the linear operations of [TreeHeights](TreeHeights.md) to the modified polynomials. The change to the generating polynomial is
$$
         \Delta W_n(q)=\frac{2U}{C_{k-1}}q^{k-2}(q-1)(1-q)^s .         \tag{5}
$$
This follows from the successive differences of the ratios $R_{n,j}=t_{n,j}/C_{j-1}$. In particular the total mass stays one and all ordinary moments through $s$ agree by the zero of order $s+1$ at one. We verify positivity next.

## 3. Relative errors and positivity

Let $D_{n,j}=(4j-6)t_{n,j-1}-jt_{n,j}$. For $j\ge2$ we have
$$
         [q^{j-2}]Q_n=\frac{(j-1) D_{n,j}}{2\cdot 4^{j-2}}
$$
with $Q_n$ as in TreeHeights. Only $k\le j\le k+s+1$ can be affected. In that range the product $2p_{n-1}(q/4)Q_{n-1}$ in the positive recursion [TreeHeights (1)](TreeHeights.md#1-a-probability-law-from-the-two-fixed-points) gives
$$
       D_{n,j}\ \ge\ \frac{d}{j-1}(2d-2)t_{n-1,i},\qquad
                              i=j-d/2-1 .
$$
Indeed retain just the top degree $d/2-1$ in $Q_{n-1}$, with $D_{n-1,d/2+1}=2d-2$. Begin with a complete tree of $d/4$ leaves and split any $i-d/4$ of them into pairs. This respects the height limit $n-2$ and gives
$$
       t_{n-1,i}\ge\binom{d/4}{i-d/4}\ge 2^{d/16}
$$
for large $n$, since the lower index and its complement are at least $d/16$ and $\binom Nr\ge(N/r)^r$ for $1\le r\le N/2$. Thus $|\Delta D_{n,j}|\le e^{-0.02d}D_{n,j}$ for large $n$ by the bound in §2.

The new probabilities are therefore nonnegative on the same support and the relative error on that support is at most $e^{-0.02d}$. The same bound holds for **every** nonzero average of a nonnegative function of $L_n$, even one depending on $n$, including arbitrarily high moments and exponential tilts. It also holds for $R_{n,j}$ and $t_{n,j}$ where positive, by summing the probabilities.

The interval distribution from TreeHeights survives as well. Write tildes for changed polynomials. Then $\widetilde S_n(u)=u-\widetilde p_n(u(1-u))$ has the original reflection identity, $\widetilde S_n(0)=\widetilde S_n'(0)=0$ and $\widetilde S_n(1)=1$. Moreover
$$
                  \widetilde S_n''(u)=2\widetilde Q_n(4u(1-u))
$$
has nonnegative Bernstein coefficients in degree $2d-2$ by positivity and degree elevation. This follows by multiplying each term by a suitable power of $u+(1-u)$. Hence the degree $2d$ Bernstein coefficients of $\widetilde S_n$ have nonnegative second differences and start with two zeros, so increase weakly to one. This realizes $\widetilde S_n$ as a mixture of order statistic distribution functions of $2d$ independent uniforms. It is also the probability of an event on $2d$ independent bits of bias $u$, because the coefficient at index $i$ times $\binom{2d}i$ is an integer by the ordinary integer coefficients, and lies between zero and $\binom{2d}i$. Select that many of the configurations of each weight. We do not claim the recursive construction of TreeHeights for this event.

## 4. A different limiting area

Define
$$
    J(c)=\kappa\log|c|+\sigma\log|1-4c|
     +(\kappa+\sigma)\log(\kappa+\sigma)
                   -\kappa\log\kappa-\sigma\log\sigma ,
$$
taking $\log 0=-\infty$. Then
$$
       \boxed{\displaystyle
        \lim_n m\{ |c|\le2:\ |\widetilde W_n(4c)|\le d^{20}\}
                          =m(M\cap\{J<0\})<a.}                       \tag{6}
$$
Indeed $d^{-1}\log|\Delta W_n(4c)|\to J(c)$ by (5) and Stirling's formula. The exceptional level $J=0$ is null. On $M$ the bound in §1 is $o(d^{20})$, so only $J<0$ survives up to that null set. On the connected exterior, $J=G$ holds only on a null set since the functions are real analytic there and have different logarithmic growth at infinity. Off this set the term of greater exponential rate dominates by (3) and excludes the point. Dominated convergence gives the equality. The strict inequality follows already from $J(-1)>0$ and $-1$ being an interior point of $M$ with a superattracting cycle of period two.

There is a direct way to detect the changed laws. In $\widetilde p_{n-1}^2-p_{n-1}^2$ the first changed term has degree $k/2+1$ for large $n$, while $\widetilde p_n-p_n$ begins in degree $k$. Thus the quadratic recursion excludes these examples. The moment data proved in TreeHeights are insufficient to do so even with the exact finite information specified above. A route using the full recursion and controlling cancellation at complex arguments remains open.

[Exact checks](check_tree_heights.py) cover the positive recursion and moment preservation in finite examples. No estimate of the target area enters the check.
