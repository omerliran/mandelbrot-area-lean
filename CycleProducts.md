# A limit on simplifying the collision factors

Informal argument, 27 December. Put $f_c(z)=z^2+c$ and $P_i(c)=f_c^i(c)$. The factors in [the root-sum formula](CollisionRoots.md) include
$$
      R_k(c,P_i(c)),\qquad
      R_k(c,z)=\frac{f_c^k(z)+z}{f_c^k(z)} .
$$
Indeed the difference $P_{n+k}-P_n$ factors as $P_{k-1}^2$ times the product of $P_{i+k}+P_i$ for $0\le i<n$. At infinity in $z$, $R_k$ has value one. On a cycle of period dividing $k$, away from zero, it has value two. One might try to replace it by a much simpler rational function whose **product** around the cycle is constant. Even allowing the individual factors to vary around the cycle, even allowing the rational function to change with the period, this requires unbounded degree.

**Claim.** For every $d$ there is $N(d)$ with the following property. Suppose $p>N(d)$,
$$
 R\in\mathbb C(c)(z),\qquad \deg_z R\le d,\qquad R(c,\infty)=1 .
$$
Suppose that on some open subset of just **one** attracting component of exact period $p$ the product
$$
                      \prod_{i=0}^{p-1} R(c,f_c^i(z(c)))              \tag{1}
$$
on the attracting cycle is defined, finite, nonzero and of constant modulus. Then the product is **one**, and
$$
               R(c,z)=\frac{V(c,f_c(z))}{V(c,z)},\qquad
                      V\in\mathbb C(c)(z),\quad\deg_z V\le d .         \tag{2}
$$
There is no bound on the degrees in $c$. Having constant modulus almost everywhere on the open set suffices. Normalization matters. On the fixed polynomial in §1, if $R(\infty)=b\ne0$ is finite, the corresponding conclusion for sufficiently large $p$ has $b$ in front of the quotient, contributing exactly $b^p$.

For application to the root sum, a product as in (2) contributes only $V(c,P_n)/V(c,P_0)$ along an orbit segment, whenever defined. In particular this rules out a uniformly bounded degree substitute with the same exact cycle average $\log 2$ on even one component at each of unboundedly many periods. It does **not** rule out asymptotic approximation of averages, cancellation after integration, or a finite value for the root-sum limit.

## 1. A result for one polynomial

Fix $c$ with $|c|>16$, write $f=f_c$ and let $D$ be the disk about zero of radius $2\sqrt{|c|}$. The two analytic inverse branches of $f$ on a neighborhood of $\overline D$ have disjoint compact images of $\overline D$ in $D$ and contract Euclidean distance. This follows from the square roots of $w-c$ and their derivatives. Each periodic word gives a periodic point, with exact period given by the shortest repeated block. Indeed a composition of the inverse branches has a unique fixed point in $D$, and the disjoint images recover its successive symbols. There are $2^n$ such points of period dividing $n$, accounting for all the roots. They are repelling for $f$.

We prove the following assertion with a threshold allowed to depend on $f,d$. If $p$ is sufficiently large and a nonzero rational function $R(z)$ of degree at most $d$ has a common finite nonzero product on **all exact $p$ cycles**, with no zeros or poles on them, then
$$
          R(z)=b\,V(f(z))/V(z),\qquad b\ne0,\quad \deg V\le d .        \tag{3}
$$
In particular if $R(\infty)=1$ then $b=1$ and $V$ has neither zero nor pole at infinity. The hard point here is uniformity in $R$. We need the conclusion about the actual functions at large finite periods, even when they degenerate in the limit.

Suppose instead we have counterexamples $R_j$ at periods $p_j\to\infty$. Multiplication by a scalar has no effect on the assertion. Take reduced numerators and denominators as points in two projective spaces of polynomials of degree at most $d$. Pass to a limit $x_0$ of the pairs $x_j$. Use affine charts at that point to write the functions as $R_x$. We keep *both* limiting polynomials, even if they have common zeros.

Choose a periodic point $\beta$ of exact period $r$ whose cycle misses the forward orbits of all finite zeros of the two limiting polynomials. This is possible since each such orbit meets at most one cycle. All iterated preimages of $\beta$ now avoid the two zero sets as well. Write $g_v$ for the inverse branch given by a word $v$, in the convention $g_{v w}=g_v\circ g_w$. Let $u$ be the primitive word of length $r$ with $g_u(\beta)=\beta$ and set $g=g_u$.

## 2. Products with a long repeated block

Choose a local analytic nonvanishing $a(x)$ with
$$
                 a(x)^r=\prod_{i=0}^{r-1}R_x(f^i(\beta)).
$$
For a word $v$ of length $l$ put
$$
 A_v(x,w)=a(x)^{-l}\prod_{i=0}^{l-1} R_x(f^i(g_v(w))),\qquad
 U(x,w)=\prod_{k\ge0} A_u(x,g^k(w)).
$$
The second product is meromorphic for $w\in D$ and $x$ near $x_0$. Indeed $g^k(w)$ approaches $\beta$ geometrically and uniformly, and $A_u(x,\beta)=1$. The tail is a nonvanishing analytic factor and only finitely many initial factors can have divisors. At every fixed iterated preimage $w$ of $\beta$ the germ at $(x_0,w)$ is analytic and nonzero. In particular $U(x,\beta)=1$.

Define
$$
 B_v(x,w)=A_v(x,w)\frac{U(x,g_v(w))}{U(x,w)} .
$$
Thus $B_u=1$ and for any words $v,l$,
$$
                B_{v l}(x,w)=B_v(x,g_l(w)) B_l(x,w).                \tag{4}
$$

After taking a subsequence let $p_j\equiv s\bmod r$, with $0\le s<r$. Use all words $v$ of length congruent to $s$ with $g_v(\beta)\ne\beta$. Call this collection $\mathcal V$. For each fixed $v\in\mathcal V$, the word
$$
                      u^{(p_j-|v|)/r}v
$$
has exact period $p_j$ for all sufficiently large $j$. Otherwise a repeating length $k$ dividing $p_j$, $k\le p_j/2$, would force the first $r$ letters and the $r$ letters starting $k$ places later in the long prefix to coincide. Primitivity forces $r\mid k$. The whole word would repeat $u$, contradicting the choice of $v$.

Let $w_{v,j}$ be the fixed point for this word. It tends to $\beta$. Using (4) and cancellation of $U$ at the fixed point gives
$$
           B_v(x_j,w_{v,j})
               =a(x_j)^{-p_j}\prod_{i=0}^{p_j-1}R_{x_j}(f^i(w_{v,j})). \tag{5}
$$
Here and below $R_{x_j}$ uses the scalar in the chosen charts. The equality follows as a meromorphic identity from $B_u=1$ and is evaluated where all the final expressions are regular. For each finite selection of $v$ the right sides are the same for all sufficiently large $j$. In particular all $B_v(x_0,\beta)$ are the same nonzero number.

## 3. Why the equalities persist for the varying rational functions

Fix $v_0\in\mathcal V$. In the local ring $\mathcal O$ of analytic germs in $x$ at $x_0$, with maximal ideal $\mathfrak m$, form the ideal
$$
         I=(F_v:v\in\mathcal V),\qquad
         F_v(x)=B_v(x,\beta)-B_{v_0}(x,\beta).
$$
Choose a finite generating subfamily $F_{v_1},\ldots,F_{v_t}$. We use the Noetherian property of analytic local rings. It follows by induction from Weierstrass division, since after a coordinate choice the quotient by one nonzero nonunit is a finite module over the ring with one fewer variable.

We claim the following memberships, with $I$ extended to the rings of analytic germs at $(x_0,\beta)$ or $(x_0,\beta,\beta)$ as appropriate:
$$
 \begin{aligned}
      B_l(x,w)-1 &\in I && (|l|=r),\\
      B_v(x,w)-B_{v_0}(x,w') &\in I && (v\in\mathcal V).
 \end{aligned}                                                        \tag{6}
$$
Proving just vanishing on the zero set of $I$ would be insufficient for the argument.

Work first modulo $I+\mathfrak m^N$ for an arbitrary positive integer $N$. This is a finite dimensional complex algebra. The truncated Taylor series in $x$ of the $B$'s are meromorphic in $w$ with coefficients in that algebra. This follows directly by differentiating the finitely many meromorphic factors and the analytic tail. All evaluations at preimages of $\beta$ are regular. Every $B_v(x,\beta)$ for $v\in\mathcal V$ has the same value $L$, which is a unit since its constant term is nonzero.

For a word $l$ of length $r$, use (4) at $\beta$ for all $v\in\mathcal V$ with $lv\in\mathcal V$. Division by $L$ gives
$$
                         B_l(x,g_v(\beta))=1 .
$$
There are infinitely many distinct arguments in a common compact subset of $D$. Indeed for each sufficiently large length congruent to $s$ all the branch values are distinct, and at most two are disallowed since $g_l$ is injective. All lie in the two compact first images. By the identity theorem in each coordinate $B_l(x,w)=1$ throughout $D$ in this quotient. The same holds for every length divisible by $r$ by (4).

Now fix $v\in\mathcal V$ and let $l$ vary over words of length divisible by $r$ with $vl\in\mathcal V$. Equation (4) gives $B_v(x,g_l(\beta))=L$ and the same accumulation argument makes $B_v(x,w)=L$. This proves both memberships modulo $I+\mathfrak m^N$. Passing to all $N$ gives (6) by [Krull intersection](https://stacks.math.columbia.edu/tag/00IP) on the enlarged local rings modulo $I$, with the ideal generated by $\mathfrak m$.

For the $t$ generators the second line of (6) now gives a matrix of analytic germs $H$ such that
$$
 \big(B_{v_i}(x,w_i)-B_{v_0}(x,w_0)\big)_{i=1}^t
   =(\mathrm{Id}+H(x,w_0,\ldots,w_t))\,(F_{v_i}(x))_{i=1}^t ,
                 \qquad H(x,\beta,\ldots,\beta)=0 .
$$
To obtain the indicated normalization, subtract from each representation its specialization at all $w_i=\beta$, then add back the vector of generators. By (5) the left side vanishes at $x_j$, $w_i=w_{v_i,j}$, for all sufficiently large $j$. The matrices there approach the identity, so all the generators vanish at $x_j$. If $I=0$ the same conclusion is automatic. The first line of (6), used for only finitely many words, gives
$$
                         B_l(x_j,w)=1\qquad (|l|=r)
$$
as meromorphic identities throughout $D$ for all sufficiently large $j$. This finite use of the germs avoids assuming a common neighborhood for infinitely many words.

## 4. Extension and rationality

Fix such a $j$, drop the $x_j$ from the notation, and write
$$
        T=f^r,\quad q=2^r,\quad S(z)=a^{-r}\prod_{i=0}^{r-1} R(f^i(z)).
$$
The identities on the $q$ inverse branches give
$$
                    U(T(z))=S(z)U(z) \qquad(z\in T^{-1}D).
$$
They extend $U$ meromorphically to the whole plane. In detail, enlarge a disk of radius $b\ge 2\sqrt{|c|}$ to radius $b^2-|c|$. Its inverse images under $T$ lie in the old disk, since outside the old disk the first iterate has modulus at least $b^2-|c|$ and subsequent moduli increase. On the larger disk take
$$
               U(w)=\frac1q\sum_{T(z)=w} S(z)U(z).
$$
This is a meromorphic trace. At branch values the sum is single valued and has at most polar growth by the local power coordinates. It agrees with the previous function on the old disk. The equation continues to hold on the full preimage of the new disk by the identity theorem, since each of its components maps onto the disk by properness and hence meets the old preimage. The radii tend to infinity.

Counting poles with multiplicity on any sufficiently large disk of radius $b$ now gives
$$
                       q\,n_b(U)\le n_b(U)+n_b(S).
$$
All preimages of poles inside that disk lie in the same disk. Applying this also to reciprocals proves that $U$ has only finitely many finite zeros and poles. Write $U=V e^h$ with $V$ rational and $h$ entire. Then $e^{h\circ T-h}$ is rational without zeros or poles in the finite plane, hence constant. Thus $h\circ T-h$ is constant, zero at a fixed point. Iteration of $g$ on $D$ now makes $h$ constant.

It follows that $W(z)=R(z)V(z)/V(f(z))$ has product $a^r$ over every length $r$ orbit segment as a rational identity. Shifting the segment gives $W\circ T=W$, so $W$ is constant by degrees. This proves (3), since $2\deg V=\deg(V\circ f)\le\deg R+\deg V$. It contradicts the counterexamples. If $R(\infty)=1$, comparing orders there gives $\operatorname{ord}_\infty V=0$ and comparing values gives $b=1$.

## 5. From a single component to the parameter family

On an attracting component (1) is meromorphic. Constant nonzero modulus on an open set makes it a complex constant. By [irreducibility of the quadratic dynatomic curve, Theorem 1.2 in Buff and Tan](https://math.univ-angers.fr/~tanlei/papers/Irreducibility.pdf#page=1), the rational product has this same value on the entire exact period $p$ curve wherever defined. Indeed a nonempty analytic arc is Zariski dense on an irreducible curve. The open set where every factor is defined and nonzero misses only finitely many points of the curve. Thus the hypothesis of §1 holds at all but finitely many $c$ with $|c|>16$.

For clarity, the conclusion about the function field also follows by an elementary specialization test. For $R(c,\infty)=1$, a solution of (2) normalized by $V(c,\infty)=1$ must satisfy
$$
                    V(c,z)=\prod_{j\ge0} R(c,f_c^j(z))^{-1}
$$
as a formal series in $1/z$. This uniquely specified series satisfies the equation, since the $j$th factor is one modulo $(1/z)^{2^j}$. Its coefficients lie in $\mathbb C(c)$. Being rational of degree at most $d$ is a linear consistency test for a denominator of degree at most $d$ in $1/z$, with constant coefficient one, annihilating every coefficient above degree $d$ in the product of denominator and series. If inconsistent, a finite subsystem is inconsistent, by finite dimensionality, and this still holds at all but finitely many specializations by ranks. Outside the exceptional parameters for the leading coefficients, the formal series specializes to the corresponding series on the fiber.

If the claim failed for unbounded periods at a fixed $d$, take a sequence of such failures. A solution of (2) makes the product one on the generic cycle for $p>d$. Indeed a zero or pole of $V$ there would have to propagate around the entire cycle since $R$ is finite and nonzero and the points are noncritical, contradicting $\deg V\le d$. So the failed cases lack a function field solution. Choose one $c$ with $|c|>16$ avoiding the countable union of all the finite exceptional sets just described. This gives counterexamples to §1 for a single $f$ at unbounded periods, a contradiction.

The argument is qualitative. It supplies no effective growth rate for the minimum degree. The actual collision construction with $p\mid k$ has degree $2^k$ in $z$ and is outside any fixed bound.

## 6. A construction at half the period

The collision factors themselves use more degree than necessary for an exact orbit product. Let $p\ge2$, $h=\lceil p/2\rceil$, $e=2h-p\in\{0,1\}$. Then
$$
                 R(c,z)=\frac{f_c^h(z)+2z}
                                  {f_c^h(z)+f_c^e(z)/2}              \tag{7}
$$
has value one at infinity and degree at most $2^{\lceil p/2\rceil}$. For *all periods dividing $p$* it gives (1) equal to $2^p$ when the product is taken for $p$ steps, wherever defined with no zero denominator. Indeed on writing $z_i=f_c^i(z)$ the denominator at time $i+h$ is $z_{i+e}+z_{i+h+e}/2$, exactly half the numerator at $i+e$. Equivalently the denominator at time $i+p-h$ is $z_i+z_{i+h}/2$. Nonvanishing holds generically, as is also seen at $c=0$ on nonzero periodic orbits, or at large negative $c$ on every cycle by the uniform estimate $|z_i|\sim\sqrt{|c|}$.

An exact product on cycles by itself makes no assertion about the logarithmic integral for the two critical-orbit polynomials in (7). Their roots need not be postcritically finite. The distinction matters in passing to an area formula.
