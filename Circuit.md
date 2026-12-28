# One coefficient at a fixed probability

Informal argument for review, 28 December 2026. Use the formal series $S_A$ from [Stopped](Stopped.md) (1) and write $s_{j,f}=[x^jy^f]S_A$. Write $a=|M|/\pi$, $P_0(w)=w$, $P_{n+1}=P_n^2+w$. Here is a direct reduction to a single coefficient of a two-variable series, with no lifted set, radial quadrature or varying probability. All entries of the input matrix are rational. Section 3 gives the endpoint formula. Its shortest versions use [boundary nullity](swarm/exceptional/ZeroExceptional.lean) to pass from disk area to angular samples. Section 4 removes that assumption. Sections 5 and 6 give a version with just three edge weights.

## 1. Putting uniform disk area on one circle

Take $d\to\infty$ through integers, say $d=n$, and write
$$
 h_d(z)=\frac{\sum_{l\le d,\ l\ {\rm odd},\,l>0}
             (1-(z^l+z^{-l})/2)/l^2}{2\sum_{l\le d,\ l\ {\rm odd},\,l>0}1/l^2},
 \qquad X_d=1-h_d.
$$
Then $0\le h_d\le1$ on the circle, $X_d$ has nonnegative Laurent coefficients summing to one, and $h_d(e^{i\theta})\to|\theta|/\pi$ uniformly on $[-\pi,\pi]$ by the absolutely convergent Fourier series of the triangle wave. For $\sqrt{1-t}=1-\sum_{j\ge1}\nu_j t^j$, $\nu_j$ are positive rationals summing to one. Put
$$
 F_d(z)=2\left(1-\sum_{j=1}^d\nu_j X_d(z)^j\right),\qquad
 C_d(z)=z^{d^2+5}F_d(z),\qquad B_d=z^{-4}C_d .
$$
On the unit circle $0\le F_d\le2$ and $F_d(e^{i\theta})\to2\sqrt{|\theta|/\pi}$ uniformly. Hence the laws of $C_d$ tend weakly to uniform probability on the disk of radius two. Indeed the joint law of $(e^{i\theta},e^{i(d^2+5)\theta})$ tends to independent Haar angles by testing monomials. The squared radius tends to the uniform law on $[0,4]$. Both $B_d,C_d$ are polynomials with rational coefficients of absolute sum at most four.

## 2. A triangular graph

Orient all edges forward in a topological order. An edge of weight $b$ contributes $bz$. Use the sum of path products from source to sink for each two-terminal graph. Series composition identifies sink with source and multiplies the polynomials. Parallel composition identifies sources and sinks and adds.

Write $B_d=\sum_{j=1}^{2d^2+1} b_j z^j$. Use a source and a chain with one vertex at each distance $0,\ldots,2d^2$ from the sink. Distance zero means the sink. Each nonfinal vertex points to the next lower distance with weight one. Connect the source to distance $j-1$ with weight $b_j$.

For every $n\ge0$ use a graph with polynomial
$$
 Q_n(z)=z^{-2}P_n(C_d(z)),\qquad
 Q_0=z^2 B_d,\qquad Q_{n+1}=z^2(Q_n^2+B_d).
$$
Implement $z^2$ by a common unit edge at the start and another at the end. Each stage has two disjoint copies of the previous stage in series, in parallel with a new $B_d$. The adjacency matrix $K$, with source as row index, is strictly upper triangular, and $(I-zK)^{-1}$ contains the exact sum of path products between any pair of vertices. Its size is $N\asymp 2^n d^2$. All absolute row and column sums are at most eight. Indeed exposed ends of a $Q$ have just one edge. At an interior split the outgoing sum is at most $1+4$, and at the join the incoming sum is at most $1+1+4$. At the series midpoint there is one edge on either side. Inside a ladder the incoming sum is at most $1+4$. Therefore $A=K/8$ is a contraction.

At $|z|=1$ and $C_d(z)\in M$ all full $Q_i$ have modulus at most two. A path sum from any vertex to any later one is bounded by $C 4^{n+1}$. To see this, the ladder gives at most four for every partial transfer. A source-to-vertex or vertex-to-sink partial transfer at the new stage is a partial transfer of one constituent multiplied by at most one full copy, or a whole transfer at a terminal. For an interior-to-interior sum, the endpoints are either in the same constituent, in parallel arms without a path, or separated across a series midpoint. The latter case needs two partial transfers. The common terminal edges cost one. Thus
$$
 \|(I-zK)^{-1}\|_F^2\le C N^6\qquad(C_d(z)\in M).
$$
If $C_d(z)$ stays in a compact subset outside $M$, the full entry has modulus at least $\exp(c\,2^n)$ for large $n$ by uniform escape.

## 3. A fixed endpoint

Use $d=n\to\infty$, the $N$ of §2 and $x=64/65,\ y=1/65$. Then $Q_\zeta$ of [Stopped](Stopped.md) (3) equals $(I-\zeta K)/\sqrt{65}$. Write $t=65N^8$. For the Bernoulli rule of that note I obtain
$$
 \boxed{\displaystyle
     a=4\lim\left(1-\frac{s_{64N^8,N^8}}{\binom{65N^8}{N^8}}\right).
 }                                                                     \tag{1}
$$
Indeed for $k=N^7$ or $k=t$ and any $s>0$, (3) there gives
$$
 \mathbb E\exp(-sT/k)=\int_{\mathbb T}
 \frac{dm_{\mathbb T}(\zeta)}
 {\det(I+65(e^{s/k}-1)R(\zeta)^*R(\zeta))},\qquad R(z)=(I-zK)^{-1}.
$$
The integrand tends uniformly to one on $C_d^{-1}M$ by §2. On the preimage of any compact subset of the exterior it tends uniformly to zero, since $\log N=O(n+\log d)$ and $d=n$. The intervening area can be made arbitrarily small by §1 and the result `MandelbrotArea.Periods.Exact.boundary_null` linked above. Consequently the expectation tends to $a/4$. The bounds
$
 e^{-s}\Pr(T\le k)\le\mathbb E e^{-sT/k}\le\Pr(T\le k)+e^{-s}
$
give $\Pr(T\le k)\to a/4$ at both times by taking $s$ first small for the upper bound and then large for the lower bound.

We condition on exactly $f=t/65$ failures in $t$ free trials, continuing the tosses past any stopping. On the first $k=N^7=o(t)$ steps this changes the law by $o(1)$ in total variation. Here are details. With $M_j$ the maximum binomial mass in $j$ trials of failure probability $y$, we have
$
 M_j\asymp j^{-1/2},\qquad 1\le M_j/M_{j+1}\le1+C/j .
$
Indeed a mode is $\lfloor(j+1)y\rfloor$. In a window of radius $\lfloor\sqrt j\rfloor$ the consecutive ratios are $1+O(j^{-1/2})$, proving the upper bound on $M_j$ by summing. Chebyshev gives the lower bound. Convolution with one trial cannot increase the maximum, and at an old mode keeps at least $(1-C/j)M_j$ by the adjacent ratio. Now the conditional density on the first $k$ trials and the independent decision variables is bounded by $M_{t-k}/M_t=1+o(1)$ since $f$ is a mode. Its expectation is one, proving the assertion.

For the intermediate event $N^7<T\le t$, the conditional chance of observing $f$ given $T=i$ is at most $C/\sqrt t$ for each such $i$. Through $3t/4$ use the independent binomial remainder. For later $i$ write the terminal failure number as $N+b$. Values with $b<f/4$ need an exponentially unlikely tail event, and $N+b>f$ cannot contribute. In the rest, $a'=i-N-2b$ and $b$ are both bounded below by positive constants times $t$. The mass function of $b$ given $i$ is a positive mixture, up to normalization, of
$$
                 \frac{U^{a'}V^b}{a'!b!^2},\qquad U,V\ge0,
$$
by the Gaussian formula of [Stopped](Stopped.md). The product of the two neighboring weights at $b\pm j$ divided by the central square is
$$
 \frac{a'!^2}{(a'-2j)!(a'+2j)!}
       \left(\frac{b!^2}{(b-j)!(b+j)!}\right)^2\ge c_*>0
                 \quad(1\le j\le\sqrt t).
$$
The estimate follows by multiplying consecutive ratios, or Stirling. Thus the sum over the full range dominates the central weight by a factor comparable to $\sqrt t$, including when that weight vanishes. This passes through the mixture. Convolution with the independent remaining binomial keeps the bound, proving the claim. Hence after endpoint conditioning the intermediate event still has probability $o(1)$. In the conditional law the survival probability is exactly the coefficient ratio in (1). This proves (1). The argument applies also with $A=K/2$, $x=4/5$ and $t=5N^8$ when $\|K\|\le2$, since $3/4-2/5>0$.

## 4. A coupling that includes the boundary

In this section use $d=64^n$. Formula (1) then needs no assumption on $\partial M$. We have
$$
 \sup_\theta |F_d(e^{i\theta})-2\sqrt{|\theta|/\pi}|\le C/\sqrt d.
$$
Indeed the omitted Fourier tail and the normalization error in $h_d$ cost $O(1/d)$. The square root is Hölder of exponent $1/2$. The binomial tail is $O(1/\sqrt d)$ by $\nu_j=\binom{2j}j/(4^j(2j-1))$ and the central binomial bound.

To couple with an exact disk sample, take a uniform angle $\theta'$ in the same one of the $d^2+5$ equal consecutive cells as $\theta$, resampling it independently inside that cell. Then $\theta'$ is independent of the fast phase $z^{d^2+5}$ with $z=e^{i\theta}$. Cells may be taken in $[-\pi,\pi)$. Thus
$$
       w=2\sqrt{|\theta'|/\pi}\,z^{d^2+5}
$$
is uniform in the radius-two disk and $|w-C_d(z)|=O(1/\sqrt d)$. When $w\in M$, comparing the critical recursions gives $|P_l(w)-P_l(C_d(z))|\le C'5^l/\sqrt d$ through $l=n$. This follows by induction since the difference of squares costs at most a factor five while the error is at most one, and $5^n/\sqrt d\to0$. Hence the full transfers are bounded by three. The partial transfer argument gives $\|R\|_F^2\le C N^2 81^n\le C N^6$ since $N\asymp 8192^n$. When $\operatorname{dist}(w,M)\ge\delta>0$, uniform escape applies for all sufficiently large $n$. Letting $\delta$ decrease to zero proves the same Laplace limit by continuity of disk measure from above. The rest of §3 is unchanged.

## 5. A fixed finite graph recursion

Fix $b=3$. Write
$$
 H(w)=\frac1{\sqrt2}\begin{pmatrix}1&w\\1&-w\end{pmatrix},\quad
 v=(1,1)^\mathsf T/\sqrt2 .
$$
Initialize $U_0=V_0=z$, $L_0^+=z$, $L_0^-=-z$. With $\delta_j=1$ for even $j$ and $1/2$ for odd $j$, use
$$
 \begin{aligned}
 U_{j+1}&=\delta_j z^2(U_j+L_j^+V_j),&
 V_{j+1}&=\delta_j z^2(U_j+L_j^-V_j),\\
 L_{j+1}^+&=(L_j^+)^b,&
 L_{j+1}^-&=L_j^-(L_j^+)^{b-1}.
 \end{aligned}                                                     \tag{A}
$$
Use $J=2n+1$, $B=U_J$ and $C=z^4B$. On the unit circle this gives
$$
 C(z)=2z^{4n+7}
 \left(H(z^{b^{J-1}})\cdots H(z^b)H(z)v\right)_1 .                \tag{B}
$$
Indeed $L_j^\pm=\pm z^{b^j}$. The norm of the pair $(U_j,V_j)$ is $\sqrt2$ at even stages and two at odd stages, since the unnormalized Hadamard step multiplies norm by $\sqrt2\delta_j$. The common phase shifts are $z^{2J+1}$ before multiplying by $z^4$. Section 6 below proves that $C$ tends in law to uniform probability on the radius-two disk.

All products in (A) are series compositions of disjoint graph copies, all sums parallel compositions. In the first two formulas put $\delta_j z$ at the common entrance and $z$ at the common exit. For the outer operation take the two-terminal context $F_0(X)=z^2X$ and update
$$
 F_{l+1}(X)=z^2\big(F_l(X)^2+X\big).
$$
Instantiate each occurrence of $X$ in $F_n$ with a fresh copy of $U_J$. Thus $F_n(B)=z^{-2}P_n(C)$ exactly. The construction can use two inner steps for every outer step and one extra inner step at the end. One register is a graph context, with the final substitution always the same. In particular, replacing $X$ by a different value at each outer iteration would change the critical recursion.

All exposed ends of each constituent have just one edge in the relevant direction and each edge has magnitude at most one. Internal splits have two outgoing edges and one incoming edge. Joins have the opposite counts. Series midpoints have one on each side. Hence $\|K\|_\infty,\|K\|_1\le2$ for the triangular adjacency matrix. The structure also permits the same alphabet on every level. With $b=3$ the inner edge count $e_j$ satisfies
$$
 e_0=1,\qquad e_{j+1}=2+2e_j+3^j,\qquad e_j=3^j+2^{j+1}-2 .
$$
The full graph has $(2^{n+1}-1)(e_J+2)$ edges. Thus the vertex count $N$ is comparable to $18^n$ since the graph is connected with outdegree at most two.

Every partial transfer within the inner graph is bounded by four on the unit circle. Indeed the claim for $L_j^\pm$ is immediate. In a new parallel block an internal pair of endpoints can use at most one arm unless both terminals are included. In the latter case the sum across the entire split-to-join block has modulus bounded by $2/\delta_j$, which can be four under the stated normalization. More precisely, at odd $j$ its bound is $2\sqrt2$, at even $j$ it is two, and the adjacent common edges cost at most one. Thus the uniform bound **four** always suffices. Partial paths across a series midpoint in an inner arm use one monomial chain, costing at most one, and one smaller graph. Induction gives the same bound four for every pair.

For the outer recursion, whenever $|P_l(C)|\le 3$ through $n$, the maximum absolute source-to-vertex or vertex-to-sink sum at level $l$ is at most $C_0 3^l$. Split or join terminals inside the common unit edges cause no extra factor, and crossing from one arm of the series term into another costs at most one full child. The arbitrary-pair bound is $C_1 9^l$ by splitting across a series midpoint at most once before reducing to endpoint sums. This gives $\|(I-zK)^{-1}\|_F^2\le C N^6$ with room to spare. Uniform escape on compact exterior sets follows from the complete terminal entry. Thus §3 applies to this sampler verbatim, including the fixed endpoint with $A=K/8$. One may instead take $A=K/2$ and $p=4/5$ to obtain
$$
 a=4\lim\left(1-\frac{s_{4N^8,N^8}}{\binom{5N^8}{N^8}}\right).
$$
In that case change the time to $5N^8$ and the determinant prefactor to five. The later-time estimate still has $i-N-2b\ge(3/4-2/5)t-N$.

## 6. Elementary disk law for fixed base, arbitrary unit start and a drifting carrier

For every fixed integer $b\ge3$, unit vector $v\in\mathbb C^2$, integer sequence $m_J$ satisfying $\log(2+|m_J|)=o(J)$, and Haar $z$, put
$$
 (u_J,v_J)^\mathsf T
  =z^{m_J}H(z^{b^{J-1}})\cdots H(z^b)H(z)v .
$$
Then $u_J$ converges weakly to uniform probability on the unit disk. In particular a linear phase exponent from ordinary graph edges is harmless. The argument works more generally if the number of initial steps required to reduce $|m_J|$ to bounded size by division by $b$ leaves a diverging number of steps.

Fix nonnegative integers $p,q$ with $k=p+q>0$. For a column $w=(u,v)^\mathsf T$ introduce the binary form
$$
 F_{p,q}(w;X,Y)=(uX+vY)^p(-\bar v X+\bar uY)^q.
$$
The second column $(-\bar v,\bar u)^\mathsf T$ transforms under a unitary $M$ by $(\det M)^{-1}M$, by direct multiplication. Hence $F_{p,q}$ transforms by
$$
 \rho(M)f(X,Y)=(\det M)^{-q}f\big((X,Y)M\big).
$$
This action is unitary on the degree-$k$ forms in the Gaussian norm $\|f\|^2=\mathbb E|f(G_1,G_2)|^2$ for independent standard complex Gaussians, or equivalently by the symmetric tensor inner product. Write $R=\rho(H(1))$. In the basis $X^{k-j}Y^j$ the diagonal phase action has weights $j-q$, and $\rho(H(z))=R\,\operatorname{diag}(z^{j-q})$.

For vector-valued trigonometric polynomials define
$$
 (\mathcal T f)(w)=\frac1b\sum_{z^b=w}\rho(H(z))f(z).
$$
Starting with $f(z)=z^{m_J(p-q)}F_{p,q}(v)$, the expectation of the terminal binary form is the circle mean of $\mathcal T^J f$ by conditioning on successive powers of $z$. Jensen gives $\|\mathcal T\|_{L^2\to L^2}\le1$. A Fourier coefficient at exponent $s$ and component $j$ survives only when $b\mid s+j-q$, then moves to frequency $(s+j-q)/b$ before the fixed mixing $R$. If the initial frequencies have modulus at most $L$, after $l$ steps they have modulus at most $L/b^l+k/(b-1)$. Thus after $o(J)$ steps the input lies in a fixed finite-dimensional invariant space, for instance the forms supported on $|s|\le k+1$, with bounded norm.

I claim the restriction there has no eigenvalue of modulus one. If $\mathcal T f=\gamma f$ with $|\gamma|=1$ and $f\ne0$, equality in Jensen forces
$$
 \rho(H(z))f(z)=\gamma f(z^b)
$$
everywhere. If $s_{\min},s_{\max}$ are the extreme frequencies of $f$, the transition bounds force
$$
 s_{\min}\ge-q/(b-1),\qquad s_{\max}\le p/(b-1).
$$
Take any nonzero Fourier coefficient $v_s$ of $f$. In the identity after applying $R^{-1}$, the component $j$ on the left is multiplied by $z^{j-q}$. Consequently $v_s$ is supported on just one residue class of $j\bmod b$. On the other hand the coefficient at exponent $bs$ shows that $R^{-1}v_s$ is supported on the interval
$$
 bs+q-s_{\max}\le j\le bs+q-s_{\min},
$$
of width at most $k/(b-1)$. If its actual endpoints are $a,c$, the associated form is divisible by $Y^a X^{k-c}$. Applying $R$ shows that $v_s$ vanishes at $Y/X=1,-1$ with total multiplicity at least $k-(c-a)\ge k(b-2)/(b-1)$.

The residue restriction implies invariance up to scalar under $Y\mapsto e^{2\pi i/b}Y$. For odd $b$ the two orbits of $1,-1$ are disjoint, giving at least $bk(b-2)/(b-1)>k$ roots with multiplicity. For even $b\ge4$ they coincide and the greater of the two multiplicities occurs $b$ times, giving at least $bk(b-2)/(2(b-1))>k$. Both contradict degree $k$. This proves the claim. The powers of the fixed finite-dimensional restriction therefore tend to zero. It follows that the mean of every $F_{p,q}$ tends to zero when $k>0$.

Finally the coefficient of $X^pY^q$ in that form at a unit column is
$$
 \sum_{a=0}^{\min(p,q)}(-1)^a\binom pa\binom qa
 u^{p-a}\bar u^{q-a}(1-|u|^2)^a .
$$
The coefficient of $u^p\bar u^q$ after expansion is $\binom{p+q}{p}>0$, and every other term has lower total degree. This polynomial also has zero mean for uniform disk probability. For $p\ne q$ use rotation invariance. For $p=q>0$ the radial beta integrals give $(p+1)^{-1}\sum_a(-1)^a\binom pa=0$. Induction proves convergence of every mixed moment to the uniform disk moments. Polynomial approximation on the compact disk proves the law. No external result on dyadic or ternary products is used.

The ternary version of the disk law is related to the dyadic Rudin–Shapiro distribution theorem of [Rodgers](https://arxiv.org/abs/1606.01637). The elementary proof above uses $b\ge3$ essentially.

## 7. A shorter clock

For a variant retaining boundary nullity, take any integers $L=L_n\to\infty$ with $\log L=o(2^n)$. Put $R_0=\max(2,\lceil\log_2 L\rceil)$. Use §5 with **any odd** $J=J_n\to\infty$ such that $3^J=o(R_0)$, for example the largest odd integer at most $(\log_3 R_0)/2$ once this is positive. Use the same $n$ outer steps. The phase exponent in (B) is now $2J+5$. Section 6 still gives the disk law. Take any topological order and replace the adjacency entries by
$$
 K'_{ij}=(1-1/R_0)^{j-i}K_{ij}\qquad(j>i),\qquad A=K'/2 .
$$
This changes the rational weights but preserves the norm bound. Then
$$
 \boxed{\displaystyle
 a=4\lim\left(1-\frac{s_{4NL,NL}}{\binom{5NL}{NL}}\right).}       \tag{2}
$$
In particular the ratio of the time to the graph size can tend to infinity arbitrarily slowly.

Here are the uniform bounds needed for this change. In the unmodified graph, when $C(z)\in M$, a partial transfer from $i$ to $j$ has modulus at most $C_0(1+j-i)^2$. Indeed in an endpoint-to-interior transfer each full outer child traversed contributes a factor at most two, apart from a bounded initial factor from the inner graph. These full children occur in strictly decreasing outer levels along the recursive decomposition, one per level at most. If the largest such level is $l$, at least $2^l$ edges of a directed path occur between the endpoints, by the series arm, so $2^{l+1}\le2(j-i)$. This argument also works from the interior to an endpoint. If both endpoints are interior, descend until they are separated across a series midpoint or reduce to the preceding cases. Across a midpoint multiply the two partial bounds. A complete parallel block between the common edges has the full transfer modulus since those edges have modulus one.

All paths from $i$ to $j$ now acquire the same factor $(1-1/R_0)^{j-i}$. Thus $\|(I-zK')^{-1}\|_F^2\le C N R_0^5=o(N\sqrt L)$ on the good set. Outside, the complete transfer loses a factor at most $\exp(O(N/R_0))$ in the lower bound. Since $N\asymp 2^n3^J$, we have $N/R_0=o(2^n)$. The escape estimate survives. The proof in §3 therefore works at $k=\lfloor N\sqrt L\rfloor$ and $t=5NL$, establishing (2).

For exact finite checks see [check_circuit.py](check_circuit.py). The remaining question is whether the fixed recursion can be used to **evaluate** the endpoint limit. Neither the disk law nor the Bernoulli identity supplies such a summation.
