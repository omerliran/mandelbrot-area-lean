# Which angle couplings survive a change of the external angle?

Informal proof for review, December 31, 2026. The sign coding of [Phase §1](Phase.md) depends on the external parameter angle. We classify the joint probability laws on any finite number of circle coordinates that are unchanged by **every** simultaneous change of this code. We also determine the bounded operators on two labels with that invariance. In particular a fixed pairing cannot select the first harmonic of the odd angular velocity, even on the actual quadratic family. The [finite checks](check_recoding.py) cover the matrix gap on small Walsh blocks, the binary transformation, a branching pattern and the explicit third harmonic contribution. The problem of evaluating the area remains open.

## 1. Setup and classification

Use turns $x\in[0,1)$ with uniform law, $T x=2x\bmod1$, binary digits $b_j(x)$ starting at $j=1$ and signs $s_j=(-1)^{b_j}$. Define $R_p$ by
$$
 s_j(R_p x)=\operatorname{sgn}\sin(2\pi\,2^{j-1}x-\pi p)
            =s_j(x) h_p(T^j x),\qquad
 h_p(y)=1-2\mathbf1_{[0,p)}(y),\qquad 0\le p\le1.                  \tag{1}
$$
Endpoints of cuts can be ignored throughout. Thus $R_0=I$, $R_1 x=1-x$ almost everywhere and $T R_p=R_p T$. All $R_p$ preserve the uniform law. Indeed, conditional on the tail beyond any finite block, the new signs are obtained by a triangular bijection of the block starting with its last sign. They do not all have inverses.

Call a probability on $(x_1,\ldots,x_k)$ admissible here if its one-coordinate laws are uniform and the same joint law results after applying $R_p$ in all coordinates. Requiring this for almost every $p$ suffices, since integrals of cylinder tests are continuous in $p$ by (1) and the marginal condition. Even if a common output law is specified only for almost every $p$, it has to be the input law by $p=0$.

**The result.** Record all equalities
$$
                       T^i x_a=T^j x_b,\qquad i,j\ge0.             \tag{2}
$$
If almost surely there is no such equality between distinct labels, the law is product measure. In general every admissible law is a mixture of the following laws, uniquely with the weights of the respective patterns of (2).

1. Group labels whose forward paths eventually meet. In each class follow the paths until they have all joined into a single tail. Sample this common tail uniformly and independently in each class.
2. Work backwards on the finite paths. At a vertex with one specified predecessor choose either inverse branch by a fair bit. At a vertex with two distinct specified predecessors assign them the two different branches in random order by a fair bit. Use mutually independent bits, independent of the common tails.

For instance the only possibilities needed for two labels are the product, a lag $y=T^i x$ or its reverse, and two paths meeting for the first time after specified positive numbers of steps on the two sides. Equality is the lag zero. For more labels the first assertion does not assume independence of any proper subfamily.

## 2. The odd subspace

Use the complex space $H=L^2([0,1))$ and let $H_0$ mean zero. The functions $s_1(x)g(Tx)$ with $g\in H$ form the odd subspace, where odd means a sign change under $x\mapsto x+1/2$. The mean-zero space is an orthogonal sum of its copies
$$
              H_0=\bigoplus_{i\ge0} J_i H,\qquad
            J_i g(x)=s_{i+1}(x)g(T^{i+1}x).                         \tag{3}
$$
This follows by grouping Walsh characters $\chi_A=\prod_{j\in A}s_j$ by their least index. It is also the decomposition by the exact power of two in a nonzero Fourier frequency. In every copy the composition isometry $U_p f=f\circ R_p$ is given by the **same** operator
$$
                V_p g(y)=h_p(y)g(R_p y),\qquad U_p J_i=J_i V_p.
$$

Here and below bounded operators between $L^2$ spaces that are preserved as pairings by simultaneous recoding intertwine both the isometries and their adjoints. For clarity, this follows first for a dense set of $p$ for which the recoding is invertible modulo zero. Take $(2^q-1)p$ integral. The last cut of a length $N>q$ block divides the circle into $2^N$ equal intervals. The cut $q$ steps earlier lies on its endpoints. Thus even counting every other earlier cut separately, a fraction at least $2^{-q}$ of the intervals are unsplit. Each unsplit interval is a complete sign cylinder modulo null sets by equality of the measures. The limsup of these intervals has positive measure and the code determines a point there up to a null set by shrinking lengths. Almost every point has a forward iterate in the limsup by ergodicity of $T$. Its code determines that tail, and (1) then lifts back uniquely. This gives a measurable inverse, for example by testing for infinitely many complete interval cylinders on each tail of the code.

The composition operators are strongly continuous in $p$ by testing cylinders. For the adjoints we only need weak continuity, which follows by duality. Thus all the intertwining identities extend by weak limits.

## 3. A repeated squaring on the Walsh matrix

We show that a bounded operator $B:H\longrightarrow H^{\otimes r}$ intertwining all $V_p$ with $V_p^{\otimes r}$ and likewise their adjoints satisfies
$$
             B\ \text{is scalar if }r=1,\qquad
             B=0\ \text{if }r\ge2.                                 \tag{4}
$$
This includes arbitrary bounded operators for the first assertion. The second is useful even for singular probability measures on many labels.

Let $G=V_{1/2}V_1$, $V=V_{1/8}$ and write $M_{AB}=\langle\chi_A,V\chi_B\rangle$, real in the Walsh basis, including the empty set. Write $M^{[q]}$ for the matrix of **entrywise** powers. For $q\ge2$ the row sums and column sums of absolute values are at most one since $V$ is an isometry, so these matrices are contractions by the Schur test. We claim, in the weak operator sense for $q=1,2,4,\ldots$,
$$
           \lim_{m=2^k\to\infty}(G^m)^* M^{[q]}G^m=M^{[2q]}.        \tag{5}
$$
In binary digits $R_{1/2}$ uses the sum modulo two of a digit, its successor and one. The final reflection in $Q=R_1\circ R_{1/2}$ removes the last one. This order gives $U_{1/2}U_1$ on functions. After $m=2^k$ iterations of $Q$ the sum uses only the digit and the digit $m$ steps later by the binomial identity in characteristic two. From the action on $J_0$,
$$
             G^m\chi_A(y)=s_m(y)\chi_A(y)\chi_A(T^m y).
$$
In particular it is a single Walsh character with sign $+1$. The $(A,B)$ entry on the left of (5) is therefore
$$
 \left(\int f(y)f(T^m y)\,dy\right)^q,\qquad
              f(y)=\chi_A(y)h_{1/8}(y)\chi_B(R_{1/8}y).
$$
This is exactly $M_{AB}^{2q}$ for all sufficiently large $m$, by independence since $f$ depends on finitely many bits. Uniform boundedness proves (5), and the same argument works for every fixed tensor power of both sides. It follows inductively from the intertwining identities that
$$
                      B M^{[q]}=(M^{[q]})^{\otimes r} B.            \tag{6}
$$

There is a gap in the possible entries. The two entries $(\varnothing,\varnothing)$ and $(\{1\},\{1\})$ equal $3/4$. Every other entry has absolute value at most $5/8$. To see this write $C=A\mathbin{\triangle}B$ and $h=h_{1/8}$. Then
$$
           M_{AB}=\int \chi_C(y) h(y)\prod_{j\in B}h(T^j y)\,dy .
$$
Averaging over the first bit leaves a function supported on $b_2=b_3=0$ if $1\in C$, so the entry costs at most $1/4$. Otherwise the average kills precisely those inputs with $b_2=b_3=0$. If $B\subseteq\{1\}$, the remaining $h(Ty)$ when present is one on the surviving inputs. A nonconstant Walsh character integrates over this complement to a number of modulus at most $1/4$. This proves the assertion there.

Now let $d=\max B\ge2$. Independently average over bit $d+3$, which occurs in the last $h$ and in none of the other $h$ factors. If $d+3\in C$ the entry costs at most $1/4$. Otherwise this kills all inputs with $b_{d+1}=b_{d+2}=0$. The union of the two killed events has probability at least $1/4+1/4-1/8=3/8$, as required.

Let $P$ be the orthogonal projection onto the span of $1,s_1$. A second Schur test gives, for $q\ge2$,
$$
        \left\|(4/3)^q M^{[q]}-P\right\|
          \le \frac{16}9(5/6)^{q-2}.                              \tag{7}
$$
Indeed keep two powers in the row and column sums and bound the rest by the gap. Multiply (6) by $(4/3)^q$ and pass to these powers of two. For $r\ge2$ we get $B P=0$, since the right hand side has the additional decay $(3/4)^{(r-1)q}$. For $r=1$ we get $B P=P B$. Now $V_1$ acts on $1,s_1$ by $-1,+1$ respectively, so $B1$ is a multiple of $1$ in this case. In both cases apply the identities to $V_p 1=h_p$, whose linear span is dense, proving (4).

## 4. Disjoint forward paths

First take two labels $x,y$. The joint pairing on their mean-zero spaces is bounded by Cauchy-Schwarz. Every block in (3) intertwines $V_p$ with itself and likewise the adjoints. By (4) there are scalars $c_{ij}$ such that
$$
  \mathbb E\,\overline{J_i g(x)}\,J_j f(y)
                  =c_{ij}\int_0^1\bar g f.                         \tag{8}
$$
Thus on $H_0$ the complete algebra of bounded operators commuting with all the recodings and their adjoints is the algebra of arbitrary bounded matrices on the index $i$, tensored with the identity on $H$. The converse follows immediately from (3).

For the joint law take $g=f$ equal in turn to the indicators of all length $n$ cylinders, and sum (8). The left side is the product of the two leading signs averaged on the event of agreement of the next $n$ bits, with the probability of this event included. Letting $n$ grow gives
$$
 c_{ij}=2\,\Pr(T^i x=T^j y)-\Pr(T^{i+1}x=T^{j+1}y).
$$
So disjoint paths imply independence.

For $k\ge3$ suppose all paths are disjoint almost surely. Inductively the first $k-1$ coordinates have product law. The pairing of a function of the last label with a function of the others is therefore a bounded operator between the corresponding uniform $L^2$ spaces. On the last label restrict to $J_i H$ and on the others project onto a tensor product of $k-1$ such spaces. This block vanishes by (4) with $r=k-1$. All mixed terms with some constant factor are already given by induction. Tensor products of cylinder functions determine the law, which is therefore product measure.

## 5. Paths that meet

Almost surely no label is eventually periodic by the marginal condition. Thus the patterns of (2) are countable in number. For each pair that meets, all equalities are the forward translates of one first meeting, since two different offsets would force eventual periodicity. Each pattern event is preserved in both directions modulo zero for each $p$. For invertible $R_p$ this follows by commutation with $T$. It also follows directly for any fixed $p$, since each equality event maps into itself and the probability law is preserved. Countably many such events suffice.

Condition on any pattern with positive probability. The law is still invariant, with bounded marginal densities relative to the uniform law, so these marginals remain uniform. One proof is to use $Q^{m}$ with $m=2^l$. For each nonconstant Walsh character its pullback is the product of that character with its translate by $m$ bits. This tends weakly to zero by cylinder approximation, so the invariant density has all nonconstant coefficients zero.

In each class take a common tail after the final meeting. These tails still have uniform marginals. They have disjoint forward paths, so have product law by §4. It remains to show that the backward choices have the asserted law. This requires more than a count of preimages.

Write $\nu$ for the law with independent fair choices described in §1. It has the specified pattern almost surely. Indeed different classes have independent uniform tails, a change of offset would require eventual periodicity, and the prescribed distinct branches prevent earlier meetings at the given offset. Every path has uniform marginal. At each vertex $v$ with specified predecessors, choose one of these predecessors once and for all to describe its branch by a sign $\epsilon_v$. The other branch, if present, has the opposite sign. Under recoding the common tails are recoded and
$$
                \epsilon_v\ \longmapsto\ \epsilon_v h_p(y_v)
$$
where $y_v$ is the original point at vertex $v$. Since $y_v$ uses only the common tail and signs strictly closer to that tail, this is a triangular bijection of the finite choices for each initial set of tails. Hence $\nu$ is invariant.

The actual conditional law is dominated by $2^L\nu$, where $L$ is the number of such bits, since its common tails have product law. Its density $d$ is fixed in $L^2(\nu)$ by composition with each recoding. Indeed the adjoint of that isometry fixes $d$ by invariance, so pairing with $d$ gives equality in the norm estimate, hence $d$ itself is fixed.

First $d$ depends only on the finite signs. To check this, test against a character in those signs times a nonconstant Walsh character in the common tails. Under $Q^m$, $m=2^l$ large, a sign $\epsilon_v$ from a predecessor $h$ steps before the common tail acquires as extra factor the sign at index $m+1-h$ in that tail. A factor $s_j$ from a tail acquires $s_{m+j}$ in the same tail. The latter extra factors have indices strictly greater than $m$ and cannot cancel against the former. The transformed character therefore tends weakly to zero, which proves the assertion.

Finally, for each initial sign assignment fix tails for which invariance of $d$ holds simultaneously at every rational $p$ and all the $y_v$ are distinct in $(0,1)$. This is possible by the preceding description of the pattern and the finiteness of the assignments. As $p$ increases, each sign in the transformed assignment flips once, at its own $y_v$. Rational parameters immediately on the two sides of any one of these values show that $d$ takes equal values on the two resulting assignments.

To conclude, order the signs so that $y_v$ depends only on the tails and earlier signs. Inductively suppose $d$ ignores all signs earlier than $\epsilon_v$. Fix those earlier signs, so that $y_v$ is fixed. The signs from $v$ onwards immediately before this flip are obtained by
$$
                \epsilon'_u=\epsilon_u(-1)^{\mathbf1_{\{y_u<y_v\}}}.
$$
On these remaining signs this is a triangular bijection. Hence all assignments of them occur, and $d$ ignores $\epsilon_v$ as well. This proves $d=1$ and completes the classification.

## 6. The first harmonic in the quadratic family

Write $dm=dA/\pi$, $a=m(M)$, and use the normalized dynamical exterior inverse for $c\in M$,
$$
     \psi_c(w)=w+\sum_{n\ge1,\ n\ \mathrm{odd}} b_n(c)w^{-n}.
$$
These are dynamical coefficients, distinct from the coefficients of the parameter exterior map. The identity $\psi_c(w)^2+c=\psi_c(w^2)$ gives
$$
                  b_1=-c/2,\qquad b_3=-c/4-c^2/8.
$$
In particular the area contribution of just the first harmonic of the velocity is
$$
                     \int_M |b_1'(c)|^2\,dm=a/4.                    \tag{9}
$$
For interior $c$ let $v_c(x)=\sum b_n'(c)e^{-2\pi i n x}$. This is an $L^2$ function by the area theorem $\sum n|b_n|^2\le1$ and Cauchy estimates on compact interior disks. Its norm is square integrable in the parameter as well. Indeed $b_n$ is a polynomial of degree at most $(n+1)/2$ by the recurrence. With $d\omega$ harmonic probability measure at infinity for $M$,
$$
      \int_M |b_n'|^2\,dm\le (\deg b_n)\int |b_n|^2\,d\omega .
$$
For this bound integrate on the interior of a parameter equipotential by Green's formula. For $b_n(\Psi(w))=\sum_{j\le\deg b_n}u_j w^j$ the answer there is $\sum_j j|u_j|^2 R^{2j}$ at radius $R>1$. Bound this above by degree times the unsigned circle mean and send $R$ to one. Summing gives $\int_M\sum |b_n'|^2\,dm\le1$. The [joint nullity proof](swarm/exceptional/ZeroExceptional.lean) allows restriction to attracting parameters in these integrals.

For **every** admissible joint pairing, the odd subspace formula (8) gives
$$
           \mathbb E\,\overline{v_c(x)}\,v_c(y)
             =c_{00}\sum_{n\ \mathrm{odd}} |b_n'(c)|^2.             \tag{10}
$$
It gives the same scalar on any two individual equal odd frequencies, regardless of their signs. Thus no fixed linear combination of these pairings can project onto a single odd frequency. Even the weakened request to produce $|b_1'|^2$ pointwise using (10) fails on the actual family. A constant multiple of the squared norm cannot equal $1/4$ throughout a neighborhood of zero, since its circle mean increases strictly from the center by the nonzero linear term of $b'_3$ and Parseval. With the coefficient on the first harmonic set to one, the extra integrated mass is at least
$$
    \int_{|z|<1} |b_3'(g(z))g'(z)|^2\,dm(z)
                         =\frac{85}{4096},
             \qquad g(z)=z/2-z^2/4 ,
$$
using only the main component. This number bounds the unwanted terms in (10), not the error in any proposed numerical value of $a$.

An angle-dependent pairing or an observable that changes with the parameter is outside this obstruction. Also (10) does not preclude a scalar identity after integration using additional information about the other harmonics. The result is a restriction on transferring the same angular law through the changing partitions in (1).
