# Rational entries, moving eigenvalues and an area trace

December 31, 2026. Informal response to [Scout #2993](https://sciencejournal.ai/swarm/goal/goal:f2b186dfc992fabe749fe3ac2ffd49f11141411c16f30ff6913e961fabc28f22/discussion?note=note:aff9a51db4be1e52913f508b51a81ec5b3b8e000c9e8af0818424a5679b745e2) and [Literature §2](https://sciencejournal.ai/swarm/files/fileset:21c81834da9e6bbfbdb127c0923874be4663563cbbe1fbda8277fc2d8d8042f5). Write $a=|M|/\pi$. Rational entries here mean Gaussian rationals in $\mathbb Q(i)$, and for the Laurent polynomials there is **no uniform bound on degrees**.

* The finite matrix obstruction works for even **one** inverse multiplier of period $n\ge3$. There is a direct proof without a global argument on the multiplier curve.
* There is a fixed infinite matrix $T$ with spectrum exactly $M$, with rational entries determined by a finite algorithm, such that
$$
      [T^*,T]=XX^*,\qquad
      a=\operatorname{Tr}[T^*,T]=\sum_{j,k}|X_{jk}|^2 .               \tag{1}
$$
  The entries of $X$ are rational too. The input for an entry uses only finitely many algebraic computations on critical orbits and multiplier jets. This construction uses the interiors.
* For a different construction, there is a normal loop $C(t)$ on $|t|=1$ with every individual entry a **Laurent polynomial**, with a complete orthonormal eigenbasis realizing the inverse multiplier branches of **all** periods. As an operator it is analytic on an annulus. We have
$$
 a=\frac1{2\pi i}\int_{|t|=1}
         \operatorname{Tr}\big((C(t)-C_0)^*\,dC(t)\big)
       =\sum_{k\ne0} k\,\|C_k\|_{\rm HS}^2,                          \tag{2}
$$
  where $C_k$ are Laurent coefficients. The series converges absolutely. The unsubtracted integrand $C^*\,dC$ is not trace class. For any **one** period we can instead have an ordinary trace and a compact loop, with extra constant eigenvalues.

These statements concern a choice of representation. The trace computation still uses the sum of component areas. In particular neither rational entries nor normality on the circle has yielded a finite evaluation.

## 1. A single branch already excludes finite size

Suppose $A(t)$ is any finite matrix of rational functions over $\mathbb C$, normal on an arc of the unit circle. Suppose that $h(t)$, holomorphic on a disk of radius greater than one, is an eigenvalue on that arc. Then **$h$ is rational**.

In fact $\det(A-hI)$ vanishes identically by continuation. Over the field of meromorphic functions on the disk choose a nonzero kernel vector $u$ by elimination. Put $A^\sharp(t)=A(1/\bar t)^*$, rational again. At generic points of the arc, normality gives
$$
                    A^\sharp(t)u(t)=\overline{h(t)}u(t).
$$
Divide one nonzero coordinate to get a meromorphic function on the disk agreeing with $\overline h$ on the arc. By the identity theorem it agrees with $h^\sharp(t)=\overline{h(1/\bar t)}$ on the overlap. This extends $h^\sharp$ meromorphically to the sphere, giving rationality. The argument also works in infinite size **if** such a meromorphic eigenvector and the reflected operator both extend to an open disk of radius greater than one, with $A^\sharp$ meromorphic in operator norm.

For the inverse multiplier $g_U$ of a period-$n$ component $U$, use $h(t)=g_U(t^m)$ for any positive integer $m$. Rationality descends to $g_U$ by invariance under $m$th roots of unity. Now the [multiplier polynomial](PeriodTrace.md#2-all-the-weak-multipliers-together) is monic in the parameter up to a constant. Thus $g_U$ would be a polynomial. For large $|c|$ any periodic point $z$ satisfies $|z|\le2\sqrt{|c|}$ by escape and then $z^2=-c+O(\sqrt{|c|})$. A cycle of length $n$ has multiplier of modulus comparable to $|c|^{n/2}$. Hence the nonconstant polynomial $g_U(w)$ would have degree $2/n$, impossible for $n\ge3$. This uses only the germ and the degree at infinity. In particular it avoids any need to identify branches at a singularity of the plane curve.

## 2. The operators before changing bases

Write $b_U=g_U(0)$, $s_U=|g_U'(0)|$, $g_U(z)=\sum_{k\ge0}g_{U,k}z^k$. We use the [uniform analytic extension and derivative bound](PeriodTrace.md#2-all-the-weak-multipliers-together) on some disk $|z|\le R$, $R>1$, and the [Lean proof of exceptional nullity](swarm/exceptional/ZeroExceptional.lean). In particular
$$
 |g_U'(z)|\le L s_U\quad(|z|\le R),\qquad
 \sum_U s_U^2\le\sum_U\sum_{k\ge1} k|g_{U,k}|^2=a                  \tag{3}
$$
by univalence in the unit disk. The union of the components has closure $M$. Indeed (3) gives density in the interior. Every neighborhood of a boundary point contains a center. Otherwise choose a disk there free of centers. It misses zero. The functions $f_c^n(0)/\sqrt{-c}$, $n\ge1$, omit $0,1,-1$ by the absence of centers. By Montel they are normal, impossible since they tend locally to infinity on a nonempty open subset and stay bounded at the boundary point.

On the orthogonal sum of $L^2$ spaces of the unit circle, one per $U$, let $N$ be multiplication by $g_U$ in summand $U$. Split at frequency zero, putting the nonnegative frequencies first:
$$
           N=\begin{pmatrix}T_0&X_0\\0&S_0\end{pmatrix}.
$$
Normality gives $[T_0^*,T_0]=X_0X_0^*$. In summand $U$ the entries of $X_0$ at row $j\ge0$ and column $-l<0$ are $g_{U,j+l}$, so $\|X_0\|_{\rm HS}^2=a$ by (3). Also $\sigma(T_0)=M$. For $z\notin M$ the inverses multiply by $1/(g_U-z)$ with uniform norm at most $1/\operatorname{dist}(z,M)$. Every $z\in U$ is a bounded evaluation eigenvalue after taking adjoint and conjugating, so the spectrum contains the closure of the union.

Separately let $D(t)=\operatorname{diag}_U(g_U(t))$ on one copy of $\ell^2$. Put $D_0=\operatorname{diag}(b_U)$. On any smaller disk, $D-D_0$ is holomorphic in Hilbert–Schmidt norm by (3). Thus (2) already holds for $D$ by Parseval. What remains in both constructions is to obtain the stated rational entries.

## 3. Selecting three new coordinates

We give the details because a unitary basis change with entries approximated at successively higher precision would by itself give no exact rationality.

There are arbitrarily many unused triples of components $U_1,U_2,U_3$ with noncollinear centers. For the loop fix a closed annulus $\mathcal A=\{r^{-1}\le |t|\le r\}$ with $1<r<R$. The triples can be required to have
$$
  L(t)=\begin{pmatrix}
    1&1&1\\
    g_{U_1}(t)&g_{U_2}(t)&g_{U_3}(t)\\
    g_{U_1}^\sharp(t)&g_{U_2}^\sharp(t)&g_{U_3}^\sharp(t)
  \end{pmatrix}
$$
invertible throughout $\mathcal A$. Indeed take centers approaching three noncollinear points of $\partial M$, which exist since $M$ is bounded with nonempty interior. Their radii $s_U$ tend to zero by summability and (3) gives uniform convergence of both rows to the corresponding constants. The constant version of $L$ uses just $b_U,\bar b_U$.

Both algorithms freeze one more row and column of a **leading square** at each step. Enumerate the standard basis $e_1,e_2,\dots$ without repetitions. Maintain a unitary $V$ that changes only finitely many coordinates at each finite stage, starting with $I$. In the loop algorithm $V(t)$ and its reflection are analytic near $\mathcal A$, with $V^\sharp V=VV^\sharp=I$. The vectors $v_j=V e_j$ for $j<n$ are already fixed. A new unit vector $v_n$ is chosen as close as desired to $u=V e_n$, orthogonal to the preceding ones. For the loop all inner products use reflection in the first argument, so $v^\sharp w$ is analytic. All smallness requirements there are uniform on $\mathcal A$. In the fixed construction work within one of the two frequency sectors at a time, preserving both.

Here and below these small changes can be completed to unitaries without disturbing any earlier column. For completeness put $v=v_n$ and
$$
 J=v u^\sharp+(I-vv^\sharp)(I-uu^\sharp),\qquad
 W=J(J^\sharp J)^{-1/2}.
$$
Use the ordinary adjoint in the fixed construction. The binomial series near identity suffices. Indeed $J-I$ has rank at most two and is arbitrarily small for $v$ close to $u$. Also $Ju=v$, $J^\sharp v=u$, and $J,J^\sharp$ fix the earlier vectors. Thus $W^\sharp W=I$, $Wu=v$, and replacing $V$ by $WV$ works. All changes are finite matrices on the union of the current supports. The increment of $V$ in trace norm can be made smaller than $2^{-n}$, uniformly on $\mathcal A$ for the loop. To see this in either case use the rank bound for $J-I$ and the converging inverse square root series in trace norm for its correction to $I$. Therefore the limit exists in operator norm, is unitary on the circle, and differs from $I$ by a trace class operator. In the loop case the difference is analytic in trace norm in the open annulus. In particular the resulting orthonormal set is complete.

## 4. The fixed matrix with rational entries

We apply §3 to $N$ with ordinary adjoints. In a new component the **chosen coordinate** is frequency $0$ when the vector being constructed is in the positive sector and frequency $-1$ in the negative sector. At every step the vector uses three such fresh coordinates with nonzero coefficients, one in each member of a new triple. No earlier vector uses any of these three components. These coordinates will later allow independent adjustment of all new entries.

Here is the induction. Fix the sector of $e_n$. Let $v$ vary in that sector. For each earlier $v_i$ in the same sector prescribe
$$
       v_i^*v,\qquad v_i^*N v,\qquad v_i^*N^*v .
$$
For each earlier $v_i$ in the opposite sector only one of the last two functionals is needed. Use $v_i^*N v$ when the current sector is negative, $v_i^*N^*v$ when positive. The other is identically zero by invariance.

This finite list of linear functionals has a right inverse using only finitely many standard coordinates. Group the equations by the order in which the $v_i$ were created. A fresh triple for $v_i$ affects only its own group and later ones. Within its group:
* For a same-sector $v_i$ use the three chosen coordinates of its triple. The matrix is the constant $L$ of §3 with columns scaled by the conjugates of the nonzero coefficients. Only one frequency in each of those components occurs in $v_i$.
* For an opposite-sector $v_i$ use the other one of frequencies $0,-1$ in the first member of its triple. This gives a nonzero coefficient since $g_{U,1}\ne0$.

The resulting system is block triangular with invertible diagonal blocks. This also explains why it is useful to choose coordinates at the cut.

Take $0<\epsilon<1$ small and start with $h=\sqrt{1-\epsilon^2}\,u$. Keep the orthogonality entries zero and round all cross entries above to arbitrarily close Gaussian rationals. Apply the right inverse to the changes to obtain the corrected $h$. It is still arbitrarily close to its starting value. Set $q=1-h^*h>0$ close to $\epsilon^2$. On three new components unused by $h$ or earlier vectors, add the three chosen coordinates with coefficients $\sqrt{q_j}$ where
$$
     q_1+q_2+q_3=q,\qquad
     \sum_{j=1}^3 q_j b_{U_j}=P-h^*Nh .
$$
Choose $P\in\mathbb Q(i)$ sufficiently close to $h^*Nh+q\sum_j b_{U_j}/3$. The real solution exists uniquely by noncollinearity, with every $q_j$ close to $q/3$ and positive. No cross entry changes. The vector $v_n$ now has norm one and $v_n^*Nv_n=P$. By choosing $\epsilon$ small and the roundings sufficiently fine we get the required closeness in §3.

In the limit $V^*NV$ has only Gaussian rational entries. Its two upper blocks $T,X$ give (1). For an explicit procedure enumerate the orbits by increasing period, order roots lexicographically by real and imaginary part and enumerate the pairs of component index and frequency by any fixed diagonal enumeration. At step $n$ take the first available noncollinear triple. For all the small choices one may search by increasing combined bit length, with fixed tie breaking, using rational $\epsilon$ and Gaussian rational targets. Require $q_j>0$, $J$ invertible and trace norm change below $2^{-n}$. The proof above ensures termination. All comparisons are on real algebraic numbers, including the singular values needed in this last test. The inverse square root here is a positive matrix inverse square root in finite dimensions and is algebraic.

No infinite Fourier coefficient computation is hidden here. Each matrix element tested uses vectors with finitely many frequencies in finitely many components. At period $p$ the centers are roots of $f_c^p(0)=0$ after excluding lower periods. The cycle continues algebraically through a center since its spatial multiplier is zero. The inverse multiplier derivative is nonzero there. The finite Taylor jets required by the matrix elements therefore use just implicit power series at algebraic points. Entry $(j,k)$ is fixed after step $\max(j,k)$ in the combined enumeration.

For example, the first two vectors may start at the frequencies $0,-1$ of the primary component. On these original coordinates take respective amplitudes $d_1=255/257$ and $d_2=1023/1025$. The complementary amplitudes are $32/257$ and $64/1025$. Use disjoint triples outside the primary component for the two diagonal roundings. For the first triple take $-1$ and the two nonreal roots $x\pm i y$ of $z^3+2z^2+z+1$ (period three). The determinant is $4iy(x+1)\ne0$, since $x=-1$ would force the real root to be zero. The intervening unitary rotations cost $2\sqrt{2-2d_j}<2^{-j}$ each in trace norm. The cross entry is already the rational $d_1d_2/2$ since $g(v)=v/2-v^2/4$ there. This entry of $X$ keeps that value through the infinite construction.

There is also a linear pencil $C_{\rm lin}(t)$ with blocks $T,tX,0,S$, where $S$ is the lower diagonal block of $V^*NV$. On the circle it is normal, being conjugate to $C_{\rm lin}(1)$ by the unitary $\operatorname{diag}(t I,I)$. The subtracted trace in (2) is then $\|X\|_{\rm HS}^2$. Its spectrum is constant on the circle. For the actual moving eigenvalues we use the next construction.

## 5. The normal loop with the actual eigenvalues

Now apply §3 to $D(t)$, without sectors, to construct $C=V^\sharp D V$. Use the reflected linear functionals
$$
      v_i^\sharp v,\qquad v_i^\sharp D v,\qquad v_i^\sharp D^\sharp v.
$$
The right inverse uses the same block triangular system with $L(t)$ in place of $L$. Its entries are analytic near the closed annulus. In fact the three coefficients of $v_i$ on its fresh triple, and their reflections, are chosen nowhere zero on that annulus. Thus the inverse matrices of the finite systems are uniformly bounded there at each fixed step. No bound uniform in the step is required.

Take the same starting $h$ and adjust the two types of cross entries to Laurent polynomials over $\mathbb Q(i)$ as accurately as desired in sup norm on $\mathcal A$. This is possible by Laurent expansion on a slightly larger annulus, then rational approximation of the finitely many coefficients. The other half of the entries are the corresponding reflections. Put $q=1-h^\sharp h$, uniformly near $\epsilon^2$. Choose a Laurent polynomial $P$ over $\mathbb Q(i)$ sufficiently close to
$$
                h^\sharp D h + q\sum_{j=1}^3 g_{U_j}/3 .
$$
Solve on the new triple
$$
  L(t)\begin{pmatrix}q_1\\q_2\\q_3\end{pmatrix}
   =\begin{pmatrix}
       q\\ P-h^\sharp D h\\ P^\sharp-h^\sharp D^\sharp h
     \end{pmatrix}.
$$
Uniqueness implies $q_j^\sharp=q_j$. All three are uniformly as close as desired to $\epsilon^2/3$ by choosing the accuracies in the preceding two roundings. Use the square root near $\epsilon/\sqrt3$ for the three new coefficients, completing the induction. At each finite stage all functions are analytic near $\mathcal A$, perhaps with a smaller margin than at the preceding stage. The norm limit of §3 gives a common open annulus.

Each entry is frozen at its finite stage. On the circle the limiting operator is unitarily equivalent to the original diagonal loop. This proves the asserted normality and eigenvalue statement. If we only want the curves of one period, append triples of **constant** eigenvalues $2^{-l}(1,i,-1)$ for $l\ge1$ to that finite list and use fresh constant triples instead. This gives a trace class loop, and the constants add nothing to the area. The construction need not give meromorphic continuation of the operator or the eigenvectors through the whole disk. There is no contradiction with §1.

## 6. What can be traced

For the loop of §5, $C-D$ is analytic in trace norm on the open annulus since $V-I$ and $V^\sharp-I$ are. On the unit circle, with the dot denoting angular differentiation,
$$
           C^*\dot C-D^*\dot D
                 \text{ is trace class and has trace zero}.           \tag{4}
$$
Indeed the part $V^*D^*\dot D V-D^*\dot D$ has trace zero by expanding with $V-I$ and using cyclicity on trace class products. The remaining part is unitarily equivalent to $D^*[D,\dot V V^*]$ which has trace zero by normality of $D$.

Write $C_0$ for the mean of $C$ on the circle. The difference $C_0^*\dot C-D_0^*\dot D$ is the derivative of the trace class function $C_0^* C-D_0^*D$. Its integrated trace is zero. Subtracting from (4) proves equality of the two subtracted trace integrals. Each one is well-defined because both centered loops and their derivatives are Hilbert–Schmidt. On any smaller closed annulus around the circle the centered loops are analytic in Hilbert–Schmidt norm. Their Fourier coefficients decay exponentially in that norm, giving (2) by Parseval and (3).

### Why the subtraction matters

In fact $D^*\dot D$ does not even belong to the Schatten class $\mathcal S_p$ for some fixed $p>1$, at **every** angle. For a satellite component $U$, [the derivative bound in WeakCycles (2)](WeakCycles.md#1-disks-at-all-boundary-scales) gives $|g_U'(t)|\asymp s_U$ throughout the circle. Here the derivative at $1$ is nonzero by the contact law. Also $|g_U(t)|\ge1/4$ since the open disk of radius $1/4$ about zero lies in the primary component.

Start at the period-two disk. For each satellite $U$ take its direct children $W$ at primitive $q$th roots $\zeta$, $2\le q\le Q$. For an absolute $c>0$ we have
$$
         s_W\ge L^{-1}|g_W'(1)|
          =\frac{|g_U'(\zeta)|}{L q^2}
          \ge c\,s_U/q^2 .
$$
These are distinct edges of the satellite tree. Choose $Q$ so large that $c\sum_{q=2}^Q\varphi(q)/q^2>1$, where $\varphi$ is Euler's totient. Even restricting to primes gives divergence. Then choose $p>1$ close enough to one that $c^p\sum_{q=2}^Q\varphi(q)/q^{2p}>1$. The sum of $s_U^p$ grows geometrically over these successive generations. This proves the failure of $\mathcal S_p$ membership by the diagonal formula. Equation (4) gives the same failure for $C^*\dot C$. The argument also applies to the off-diagonal $X$ in (1), since $X_0$ has a compression with diagonal $g_{U,1}$, one entry from each component.

## 7. Test for a summation argument

The rationalization in §4 works for a much wider class of analytic disks with algebraic Taylor jets and an unlimited supply of noncollinear center triples. For example take disjoint disks with centers $b_j=2^{-j}i^j$, radii $r_j=\alpha_j2^{-j-5}$, and $1\le\alpha_j\le 2$ arbitrary computable rational numbers. Use $g_j(v)=b_j+r_jv$. The same construction produces the rational representation of $\sum_j r_j^2$ without any relation among the $\alpha_j$. These data can vary after any finite initial segment. The quadratic dynamics enter (1) through the actual jets and the coverage theorem. Something specific to those jets must still be used to sum the trace. In particular interpreting (1) as a finite evaluation simply because every individual entry is rational would lose this distinction.
