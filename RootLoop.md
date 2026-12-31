# One permutation of the multiplier roots and the diagonal term

31 December 2026. Informal. We use $dm=dA/\pi$, $f_c(z)=z^2+c$, $a=m(M)$ and $a_p=m(H_p)$, where $H_p$ is the locus of attracting cycles of least period $p$. For one $n$ we give a positive quadratic rule for
$$
                         A_n=\sum_{p\mid n} a_p .
$$
The data are the parameter roots at **one multiplier target**, with a permutation from a loop around zero. The rule works with just their real coordinates, or just their imaginary coordinates. The permutation matters. The second version of the rule uses squares of differences and a diagonal term measured by a logarithmic divergence in an ordinary return integral.

First form the polynomial
$$
    P_n(c,v)=\prod_{p\mid n}\ \prod_{C:\,\mathrm{per}(C)=p}
                          (v-\mu_C^{n/p}),                         \tag{1}
$$
counting each cycle once with its least-period multiplier $\mu_C$. Its coefficients are rational polynomials by symmetry and integrality over $\mathbb Q[c]$, taking cycles at generic $c$. Start the parameter roots at $v=1/2$, where they are simple. Write $S$ for their permutation by continuing counterclockwise once around $|v|=1/2$. On vectors use $(Sx)_j=x_{S(j)}$. Let $C_j$ be the continuation of the $j$th root to $v=1$ along the radius, **retaining both entries at a collision**, and let $B_j$ be the derivative there with respect to $v$. We will use $S^n=1$ and
$$
    \Pi_k=\frac1n\sum_{h=0}^{n-1} e^{-2\pi ikh/n}S^h,
                       \qquad 0\le k<n .
$$
These are orthogonal projections. All finite quantities in (2) are real algebraic numbers for the given permutation. There is no divisor-by-divisor matching in the rule.

With ordinary Euclidean squared norm (a sum, not a mean), put
$$
 \begin{aligned}
   L_n(C)&=\sum_{0<k<n}\frac kn\|\Pi_k C\|^2,\\
   L_n^{\mathbb R}(X)&=4\sum_{0<k<n/2}\frac kn\|\Pi_k X\|^2,\\
   K_n(C)&=\sum_{h=1}^{n-1}\frac{\|C-S^h C\|^2}
                                      {4n^2\sin^2(\pi h/n)},\\
   D_n&=\|B\|^2 .
 \end{aligned}                                                       \tag{2}
$$
For some absolute $b<1$ and $C_0<\infty$, each of $L_n(C)$, $L_n^{\mathbb R}(\Re C)$, $L_n^{\mathbb R}(\Im C)$ and $K_n(C)+D_n$ differs from $A_n$ by at most
$$
                         C_0\sum_{p\mid n}a_p b^{n/p}.               \tag{3}
$$
Thus each gives $a$ along factorials or along the least common multiples of the first $N$ integers by the [joint exceptional theorem](swarm/exceptional/ZeroExceptional.lean). For fixed $p$, $n/p$ tends to infinity once the period is present. Dominated convergence uses $\sum a_p=a$. A filter below also gets error $O(b^P)$ for $A_M$ from a single list of length parameter $n=MP$, for any prime $P$ coprime to $M$. This bound concerns *only* the included periods.

The same rules with one copy per **point** instead of one per cycle approximate $T_n=\sum_{p\mid n}p a_p$, at cost (3) with $p a_p$ replacing $a_p$. To specify $S$ here it suffices to use $p$ identical copies of the permutation on the corresponding roots. The averages over $X<n\le2X$ then tend to $a$ by [QuarterTurn §1](QuarterTurn.md).

## 1. Why the frequency itself supplies the weight

Let $U$ have exact period $p\mid n$, put $q=n/p$ and write $g=g_U=\sum_{l\ge0} g_l v^l$ for its inverse multiplier chart, $s_U=|g_1|$. We use [UniformContacts](UniformContacts.md), in particular $|g_l|\le C s_U R^{-l}$ for $l>0$ with a common $R>1$, and $s_U^2\le m(U)$. The parameter roots from $U$ are $g(\zeta v^{1/q})$ with $\zeta^q=1$. These account for all roots on $0<|v|<1$ since the cycle attracts and is unique. They are simple by the multiplier chart. The leading coefficient in $c$ is independent of $v$, by the growth of all periodic points as $|c|\to\infty$. The chart extension gives analytic germs along the final radius to one. On this block $S$ moves $\zeta$ to $e^{2\pi i/q}\zeta$, $C_\zeta=g(\zeta)$ and $B_\zeta=\zeta g'(\zeta)/q$.

Only $k=pr$ for $0\le r<q$ contribute on this block. Write
$$
        u_r=\sum_{l\equiv r\bmod q}g_l,\qquad
        v_r=\sum_{l\equiv r\bmod q}l g_l .
$$
Then $\|\Pi_{pr} C\|^2=q|u_r|^2$ on it. The first rule contributes $\sum_{0<r<q}r|u_r|^2$, which differs from $\sum_{l\ge1}l|g_l|^2=m(U)$ by $O(s_U^2 b^q)$ by the common geometric bound. For the real rule the block sum becomes
$$
                 \sum_{0<r<q/2}r|u_r+\overline{u_{q-r}}|^2 .
$$
The additional terms start beyond $q/2$, and the estimate is the same upon enlarging $b<1$. For the imaginary rule replace the plus by a minus. In all cases the constant mode is dropped.

For the last rule the elementary identity
$$
  \sum_{h=1}^{n-1}\frac{\sin^2(\pi hk/n)}{\sin^2(\pi h/n)}=k(n-k)
$$
follows by squaring a geometric sum and summing over all $n$th roots including one, then subtracting $k^2$. Thus $K_n$ uses multiplier $(k/n)(1-k/n)$ instead of $k/n$. On the block the last rule is exactly
$$
        \sum_{0<r<q}r(1-r/q)|u_r|^2+
                    \frac1q\sum_{0\le r<q}|v_r|^2 .
$$
Upon dropping the coefficients of degree at least $q$, we have $v_r=r u_r$, so the missing quadratic term is restored exactly. The omitted terms cost $O(s_U^2 b^q)$ again. This proves (3). The point multiplicity version follows by copying the blocks. Its error averaged over a band tends to zero since the accumulated error there for each $p$ divided by $X$ is bounded by $C a_p$ and tends to zero for fixed $p$.

Equivalently, $K_n+D_n$ on the block is the square grid average
$$
       \frac1{q^2}\sum_{\zeta^q=\eta^q=1}
                 \left|\frac{g(\zeta)-g(\eta)}{\zeta-\eta}\right|^2 ,
                                                                    \tag{4}
$$
with diagonal interpreted by differentiation. This follows by expanding the divided difference in monomials, or by combining equal shifts in (2). The diagonal by itself costs at most $C s_U^2/q$ and may be omitted for convergence, with a loss in the error bound. In contrast the first rule needs no diagonal even for exponential accuracy.

## 2. A single permutation filter

For $n=MP$ as above apply the matrix
$$
                  F=1-\frac1P\sum_{j=0}^{P-1} S^{Mj}
$$
to both $C$ and $B$ before using (2). This is an orthogonal projection with real rational entries. It discards precisely $k$ divisible by $P$. On each block with $P\mid p$ everything disappears. Otherwise $p\mid M$ and $q$ is divisible by $P$. Now the filter erases the constant and only positive degrees divisible by $P$. All the positive degrees erased are at least $P$. In the first rule the error is $O(s_U^2 b^P)$, since
$$
      \sum_{\substack{0<r<q\\P\mid r}}r|u_r|^2
               \le C s_U^2\sum_{r\ge P} r R^{-2r}.
$$
In the real and imaginary rules both $r,q-r$ in a discarded pair are positive multiples of $P$, giving the same bound. In $K_n$ use the smaller multiplier, and in the derivative term use $\sum_{P\mid r}|v_r|^2/q$, including $r=0$ where $v_0$ only uses positive multiples of $q$. This proves the claim by summing. With $M$ an arbitrary common multiple, any unwanted smaller periods can also be discarded by selecting the corresponding cycle lengths of $S$.

For example $p=1$ has $g(v)=v/2-v^2/4$. For $q\ge3$, the first rule gives $3/8$, the chord rule $3/8-1/(2q)$ and the derivative term $1/(2q)$. The two single-coordinate rules each give $3/8$ when $q\ge5$. For $p=2$ use $g(v)=-1+v/4$. The first rule gives $1/16$ for $q\ge2$, with $1/(16q)$ of this coming from the diagonal in the last rule.

## 3. A single noisy return

Let $k$ be a smooth nonnegative function of integral one for $dm$, supported on the unit disk, and put $k_h(w)=h^{-2}k(w/h)$. For a continuous weight $\rho$ define
$$
     Q(c,z)=f_c^n(z)-z,\qquad
     Z_{n,h}(\rho)=\int_{|c|\le4}\int_{\mathbb C}
                 \rho(c,z) k_h(Q(c,z))\,dm(z)dm(c).
$$
All supports for $0<h\le1$ have $|z|\le4$ by escape. The first fact is
$$
              \lim_{h\downarrow0}\lim_{N\to\infty}
                       \frac1N\sum_{n=1}^N Z_{n,h}(1)=a .           \tag{5}
$$
This differs from the [independent noise at every step](Noise.md). For fixed $h$, bounded convergence on the product disk and the joint theorem give the inside limit
$$
   \sum_{p\ge1}\int_{H_p}\frac1p\sum_{j=1}^p
                     \int_{K_c} k_h(y_j(c)-z)\,dm(z)\,dm(c)
$$
for $y_j$ the attracting cycle. Indeed outside $M$ the set $K_c$ is null, and at an attracting parameter almost every point of $K_c$ is in the finite attracting basin. Each inner integral is at most one and tends to one since $y_j$ has an open neighborhood in $K_c$. This proves (5).

For fixed $n$, denote by $\mathcal S_n$ the points with $Q=Q_c=Q_z=0$, using subscripts for partial derivatives. We claim
$$
         \lim_{h\downarrow0}\frac{Z_{n,h}(\rho)}{2\log(1/h)}
                  =\sum_{(c,z)\in\mathcal S_n}
                            \frac{\rho(c,z)}{|Q_{cz}(c,z)|^2}.       \tag{6}
$$
For smooth $\rho$ the remainder before division is $O_{n,\rho,k}(1)$.

Indeed a point with $Q=Q_z=0$ has some least period $p$ dividing $n$ with multiplier $\zeta$ satisfying $\zeta^q=1$, $q=n/p$. If $\zeta=1$, [full-period parabolic regularity](MandelbrotArea/ParabolicRegular.lean) gives $\partial_c f_c^p(z)\ne0$. Repetition multiplies this by $q$, so the point is regular for $Q$. Otherwise the point is on a locally analytic branch of $p$-periodic points, since $\zeta\ne1$. The parameter is $g_U(\zeta)$ for exactly one parent $U$ by the [multiplier sheet result](MultiplierSheets.md). Now $Q_c=0$ by the geometric sum, and $Q_{zz}=0$ since the $n$-step germ is tangent to the identity and commutes with the $p$-step germ of derivative $\zeta\ne1$. Differentiation of $Q_z$ along the periodic point therefore gives
$$
        Q_{cz}=q/(\zeta g'_U(\zeta)).
$$
Thus the singularities are precisely the satellite contacts above, with the $p$ phases included.

For the local coordinates subtract the analytic periodic point from $z$ to get $y$. Then $Q=y V(c,y)$ with $V_c(c,0)=Q_{cz}(c,z)$ at the singular point. The variables $(x,y)=(V,y)$ are regular there, with inverse squared Jacobian factor $|Q_{cz}|^{-2}$. In any fixed small bidisk $|x|,|y|<r$ the integral of $k_h(xy)$ is $2\log(1/h)+O_r(1)$. Indeed for $h/r<|x|<r$ the $y$ integral is exactly $|x|^{-2}$ and the remaining part is bounded. Multiplication by $|x|+|y|$ makes this integral bounded by symmetry. A smooth test therefore contributes just its value times the displayed factor to the leading coefficient. The regular part of the zero fiber costs $O(1)$ in regular charts by compactness. Continuous weights follow by uniform approximation.

## 4. The diagonal is the contact coefficient with explicit weights

At a singularity as in §3 let $r>1$ be the order of $\zeta$, so $r\mid q$. Use any smooth weights taking the following values on the finite set $\mathcal S_n$,
$$
      \rho_0(c,z)=\frac{1+r^{-2}}p,\qquad
      \rho_1(c,z)=1+r^{-1}.
$$
They can for instance be interpolated by polynomials. Then
$$
            \boxed{\displaystyle
              \lim_{h\downarrow0}\frac{Z_{n,h}(\rho_0)}{2\log(1/h)}
                            =D_n .}                                \tag{7}
$$
For $\rho_1$ the answer is the derivative term in the marked version.

Indeed at this contact the two parameter branches in (1) are the parent and its direct satellite $V$ of period $pr$. The exact [contact relation](UniformContacts.md) gives
$$
            B_{\rm parent}=\zeta g'_U(\zeta)/q,\qquad
            B_{\rm child}=g'_V(1)/(q/r)=-B_{\rm parent}/r .
$$
Other roots at target one, the primitive parabolic entries, have derivative zero by parabolic regularity (the parameter derivative of the periodic equation is nonzero there). Every nonzero term is therefore counted once with its partner. For the marked rule the multiplicities are $p$ and $pr$. Use $|Q_{cz}|^{-2}=|B_{\rm parent}|^2$ in (6) and count the $p$ singularities.

For (7) one can also dispense with the phase and period information altogether. At each **distinct double root** $c$ of $P_n(\cdot,1)$ one has
$$
     |B_{\rm parent}|^2+|B_{\rm child}|^2
        =4\left|\frac{(P_n)_{cv}}{(P_n)_{cc}}\right|^2
                        +2\left|\frac{(P_n)_{vv}}{(P_n)_{cc}}\right|.
$$
Indeed the sum and product of the two derivatives are $-2(P_n)_{cv}/(P_n)_{cc}$ and $(P_n)_{vv}/(P_n)_{cc}$ by the local quadratic part. The derivatives point in opposite directions. The double roots are exactly the contacts by the uniqueness of the parabolic cycle and its two adjoining components.

In particular even the log coefficient for unit weight is comparable to the marked diagonal term, with factors between $2/3$ and one. For prime $n$ that coefficient is exactly $1/(2n)$, coming only from the fixed points. It is positive at every $n>1$, so reversal of the two limits in (5) fails. Nevertheless
$$
   \frac1N\sum_{n\le N}\lim_{h\downarrow0}
        \frac{Z_{n,h}(1)}{2\log(1/h)}
     \le \frac CN\sum_{p\le N}p a_p (1+\log(N/p))\longrightarrow0 .
$$
This uses the $C s_U^2/q$ bound in §1 and dominated convergence in $p$. Thus evaluating the singularity alone would miss the area even if all the satellite speeds were available.

For example, the unmarked $D_n$ tends to zero along **every** sequence $n\to\infty$. In contrast $K_n$ tends to $a$ on factorials and to $3/8$ along primes. For the latter the period-$n$ blocks are fixed by $S$ so make no contribution. The distinction remains even after the diagonal has been explicitly removed.
