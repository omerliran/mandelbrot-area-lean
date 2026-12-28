# A finite set of vectors for the inverse at the fixed point

Informal argument for review, 28 December 2026. Keep the notation of [Chains](Chains.md). On an arbitrarily long open interval use the signs $b_{2k-1}=b_{2k}=(-1)^{k-1}s_k$ from that construction with the ordinary infinite word, $b_0=1$. The normalized chain and its quadratic image are
$$
 (T_\eta\psi)_j=e^{-\eta}\psi_{j+1}+e^{\eta}\psi_{j-1}
              +i(b_{j-1}-b_j)\psi_j/\sqrt2,\qquad
 Q_\eta=T_\eta^2-I .
$$
The bias convention here transposes the balanced hopping of [Chains](Chains.md) so that the inverse decays to the right. Here $p(\sqrt2 T_\eta)=Q_\eta-Q_\eta^2$. We obtain an explicit forward inverse of $Q_\eta$ using 24 vectors in dimension four over the reals. Row and column signs can in fact be dropped, leaving only four choices at each index. This permits exact tests of long singular-value sums and of their displacement weights.

The main formulas are (5), a closed value for the first singular-value statistic, and (7), the displacement statistic that would give the area if evaluated. A positive distribution in §7 gives the same limit with exponentially small tails. The [power calculation](GaussianPowers.md) sums an order-sensitive observable. [Exact checks](check_cells.py) cover the finite group, frequencies, sign of the bias, the two inverse identities away from the ends, Taylor coefficients and the polynomial identities in that calculation.

Write $J(P)$ for the sum of squared moduli of all roots of $P$, counted with multiplicity. For $z=E^2/2-1$ and $c=z-z^2$, summing over $z$ and $1-z$ gives
$$
  \frac12\sum_{\xi=z,1-z} (|\xi|^4-|\xi|^2)=|c|^2-\Re c.
$$
Also $p(E)-c$ has two $E$ preimages per $\xi$. The sum of the real parts of the roots of $P_m-\tau$ is independent of $\tau$ when $m\ge1$. Thus with the transpose of the coupled chain of [Chains](Chains.md), $Q_{\eta,\rm coupled}=(\widehat L_s^2/2-I)^\mathsf T$, $s=2N\eta$,
$$
 \sum_{\xi\in\operatorname{eig}(Q_{\eta,\rm coupled})}
     (|\xi|^4-|\xi|^2)=4J(P_m-2\cosh s)-4\Re\sum_{P_m(c)=2\cosh s}c .   \tag{1}
$$
We need only this one inverse energy, and all lifted roots satisfy $|\xi|\ge1/2$ when the target is bigger than two, since $|\xi|<1/2$ gives an attracting fixed point.

## 1. Green entries from a finite group

Let $\delta=i\sqrt2$, $u=e^{i\pi/4}$, $U=\operatorname{diag}(u,u^{-1})$, $r_j=ib_j/\sqrt2$, $R$ the standard rotation and
$$
 A_\pm=U R(\mp\pi/4),\qquad
 G=\begin{pmatrix}u/\sqrt2&i/\sqrt2\\1&i u\end{pmatrix},
 \qquad F_j=A_{b_1}\cdots A_{b_j},\quad F_0=I .
$$
Write $w_j=F_{j-1}G^{-1}e_1$ in complex dimension two. These are 24 possible vectors of norm $\sqrt2$. In fact $A_\pm$ in unit quaternion coordinates have all four entries $\pm1/2$. They generate the binary tetrahedral group consisting of all 16 such units and $\{\pm1,\pm\mathbf i,\pm\mathbf j,\pm\mathbf k\}$. This follows by multiplication since $A_- A_+^{-1}$ is a pure quaternion unit and conjugation by $A_+$ cycles its three coordinate lines, while $A_+^3=-I$.

Write $\mathcal R_\eta$ for the strictly upper triangular rightward kernel inverse to $T_\eta-I$ on the whole line. More precisely if a source at $k$ is solved with all values at and to the right of $k$ set to zero, the entry for $j<k$ is
$$
 (\mathcal R_\eta)_{jk}=e^{-\eta(k-j)} D_{jk},\qquad
 D_{jk}=\det G\,\det(w_j,w_k).
$$
To verify it put $C_r=\left(\begin{smallmatrix}1&r\\0&1\end{smallmatrix}\right)$, $T=\left(\begin{smallmatrix}1&-1\\1&0\end{smallmatrix}\right)$. At zero bias the desired coefficient is the (1,1) entry of the product from $j+1$ through $k-1$ in increasing order of $C_{r_l-r_{l-1}} T$. Each matrix equals $C_{-r_{l-1}} G A_{b_l}G^{-1} C_{r_l}$ by multiplication. The row $e_1^\mathsf{T} C_{-r_j} G A_{b_j}^{-1}$ is $e_2^\mathsf{T} G$, so the two outer factors give exactly the determinant. For neighboring indices the formula gives one. This argument uses only a finite interval.

For a direct formula take quaternion coordinates $(a,b,c,d)$ of $F_{j-1}^{-1}F_{k-1}$, using the matrix with first row $(a+ib,c+id)$ and second row $(-c+id,a-ib)$. Since $G^{-1}e_1=(-i,u^{-1})^\mathsf T$ and $\det G=-u$, the formula simplifies to
$
                    D_{jk}=2b+i\sqrt2(d-c).
$
Therefore $D_{jk}\in\mathbb Z[\delta]$ and $|D_{jk}|\le2$, since $|\det G|=1$. Reduction modulo $\delta$ reduces all the transfer matrices to $T$, so if $D_{jk}=a+b\delta$, then $a$ is odd exactly for $3\nmid k-j$. The second inverse at $-1$ comes by sign and conjugation, giving the inverse $Y_\eta$ for $Q_\eta$,
$$
 (Y_\eta)_{jk}=\begin{cases}
 e^{-\eta(k-j)}\Re D_{jk}& k>j,\quad 2\mid k-j,\\
 i e^{-\eta(k-j)}\Im D_{jk}& k>j,\quad 2\nmid k-j,\\
 0&k\le j.
 \end{cases}                                                       \tag{2}
$$
In particular the first nonzero band is exactly $e^{-2\eta}$ at distance two. The allowed unweighted values are $0,\pm1,\pm 2,\pm i\sqrt2$ with the value at every even distance not divisible by three equal to $1$ or $-1$. All formulas extend to a two-sided sequence of signs by finite products, with bounded inverses on $\ell^2$ for positive $\eta$ by the geometric bound on their entries. For the reverse product, applying the band matrix to a basis vector gives a finite source. Its solution vanishing sufficiently far to the right is unique by the same recurrence and is the basis vector itself. At zero bias this is a formal calculation, with only finite sums when multiplied by the band matrix. On a finite interval we take the indicated section of the kernel, without claiming it inverts the finite open matrix.

## 2. Four colors and uniformity

Identify the quaternion units modulo signs with the additive group of $\mathbb F_4$, taking $A_- A_+^{-1}$ to 1. Its conjugates by $A_+$ and $A_+^2$ correspond to $\omega$ and $\omega^2$, $\omega^2+\omega+1=0$. Thus, up to an overall sign on each $w_j$, the data in $F_{j-1}$ are just $j-1$ modulo three and
$$
       d_{j-1}=\sum_{l=1}^{j-1}\omega^{l-1}\frac{1-b_l}{2}
       \quad\text{in }\mathbb F_4.
$$
Any changes of those signs produce a single diagonal similarity of (2). Even all the singular values of all powers are preserved.

For direct evaluation use $a_l=(1-s_l)/2$, $C(j)=\sum_{l=1}^j\omega^l a_l$, $C(0)=0$. Then
$$
 d_j=\sum_{\substack{l\le j\\2\mid l}}\omega^{l-1}+C(j)+\omega^{j-1} a_{j+1}.
$$
Indeed $(1-b_l)/2\equiv l-1+a_l+a_{l+1}\pmod2$ and $a_1=0$. One has
$$
 C(2j)=C(j)^2+\sum_{r=0}^{\lfloor j/2\rfloor-1}\omega^r,\qquad
 C(2j+1)=C(2j)+\mathbf1_{j\ {\rm odd}}\omega^{2j+1}.
$$
In particular, when reading the bits of $j$ starting with the highest, the next color is determined by the previous state $C(j),a_{j+1},j\bmod6$. The updated bit is $a_{2j+1}=j\bmod 2$ or $a_{2j+2}=a_{j+1}$.

The 24 states in this last description of the vectors, ignoring their signs and including the parity of $j-1$, occur with frequencies $1/24$ even in any long interval, with a power saving. Here and below a uniform frequency concerns a single position. It does not assert independence at adjacent positions.

To see the frequency assertion, let $A$ be the 48-by-48 matrix counting the two bit transitions just given, with start states as row indices. It has all column sums two. For an even output residue exactly one of the two possible input residues has the parity specified by the new $a$ and the old $a$ is free. For an odd output both residues are allowed, with old $a$ prescribed. In either case the old $C$ is forced. Direct determinant calculation gives
$$
 \det(xI-A)=x^{21}(x-2)(x-1)^7(x+1)^4(x^2+1)^3
  (x^3-x^2+2x-4)(x^6-3x^4-4x^2+16).
$$
The last two sets of roots are related by multiplication by $\pm i$. If $\alpha$ is the real root of the cubic then $1.4<\alpha<1.5$ and the nonreal roots have modulus $\rho=2/\sqrt\alpha$. Thus, with $\beta=\log_2\rho<1$, the error in each count on a dyadic block of length $2^m$ is $O(\rho^m)$. Indeed its count vector is a row of $A^m$, and every eigenvalue of modulus $\rho$ is simple. Splitting any interval into at most two aligned blocks of each length gives an error $O(L^\beta)$ for length $L$. The output $(j\bmod6,d_j)$ is two-to-one on the 48 states.

## 3. Skew form and the leading singular law

View $\mathbb C^2$ as $\mathbb R^4$ and put $u_j=i^j w_j$. Let $J$ be the real orthogonal skew-symmetric matrix given by
$$
                 a^\mathsf{T}Jb=\Re(\det G\,\det(a,b)).
$$
For $D=\operatorname{diag}(i^j)$ the conjugate $Z=D^{-1}Y_\eta D$ is the real matrix
$$
       Z_{jk}=(-1)^j e^{-\eta(k-j)}u_j^\mathsf{T}J u_k\quad(j<k),
       \qquad Z_{jk}=0\quad(j\ge k).                                \tag{3}
$$
In particular the blocks across every cut have rank at most four. If $P_j=u_j u_j^\mathsf{T}$ then
$$
 \sum_{j\in I}P_j=\tfrac{L}{2}I_4+O(L^\beta),\qquad
 \sum_{j\in I}(-1)^j P_j=O(L^\beta)
$$
for every interval of $L$ sites. Indeed conditional on parity the average of the rank-one matrix is the uniform average over the binary tetrahedral group. Each vector and its translates by the three pure quaternion units form a real orthogonal basis with squared lengths two. Hence the average is $I_4/2$ by grouping into cosets.

For a fixed positive integer $p$, take $\eta\downarrow0$ and $L\eta\to\infty$, with $Y_\eta$ restricted to the $L$ sites. Then
$$
 \boxed{\displaystyle \lim \frac{\eta^{2p-1}}L\operatorname{Tr}(Y_\eta^*Y_\eta)^p
  = \frac{4}{4^p}\int_{\mathbb R}\frac{dt}{2\pi(1+t^2)^p}
  =\frac{2\Gamma(p-1/2)}{4^p\sqrt\pi\,\Gamma(p)}.}                  \tag{4}
$$
This is a complete evaluation of the large singular values at the first power. For any cyclic word of length $2p$ in $Y_\eta,Y_\eta^*$ that fails to alternate, the same scaled trace tends to zero.

Indeed, in the trace expansion each factor traverses an increasing edge for $Z$ or a decreasing edge for $Z^\mathsf T$, always with sign at the lower endpoint. Around the cycle the product of the scalar pairings becomes a trace of a product of $P_j$ and copies of $J$ or $J^\mathsf T$. Each vertex in the sum occurs as its own index even if its value coincides with that of another vertex. Include $(-1)^j$ with $P_j$ if its position is neither a local maximum nor a local minimum.

To justify replacement by averages, the contribution after scaling from tuples with diameter bigger than $K/\eta$ is $O_p(e^{-K})$ by using half the exponential weights and summing successively along a spanning path. Partition the remaining range into intervals of length $\lfloor\eta^{-1/2}\rfloor$. Tuples having two indices in the same block or crossing a partial end block have total scaled contribution $o(1)$ at fixed $K$, by counting the free indices. One may use a blockwise diameter restriction, with a change of at most two block lengths. On distinct blocks the order constraints are fixed and the exponential weights can be frozen with error $o(1)$. The remaining sum factorizes by vertex and the replacements above apply uniformly. A nonalternating word has at least one vertex with signed mean zero. For an alternating word the residual factor is $4/4^p$ since $J J^\mathsf T=I$.

This leaves the scalar upper kernel $e^{-\eta(k-j)}\mathbf1_{j<k}$. The same diameter bound permits replacing the average on a long finite interval by the diagonal on the whole line, since the fraction of sites within $K/\eta$ of an endpoint tends to zero. The Fourier multiplier there is $(e^{\eta-it}-1)^{-1}$. Scaling $t$ by $\eta$ on $[-\pi,\pi]$ and using the integrable majorant $C_p/(1+t^2)^p$ gives (4).

Since $\|\eta Y_\eta\|\le2$, for fixed $r\ge0$ one can use polynomial approximation of $\log(1+r x)/x$ on $[0,4]$, with the first moment controlling the error. Thus
$$
 \boxed{\displaystyle
 \lim_{\eta\downarrow0,\ L\eta\to\infty}
 \frac{\log\det(I+r\eta^2Y_\eta^*Y_\eta)}{L\eta}
             =4\big(\sqrt{1+r/4}-1\big).}                          \tag{5}
$$
Indeed the scalar integral of the log is obtained by differentiating under the integral in $r$ and using its zero value at $r=0$. This does not compute the area. It fixes the normalization and precisely what data survive at this scale.

## 4. From the same finite colors to the desired scalar

The sum needed below uses growing powers. Take $q\to\infty$ through powers of two, $N=q^4=2^n$, $D=N/2$, $k=q^2$ and $\eta=(\log2)/q$. On $N$ open sites take $Y=Y_0$ from (2) and $W=Y^k$. For $I,J$ of equal size and a nonzero minor define
$$
 \Delta(I,J)=\sum_{j\in J}j-\sum_{i\in I}i,\qquad
 P(r,h)=\frac1{kN}\max_{I,J}
       \left(k|I|\log r+\log|\det W_{I,J}|-h\Delta(I,J)\right).
$$
The empty minor is one. Thus only the 24 colors and the single bias factor $2^{-1/q}$ enter at $h=\eta$. Every nonzero minor has
$$
        2k|I|\le\Delta(I,J)\le4kN.                                 \tag{6}
$$
Indeed $W$ starts at distance $2k$. Also every upper right submatrix across a cut has rank at most $4k$ by (3) and block multiplication. Across a cut the difference in the numbers of row and column indices on the left is nonnegative by triangularity, and at most this rank by nonsingularity. Sum over the cuts.

Let $\Delta_q(r)$ be the displacement for any maximizing pair at $(r,\eta)$. With $a=|M|/\pi$,
$$
 \boxed{\displaystyle
 a=14-\lim_{q\to\infty}\frac1{2kN}
             \int_{1/2}^2 r(4r^2-1)\Delta_q(r)\,dr .}                \tag{7}
$$
The integral at each stage is a finite sum of real algebraic terms for a fixed total order on the pairs to resolve ties. Indeed compute the maximum after exponentiation. Among equal sizes one term suffices, and every breakpoint is an algebraic root of the equality of two monomials.

Here is the calibration. Define
$$
 \Omega=\{z:z-z^2\in M\},\qquad
 \mu(r)=\int_{\mathbb T}\mathbf1_\Omega(r\zeta)\,dm_{\mathbb T}(\zeta),
$$
where $m_{\mathbb T}$ is circle probability. For each $r>0$ we will prove
$$
               \frac{\Delta_q(r)}{2kN}\longrightarrow 1-\mu(r).       \tag{8}
$$
Indeed $\Omega\subset\{|z|\le2\}$ since $|c|\le2$. The change of variables with multiplicity two and the symmetry $z\mapsto1-z$ give, for $dm=dA/\pi$,
$$
 2a=\int_\Omega|1-2z|^2dm=\int_\Omega(4|z|^2-1)dm.
$$
Hence $a=\int_0^2 r(4r^2-1)\mu(r)\,dr$. As $\mu=1$ below radius $1/2$ and the integral of the weight from zero to two is 14, (6) and (8) imply (7).

## 5. Estimates for the growing powers

We need only $h=\eta/2,\eta,2\eta$. All estimates here apply uniformly to these three choices. Set $s=2Nh$ and write
$$
 Q=(\widehat L_s^2/2-I)^\mathsf T
$$
on the two coupled channels, with the balanced basis of [Chains](Chains.md). We first show that $\widehat L_s$ has a basis of unit eigenvectors with condition number at most $\exp(Cn^2)$.

Let $E$ be any eigenvalue and $c=p(E)$. Then $z_n(c)=2\cosh s$. All critical values of $z_n\circ p$ have modulus at most two. For $p$ the critical values $-2,1/4$ are in $M$. For $z_n$ use the fact that every disk centered at zero of radius $R>2$ pulls back to one simply connected component. Every component contains a zero by proper mapping, and all zeros are in the connected set $M$ inside the sublevel. The maximum principle rules out holes at regular levels. Riemann–Hurwitz counts all critical points there, and we decrease $R$ to two. Thus the eigenvalues are simple. All inverses on the disk centered at $2\cosh s$ of half that radius in modulus are uniformly bounded, since $|c|\ge3$ gives $|z_n|\ge2(3/2)^D$ whereas $s=o(D)$. By Cauchy,
$$
                 |(z_n\circ p)'(E)|\ge c_* e^s .
$$

For the zero-bias scalar transfer on any interval $I$ in either chain we have
$$
             \|\mathcal T(I)\|\le\exp(Cn^2+h|I|).                   \tag{9}
$$
We give a coarse proof. With $|c|\le3$ a backward induction using $z_j^2=z_{j+1}-c$ gives $|z_j|\le4\exp(2^{j-n}s)$ for $0\le j\le n$. In the lifted recursion of [Chains](Chains.md),
$$
   A_l=E/2-z_{l-1}/d,\qquad
   B_{l+1}=(z_{l-1}-dE/2)B_l .
$$
Here $|d|=|u-u^{-1}|$ is bounded below since $p(E)=c$ stays outside $|c|<1/4$. Similarly $|u|+|u|^{-1}$ is bounded. The product of the bounds for $z_0,\ldots,z_{l-2}$ and their bounded additive shifts now gives
$$
           \|H_l^{\pm1}\|\le\exp(Cl+2^{l-1-n}s)=\exp(Cl+2^l h)
$$
including the reflected entries. An interval of letters in $H_n U^\epsilon$ is a concatenation of $O(n)$ full or inverse blocks $H_l^{\pm1}$ of lengths $2^l-1$ and single letters. Indeed descend the nested halves, retaining full subblocks and splitting only the at most two partial end blocks on each level. Splitting at the original seam if needed costs at most two intervals. The same bound applies to the transfers since the letters differ by bounded endpoint rotations and by shear conjugation as in §1, using $u+u^{-1}=E$ and the squared-root normalization of [Chains](Chains.md). In detail use $G$ of §1 with this $u$ instead of $e^{i\pi/4}$ and $T=T_{E/\sqrt2}$. The equality $G A_b G^{-1}=C_{ib/\sqrt2} T C_{-ib/\sqrt2}$ still holds by multiplication, with $\det G=iud/\sqrt2$. The possible reversal of the transfer acts by transpose and a diagonal sign. This proves (9).

Apply the transfer to the equation $(EI-\widehat L_s)\varphi=e_r$ with a unit source in either channel. Undoing the bias multiplies the source by $e^{rh}$ so the terminal forcing is bounded by $\exp(Cn^2+s/2)$ by (9). The initial vector of four coordinates solves the boundary equation in [Chains](Chains.md). The entries of the four by four matrix there are bounded by $\exp(Cn^2+s/2)$ and the modulus of its determinant derivative is at least $c_*e^{2s}$. The adjugate formula bounds the residue of each initial coordinate by $\exp(Cn^2)$. Transport to an arbitrary row $j$ and undo the factor $e^{jh}$ by (9). Thus every entry of every spectral projector is bounded by $\exp(C'n^2)$. Taking normalized eigenvectors as columns gives the claimed condition number by the row norms of the inverse matrix. Transposing preserves this condition number bound for a diagonalizer by taking its inverse transpose. In particular $Q$ is diagonalizable with the same bound and $\|Q^{-1}\|\le\exp(C''n^2)$ by (1).

## 6. From minors to (8)

The entries of $Y_h^k$ are those of $W$ with factor $e^{-h(j-i)}$ in position $(i,j)$. Its largest absolute minor of each size $l$ lies between $\|\wedge^l(Y_h^k)\|/\binom Nl$ and $\|\wedge^l(Y_h^k)\|$ by the Frobenius and entry bounds on that exterior power. Therefore
$$
 P(r,h)=\frac1N\sum_i
    \left(\log r+k^{-1}\log\sigma_i(Y_h^k)\right)_+ +O(1/k),
$$
where zero singular values contribute zero. The two-channel inverse $Q^{-1}$ differs from two copies of $Y_h$ by bounded rank, after putting the sites in the original order. In fact multiplying by $Q$ gives the identity in every row away from the open ends and seams by the local recurrence. The rank cost in the $k$-th powers is $O(k)$. By singular-value interlacing, the change in the normalized sum is $O_r(k n^2/N)$, since the summand is increasing with range $O_r(n^2)$ by the norm bounds on $Q^{-1}$ and $Y_h$. Finally, using the change of basis of §5, the sorted singular values of $Q^{-k}$ differ from the sorted moduli of its eigenvalues by multiplicative factors between $\exp(-Cn^2)$ and $\exp(Cn^2)$. The error in the mean from this step is $O(n^2/k)$. Together these errors are $o(\eta)$.

For each pair of solutions of $\xi-\xi^2=c$, their product is $c$. Applying the circle potential formula to the two copies of each pair on the lift in (1) thus gives
$$
 \begin{aligned}
 P(r,h)
 &=\frac1{2D}\int_{\mathbb T}
 \log\left|1-\frac{z_n(r\zeta-(r\zeta)^2)}{2\cosh s}\right|
       \,dm_{\mathbb T}(\zeta)+o(\eta)\\
 &=\frac12\int_{\mathbb T}
       (G_M(r\zeta-(r\zeta)^2)-4h)_+\,dm_{\mathbb T}(\zeta)+o(\eta).
                                                                    \tag{10}
 \end{aligned}
$$
For the second equality let $T=2\cosh s$. The [uniform escape estimate](OrbitSamples.md) yields $||z_n(c)|-\exp(DG_M(c))|\le3$ everywhere. Where $|z_n/T|\le1/2$ or $|z_n/T|\ge2$ the logarithm differs from $(D G_M-\log T)_+$ by $O(1)$. In the remaining range its positive part and the comparison term are bounded. For the negative part of the logarithm we need an integral bound near the zeros. On each inverse branch of $z_n\circ(z-z^2)$ in the disk $|y-T|<T/2$, Cauchy on the smaller disk gives distance to the corresponding root at most $C|y/T-1|$ when $|y/T-1|<1/4$, since all branches are uniformly bounded there as in §5. The relevant circle fraction where $|y/T-1|<\delta$ is therefore at most $\min(1,C_r D\delta)$ for $0<\delta<1/4$. Layer integration gives $O_r(1+\log D)$ for the negative part. This error divided by $D$ is $o(\eta)$, and $\log T=s+O(1)$ with $s/D=4h$.

The main term in (10) has right derivative at zero equal to $-2(1-\mu(r))$ by dominated convergence. The slope $-\Delta_q(r)/(kN)$ of any active affine function at $\eta$ lies between the two secants to $\eta/2$ and $2\eta$. Both converge to this derivative, proving (8).

## 7. A positive sum with the same answer

There is no need to select individual winners. By Cauchy–Binet define
$$
 \mathcal Z(r,h)=\det(I+r^{2k}(Y_h^k)^*Y_h^k)
   =\sum_{I,J}r^{2k|I|}|\det W_{I,J}|^2 e^{-2h\Delta(I,J)}.
$$
Use these summands divided by $\mathcal Z$ as probabilities. There are at most $4^N$ pairs. Hence
$$
 0\le\frac{\log\mathcal Z}{2kN}-P(r,h)\le\frac{\log2}{k}.
$$
Thus (10) holds for this normalized logarithm too. Its negative derivative in $h$ is $\mathbb E\Delta/(kN)$. In particular (7) and (8) hold with $\Delta_q$ replaced by the expectation at $h=\eta$.

In fact put $b_r=1-\mu(r)$. For each $r>0,\varepsilon>0$ and all sufficiently large $q$,
$$
 \Pr_\eta\left(\left|\frac{\Delta}{2kN}-b_r\right|>\varepsilon\right)
            \le 2e^{-\varepsilon kN\eta}.
$$
Indeed the log moment of $e^{t(\Delta-2kN b_r)}$ equals
$\log\mathcal Z(r,\eta-t/2)-\log\mathcal Z(r,\eta)-2kNtb_r$.
It is $o(kN\eta)$ at $t=\eta$ and $t=-2\eta$ by the same secants. Apply the exponential Markov bound.

Positivity applies to completed determinants. Individual paths can cancel exactly. For example the contributions to $(Y^2)_{16,22}$ through $18,19,20$ are $-1,0,1$ by (2). No diagonal similarity changes their ratios. The first-power expression (5) is independent of the order of the colors under the uniformity assumption in §3. Computing the ordered sum in (7) or its positive version remains open.
