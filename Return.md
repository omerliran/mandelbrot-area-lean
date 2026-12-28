# A fixed return process with a gap at every parameter

Informal argument for review, 28 December 2026. Write $P_0(c)=c$, $P_{i+1}(c)=P_i(c)^2+c$, $M=\{c:\sup_i|P_i(c)|<\infty\}$, $G=G_M$ with normalization $G(c)-\log|c|\to0$, $dm=dA/\pi$, $a=m(M)$. A related factorially weighted matrix occurs in [Gaps](Gaps.md). Here all finite return coefficients will be rational polynomials in $c,\bar c$, even though the operator is infinite. There is one fixed operator and no boundary measure input.

## 1. Multiplication and the first coordinate

Let $\ell(i)$ be the binary length of $i$ with $\ell(0)=0$, and let $I_i$ be the set of one bits, starting with bit zero. Set
$$
 d_i=2^{\ell(i)},\qquad
 q_i(w)=d_i^{-1}\prod_{j\in I_i}\frac{P_j(w)}2.
$$
Let $J$ be multiplication by $w$ in this basis, acting on coefficient columns in $\ell^2(\mathbb N_0)$. Let $A$ denote the matrix without the factors $1/d_i$, so $J_{ji}=(d_j/d_i) A_{ji}$. For $k=\nu_2(i+1)$,
$$
 A e_i=2^{1-k}e_{i+1}-\sum_{r=1}^k2^{1-r}e_{i+2-2^r}.                  \tag{1}
$$
Indeed carry the initial ones using $P_j^2=P_{j+1}-w$. Each correction after $r$ carries has the initial $r$ bits cleared with bit zero reinserted. All the correction terms at a given $r$ form a scalar multiple of a partial permutation. The subdiagonal has norm at most two for $A$ and at most four for $J$, and the total correction has norm at most two for either matrix. Thus $\|A\|\le4$ and $\|J\|\le6$. In particular $J^*e_0=0$, $Je_0=4e_1$. No bounded similarity claim about the diagonal $d_i$ is needed.

For $|c|\le2$ define the positive contraction and its compression
$$
 H=I-\frac1{64}(J-cI)(J-cI)^*,\qquad e=e_0,\qquad
 H_+=(I-ee^*)H(I-ee^*).
$$
Define $m(s)$ and first-return weights $u_j$ by
$$
 m(s)=\langle e,(I-sH)^{-1}e\rangle,\qquad
 U(s)=1-\frac1{m(s)}=\sum_{j\ge1}u_j s^j .
$$
Here $m(s)$ is a scalar function at fixed $c$, distinguished from the planar measure by its argument. For $0\le s<1$ block inversion gives
$$
 U(s)=s(1-|c|^2/64)+s^2\frac{|c|^2}{256}
                 \langle e_1,(I-sH_+)^{-1}e_1\rangle .                 \tag{2}
$$
All coefficients are nonnegative, and $\sum u_j\le1$. In particular they give a probability on positive integers with any missing mass put at infinity.

The return mass at the first site satisfies
$$
 \lim_{t\to\infty}\langle e,H^t e\rangle
 =\begin{cases}
   \displaystyle \mu(c)=\big(\sum_{i\ge0}|q_i(c)|^2\big)^{-1}\ge2/3
      &c\in M,\\
   0 &c\notin M .
   \end{cases}                                                        \tag{3}
$$
Indeed the limit is the mass of the spectral atom at one, hence the squared projection onto $\ker(J-cI)^*$. Such a vector is determined by its first coordinate since $q_i(J)e=e_i$. With that coordinate one its entries must be $\overline{q_i(c)}$, and this prescription works whenever square summable by (1). On $M$, $|P_j(c)|\le2$, giving
$$
 \sum_i|q_i(c)|^2\le1+\sum_{l\ge1}2^{l-1}4^{-l}=3/2.
$$
Outside, $q_{2^j}(c)=P_j(c)/2^{j+2}$ grows without bound by escape. This proves (3), including the boundary. Since $(1-s)m(s)\to\mu(c)$ on $M$, monotone convergence in $(1-U(s))/(1-s)$ gives
$$
   c\in M\ \Longrightarrow\quad
   \sum_j u_j=1,\qquad \sum_j j u_j=1/\mu(c)\le3/2 .                  \tag{4}
$$

## 2. Escape gives a missing probability

Uniformly for $|c|\le2$ outside $M$, with $g=G(c)$ and $\eta=\min(1,g)$,
$$
                         m(1)\le C\eta^{-5}.                         \tag{5}
$$
Here and below endpoint values are one-sided limits. To prove (5) it suffices to solve $(J-cI)b=e$ with $\|b\|\le C\eta^{-5/2}$. Indeed then
$|\langle e,v\rangle|^2\le 64\|b\|^2\langle v,(I-H)v\rangle$, and $I-sH\ge I-H$.

The polynomial identity we need is
$$
 \frac{P_n(w)-P_n(c)}{w-c}=
  \sum_{r=0}^n\prod_{j=r}^{n-1}(P_j(w)+P_j(c)).                       \tag{6}
$$
It follows by taking differences in the recurrence. Use $E_j=\exp(2^j g)$. The elementary escape bounds are $|P_j(c)|\le2 E_j$, $E_j\le |P_j(c)|+2$. For the former, at modulus $X>2$ write $X=v+1/v$, $v>1$. Subsequent moduli dominate the iterates under $X\mapsto X^2-2$, so $E_j\ge v$. For the latter use $|P_{j+1}|+2\le (|P_j|+2)^2$. In particular for $j\ge L$, with $L$ the least nonnegative integer such that $2^L g\ge1$,
$$
   |P_j|\le E_j(1+C/E_j).
$$
One way to see the last bound is that $E_j\ge v$ gives $X\le E_j+1$ for $X>2$, and $X\le2$ poses no problem. The upper factors $1+C/E_j$ have a bounded product for $j\ge L$. It follows that
$$
 \prod_{j=l}^{n-1}|P_j(c)|\le C\,2^{(L-l)_+} E_n/E_l .
$$

Expand (6) in the $q_i$ basis and divide by $P_n(c)$, whose modulus is at least $E_n/2$ for all sufficiently large $n$. The constant term from each product has modulus at most $C2^{(L-r)_+}/E_r$, summing to $O(2^L)$. For a nonconstant term let $k$ be the largest selected bit, $r\le k<n$. For fixed $k,r$ the norm of the whole group of such terms is bounded by
$$
 \frac{2^{k+1}\cdot2}{|P_n(c)|}
 \prod_{j=r}^{k-1}\sqrt{4+|P_j(c)|^2}
 \prod_{j=k+1}^{n-1}|P_j(c)|
 \ \le\ C\,2^k(\sqrt8)^{k-r}\,2^{(L-k)_+}/E_k .
$$
Indeed for the lower bits the two choices give coefficients $2$ and $P_j(c)$ before applying the common factor $d_i=2^{k+1}$. Use $\sqrt{4+|P_j(c)|^2}\le\sqrt8 E_j$ and $E_{k+1}=E_k^2$. The sum over $r\le k$ and $k\ge0$ is $O(2^{5L/2})$, by geometric summation through $L$ and double exponential decay afterwards. Thus the negatives of the divided coefficient vectors have norm $O(\eta^{-5/2})$. Applying $J-cI$ to them gives $e-2^{n+2}e_{2^n}/P_n(c)\to e$. Take a weakly convergent subsequence to obtain $b$. This proves (5).

## 3. Positive sums for area

Take any positive integers $b_t\to\infty$ with $b_t/t\to0$. From (2), (4), (5) one gets
$$
 \boxed{\displaystyle
 a=\lim_{t\to\infty}\int_{|c|\le2}
              \left(\sum_{j=1}^t u_j(c)\right)^{b_t}\,dm(c).}         \tag{7}
$$
Indeed the probability that all $b_t$ independent returns are by time $t$ is at least $1-3b_t/(2t)$ on $M$. Off $M$ it is at most $\exp(-c_0 b_t\eta^5)$ by (5), with an absolute $c_0>0$. These estimates prove pointwise convergence everywhere and the integrals converge by domination. There is no asserted rate for the area of the intervening thin Green level sets.

## 4. One coefficient on a fixed diagonal

The following estimates give a single coefficient with linear indices. On $M$ we claim
$$
     0\le(1-s)m(s)-\mu(c)\le C(1-s)^{1/4}\qquad(1/2\le s<1).         \tag{8}
$$
Let $v=(\overline{q_i(c)})_i$. Split $e=\mu v+(e-\mu v)$ orthogonally. To estimate the second part, for $n\ge1$ write
$$
 e-\mu v=\mu\sum_{i<2^n}\overline{q_i(c)}\big(q_i(c)e-e_i\big)+r_n,
 \qquad \|r_n\|\le C2^{-n/2}.
$$
The bound uses the tail estimate of (3). The main sum has the form $(J-cI)b_n$ with $\|b_n\|\le C(\sqrt8)^n$. Here are the details. Divide $q_i(w)-q_i(c)$ by $w-c$ by changing one bit at a time, using the variable $w$ at the larger bits and the value $c$ at the smaller ones. When changing bit $j$, use (6) with $j$ in place of $n$. The lower bits in each product there give coefficient norm at most $(\sqrt8)^{j-r}$ in the basis before the $d_i$ scaling. Higher selected bits each just insert a factor $P_k(w)/2$, without affecting that norm. The scalar factors at lower unchanged bits have modulus at most one. Returning to the $q$ basis costs at most $d_i$, canceled by the original normalization of $q_i$. Thus the norm for each divided polynomial is bounded by $C(\sqrt8)^{\ell(i)}$ by summing over $j,r$. At each length $l$ we have $\sum_{\ell(i)=l}|q_i(c)|\le1$. Summing proves the preimage bound.

Now $\|(I-sH)^{-1/2}(J-cI)\|\le8$ by $I-sH\ge I-H$. The contribution of $e-\mu v$ to $(1-s)m(s)$ is bounded by $C((1-s)8^n+2^{-n})$. Taking $16^n$ comparable to $(1-s)^{-1}$ proves (8). From (4) and (8),
$$
 \sum_j\left(j-\frac{1-s^j}{1-s}\right)u_j
   =\frac1\mu-\frac1{(1-s)m(s)}\le C(1-s)^{1/4}.
$$
For $j\ge 2/(1-s)$ the parenthesis is at least $j/2$. Hence
$\sum_{j\ge b}j u_j\le C b^{-1/4}$ on the entire set.

Define $V(s)=U(s)/s$. The sharper version of (7) is
$$
 \boxed{\displaystyle
 a=\lim_{b\to\infty}
      [s^b]\int_{|c|\le2}\frac{V(s,c)^b}{1-s}\,dm(c).}              \tag{9}
$$
Indeed the coefficient is the integrated probability that the sum of $b$ return times is at most $2b$. Off $M$ the probability is at most $\exp(-c_0 b\eta^5)$, as in (7). On $M$ the probability is at least $1-C b^{-1/4}$. To see this, the chance any time exceeds $b$ is $O(b^{-1/4})$ by the tail bound. For times replaced by zero above $b$, the individual second moments are $O(b^{3/4})$ by summing the same bound over dyadic ranges. Their means are at most $3/2$, so Chebyshev gives the stated error.

## 5. The trace of a single deletion

There is also a version with no powers of the return series to prescribe. For $t\ge1$ put
$$
 d_t(c)=\operatorname{Tr}(H^t-H_+^t)
       =t[s^t]\log m(s)
       =\sum_{b=1}^t\frac{t}{b}[s^t]U(s)^b.                         \tag{10}
$$
The trace is of a finite-rank difference. To prove the equalities compress $H$ to a finite prefix and delete its first row and column to obtain the corresponding compression of $H_+$. The ratio of the two characteristic determinants $\det(I-sH_+)/\det(I-sH)$ gives the upper-left inverse entry by cofactors. Expanding its logarithm proves the identities in finite size. They pass to the limit since the operators converge strongly at bounded norm, and every trace difference expands into finitely many words with a rank-one mark $ee^*$. The last equality uses $m=1/(1-U)$.

Write $h_j=\langle e,H^j e\rangle$ and $T_j=1-\sum_{l=1}^j u_l$. Both are decreasing from one. The two positive formulas
$$
 \begin{aligned}
        d_t&=\sum_{j=1}^t j u_j h_{t-j},\\
      1-d_t&=\sum_{j=1}^t j(h_{j-1}-h_j) T_{t-j}
 \end{aligned}
$$
follow from the logarithmic derivatives of $m(s)$ and $1/((1-s)m(s))=\sum_{j\ge0}T_j s^j$. Indeed $1-(1-s)m(s)=\sum_{j\ge1}(h_{j-1}-h_j)s^j$. Thus $0\le d_t\le 1$. In fact $h_t\le d_t\le\|H\|^t$. The lower bound follows from $U m=m-1$ and the first formula, and the upper bound by applying the same argument to $H/\|H\|$ if $H\ne0$.

We obtain
$$
 \boxed{\displaystyle a=\lim_{t\to\infty}\int_{|c|\le2}d_t(c)\,dm(c).} \tag{11}
$$
On $M$, $h_j\ge\mu$, so $d_t\ge\mu\sum_{j\le t}j u_j\ge1-Ct^{-1/4}$ by §4. Off $M$ we have $\sum h_j=m(1)<\infty$ by (5) and $h_j$ is decreasing. Hence $j h_j\to0$. For $j\ge2$, (2) gives $u_j$ decreasing, so $j u_j\to0$ as well. Convolution of this null sequence with the summable sequence $h$ tends to zero. The stronger estimate in §7 gives exponential decay at each such parameter. This proves (11).


## 6. Exact arithmetic without an infinite tail

Each integral in (7), (9) and (11) at finite indices is a nonnegative rational. In (2), (10) all coefficients of the scalar series at fixed degree are rational polynomials in $c,\bar c$. The infinite rows in (1) make the rationality worth checking.

Write $A_n,J_n$ for the square principal sections of length $2^n$ of $A,J$, respectively. For $n\ge3$ put $x=2^{-n}$ and mark $0,1,l$ in each half, with $l=2^{n-1}-1$. Then
$$
 A_n=\begin{pmatrix}
 A_{n-1}&-2x e_1 e_l^*\\4x e_0 e_l^*& A_{n-1}
 \end{pmatrix},\qquad
 J_n=\begin{pmatrix}
 J_{n-1}&-4x^2 e_1 e_l^*\\8x e_0 e_l^*& A_{n-1}
 \end{pmatrix}.                                                       \tag{12}
$$
These are direct from (1). The second half has constant $d_i=2^n$.

For any word of length $k$ in the matrix and its adjoint, look at the three-by-three matrix of entries among $0,1,2^n-1$. For $n\ge k+2$ all entries for both families are polynomials in $x$ of degree at most $2k$, with rational coefficients independent of $n$.

To see this, induct from the identity. Terms with at least one crossing between the two halves in (12) are products of the displayed crossing weights and entries for shorter words on the halves. They are polynomials with zero constant term and the claimed degree bound, since $2^{-(n-1)}=2x$. Terms without a crossing vanish between distinct halves. On each half they give precisely the corresponding entries at the preceding level, with $A$ also used for the last-to-last entry of $J$. For any entry copied from its own family the recurrence is
$$
             v_n-v_{n-1}=p(2^{-n}),\qquad p(0)=0 .
$$
Starting from the rational initial value at $n=k+1$, each monomial on the right sums geometrically to a polynomial in $2^{-n}$ of the same degree. For the last-to-last entry of $J$, first apply this argument to $A$, then use the preceding-level $A$ entry in (12). At the first valid level this use is justified as well, since the polynomial for a copied entry extends back to its initial value. This proves the assertion.

Since $J_n$ and $J_n^*$ converge strongly after extension by zero, the desired first entries for $J$ equal the constant coefficients of these polynomials. For example,
$$
 \langle e,H^k e\rangle=
 \left.\left[\left(I-\frac{(J_n-cI)(J_n-cI)^*}{64}\right)^k\right]_{00}
             \right|_{\,x=0}
$$
means extrapolation of a polynomial of degree at most $4k$ valid for $n\ge2k+2$. All other quantities above follow by ordinary power series arithmetic. The disk integration uses just
$$
   \int_{|c|\le2}c^j\bar c^k\,dm(c)
       =\mathbf1_{j=k}\frac{4^{j+1}}{j+1}.                            \tag{13}
$$

For an implementation with a polynomial number of rational arithmetic operations through order $k$, double each matrix $B=A_n$ or $J_n$,
$$
       T_B=\begin{pmatrix}0&B-cI\\ B^*-\bar c I&0\end{pmatrix}.
$$
Keep the entries of $(I-zT_B)^{-1}$ among the six marked coordinates, through degree $2k$ in $z$. At a join the two previous marked resolvents give a direct sum $R$ of size twelve. Let $E$ consist of the four crossing entries from (12) and its adjoint in the doubled matrix. The new resolvent on these twelve coordinates is
$$
                         R+z R E R+z^2 R E R E R+\cdots .
$$
This is obtained by splitting each path at the crossing entries. Restrict to the six new marks. All powers of $c,\bar c$ have degree at most the path length. Even powers of $T_B$ give the desired Gram powers at the first site. Thus interpolation needs only $O(k)$ levels of constant-size matrix series in a fixed number of variables.

## 7. The exterior inverse bound

Use local notation in this section only. In particular $H$ and $A$ below are the two parts of a finite inverse. Use $P_0(z)=z$, $P_{l+1}=P_l^2+z$, $Q_i=\prod_{l\in I_i} P_l$ with $I_i$ the set bits of $i$. Put $\sigma(i)=|I_i|$, $\ell(i)$ its binary length with $\ell(0)=0$, $w_i=2^{\ell(i)+\sigma(i)}$ and $q_i=Q_i/w_i$. Let $J$ be multiplication by $z$ in this basis.

For $|c|\le2$ and $g=G_M(c)>0$,
$$
 \boxed{\quad \|(c-J)^{-1}\|\le C g^{-5/2}.\quad}                \tag{A}
$$

First work in size $D=2^m$ with the multiplication matrix $J_m$ modulo $P_m$. It is precisely the leading principal compression of $J$, since the sole omitted leading output is the $P_m$ term in the final column. Use the return-edge matrix $U$ sending the end of each aligned dyadic interval of length $2^l$, $l\ge1$, back to its start with entry one, and the forward shift $S$. A hat denotes conjugation by $\operatorname{diag}(w_i)$ in this paragraph. Then $U^2=0$, $\|\widehat U\|\le\sum_{l\ge1}2^{-l}=1$ since at a given length the rectangles have disjoint supports. As in [Gaps](Gaps.md) §§1–2,
$$
 J_m=\widehat S(I-\widehat U),\qquad
 (c-J_m)^{-1}=(I+\widehat U)(A-H),
$$
where for $0\le i,j<D$,
$$
 A_{ij}=\frac{w_i}{w_j}\frac{Q_{D-1-i}(c)\,Q_j(c)}{P_m(c)}.
$$
The matrix $H$ is strictly upper triangular. For $i<j$ let $k$ be the highest bit at which they differ, so
$$
 i=L+a,\quad j=L+2^k+b,\qquad
 2^{k+1}\mid L,\qquad 0\le a,b<2^k.
$$
Then
$$
 H_{ij}=\frac{w_i}{w_j} Q_{2^k-1-a}(c)Q_b(c).
$$
These formulas follow by conjugating the *unweighted* inverse in [Gaps](Gaps.md) (4), without using any reflection symmetry of the new weights. In particular
$$
 A_{ij}=\Lambda_k H_{ij}\quad(i<j),\qquad
 \Lambda_k=\frac{P_k(c)^2\prod_{l=k+1}^{m-1}P_l(c)}{P_m(c)}
          =\prod_{l=k}^{m-1}(1-c/P_{l+1}(c)).                      \tag{B}
$$
The first equality groups the common higher bits of the two indices with the complementary bits of $D-1-i$. The last equality telescopes. No $P_l(c)$ vanishes at an escaping parameter.

Let $R=2^r$ be minimal with $Rg\ge4$. Thus $4\le Rg<8$ since $g\le\log4$ on the disk by $|P_{l+1}|+2\le(|P_l|+2)^2$. Take $m>r$. Write $\rho(i)=\sigma(\lfloor i/R\rfloor)$, $\sigma_<(i)=\sigma(i)-\rho(i)$. Uniformly in $m$ we have
$$
 |Q_i(c)|\le C 2^{\sigma_<(i)}e^{ig},\qquad
 |P_m(c)|\ge c_0 e^{Dg}.                                         \tag{C}
$$
Here $i$ in the exponent is the integer index. For the low bits use $|P_l(c)|\le2e^{2^l g}$ by the maximum principle for $P_l/\Phi^{2^l}$ on the exterior, with modulus at most two in the boundary limit and value one at infinity. For high bits use $\big||P_l|-e^{2^l g}\big|\le3$ from [OrbitSamples](OrbitSamples.md) (5). The product of all high-bit losses $1+3e^{-2^l g}$ is bounded by an absolute constant.

**Lower triangle.** For $i\ge j$, set $d=i-j$. By (C) and complementary low bits,
$$
 |A_{ij}|\le C R\,2^{\ell(i)-\ell(j)}2^{\rho(i)-\rho(j)}e^{-(d+1)g}
       \le C R e^{-2d/R}\left(1+\frac{d}{j+1}\right).              \tag{D}
$$
Indeed $2^{\ell(i)-\ell(j)}\le2(i+1)/(j+1)$ and $2^{\rho(i)-\rho(j)}\le 2+d/R$ by subadditivity of binary digit count. The first kernel on the right of (D) has operator norm at most $C R^2$ by summing diagonals. The term with the denominator has Hilbert-Schmidt norm squared bounded by
$$
 C R^2 \sum_{j\ge0}\frac1{(j+1)^2}\sum_{d\ge0}d^2e^{-4d/R}
 \le C'R^5 .
$$

**Upper triangle.** At fixed $k$ the corresponding rectangles are disjoint in rows and columns, so only the largest rectangle norm is charged. For $k<r$, (C) gives $|H_{ij}|\le C 2^k$ since $2^{k+1}g\le8$ and $2^{\ell(i)-\ell(j)}\le1$. The first formula for $\Lambda_k$ gives $|\Lambda_k|\le C2^{r-k}$ by cancellation of the exponential factors. Each entry of $A-H$ then has modulus at most $C R$, so summing the rectangle bounds $C R 2^k$ over $k<r$ costs $O(R^2)$.

For $k\ge r$ put $v=2^k-1-b$. The first formula in (B) alone would lose too much near the far corners. Instead use
$$
 |1-\Lambda_k|\le C e^{-2^{k+1}g}
$$
by the last product in (B) and the high-bit lower bounds. In $H_{ij}$ the exponent of the power of two in (C) after the weight ratio, apart from the nonpositive length correction, is
$$
 \sigma(a)-1-\sigma(b)+\sigma_<(2^k-1-a)+\sigma_<(b)
 =2r-k-1+\rho(a)+\rho(v).
$$
Thus
$$
 \begin{aligned}
 |A_{ij}-H_{ij}|
 &\le C R^2 2^{-k}(1+a/R)(1+v/R)e^{-(2+a+v)g}\\
 &\le C'R^2 2^{-k}e^{-2(a+v)/R}.
 \end{aligned}
$$
The rectangle Hilbert-Schmidt norms are at most $C R^3 2^{-k}$. Their sum in $k\ge r$ is $O(R^2)$.

Combining the two triangles proves $\|(c-J_m)^{-1}\|\le C R^{5/2}$ for every $m>r$. The same lower bound for the smallest singular value holds for the adjoint. Apply both inequalities to vectors of finite support and pass to the increasing principal compressions. Thus $c-J$ and its adjoint are bounded below by $c_1R^{-5/2}$ on the full half-line. Closed and dense range gives invertibility, proving (A).

Returning to the notation of §§1–6 gives the claimed bound for (10),
$$
 0\le d_t(c)\le\|H\|^t\le \exp(-c_1 t G(c)^5)\qquad(c\notin M,\ |c|\le2).
$$

## 8. Where summation is still required

The finite diagonal in (9) and the trace in (11) use the same series $m(s,c)$. Section 6 sums every fixed order, including contributions from arbitrarily large dyadic blocks. The integrated limit at $s=1$ still needs an independent finite evaluation.

[Exact polynomial tests](check_return.py) compare (12) and the marked recursion with direct finite matrix powers. They also test (10) and the dyadic extrapolations. For instance $\|J^*e_1\|^2=16+\sum_{k\ge1}16^{1-k}=256/15$ and $J_{11}=-1$, giving
$$
 u_3(c)=\frac{|c|^2}{256}
       \left(1-\frac{|c|^2+c+\bar c+256/15}{64}\right).
$$
