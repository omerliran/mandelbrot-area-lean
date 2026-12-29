# The joint law of the endpoint power sums

Informal proof, 29 December 2026. Take the finite probability space of [Chords](Chords.md) with fixed angle $t$. Let $d=2^{n+1}$, $N=d-1$, $c_*=\Psi(e^{2it})$. Use
$$
             U(z)=\prod_{i=1}^N(1-z/u_i),\qquad
             T_m=\sum_i u_i^{-m},\qquad m\ge1.
$$
We use bilinear covariance, writing conjugation explicitly. The assertions about limits hold for almost every fixed $t$.

Every finite list of the $T_m$ converges in moments and distribution to a complex Gaussian vector, possibly degenerate. With $q(z)=\overline{\psi_{c_*}(1/\bar z)}$ put
$$
 K(z,w)=\frac{q(z)-q(w)}{1/z-1/w},\qquad K(z,z)=-z^2q'(z).
$$
At the axes the value is one. In terms of the dynamical Grunsky matrix $A$ at $c_*$, the limiting means and covariances are
$$
 \boxed{\begin{aligned}
    \mu_m&=\frac m2[z^m]\log K(z,z),\\
    \operatorname{Cov}(T_j,T_k)&=-\sqrt{jk}\,\overline{A_{jk}},\\
    \operatorname{Cov}(T_j,\overline{T_k})&=j\mathbf 1_{j=k}.
 \end{aligned}}                                                     \tag{1}
$$
In particular the first variable has mean zero and conjugate variance one. Its bilinear variance is $\bar c_*/2$. The same parameter occurs in the mean of $T_2$. We derive both the limit and finite identities at the marked point $W=e^{2it}$.

## 1. A finite determinant

Use $q_{d,j}$ and $V$ of [Chords §2](Chords.md#2-a-stable-interpolation-problem). Given $s$ analytic arguments $z_1,\dots,z_s$,
$$
  \boxed{\displaystyle
  \mathbb E\prod_{i=1}^s U(z_i)
     =\frac{\det[q_{d,j-1}(z_i)]_{1\le i,j\le s}}{\Delta(1/z)} .} \tag{2}
$$
This includes $\mathbb E U(z)=1$, and for $s=2$ gives the divided difference of $q_{d,1}$. In particular
$$
           \mathbb E T_2=\mathbb E T_1^2=-x_{1,1}
                      \longrightarrow\bar c_*/2.                \tag{3}
$$
Here the first equality follows by taking the quadratic coefficient of $\mathbb E U=1$.

For a proof including mixed products, add $p$ conjugate arguments and set $y=(\bar w_1,\dots,\bar w_p,1/z_1,\dots,1/z_s)$. Write $\widetilde q(z)=\overline{q(\bar z)}$ for coefficientwise conjugation on any of the Laurent polynomials. Take the determinant with columns indexed $1-p,\dots,N+s$. Its first $N$ rows are the paired differences at $a_i^{-1},b_i^{-1}$, and the remaining rows evaluations at $y$. Expand in the first $N$ rows and divide by the base determinant at inverse endpoints with columns $1,\dots,N$. Ordinary Vandermonde expansion gives
$$
 (-1)^{Np}\Delta(y)\prod_l y_l^{1-p}
    \prod_i z_i^{-N}\,
       \mathbb E\left[\prod_i U(z_i)\prod_j\overline{U(w_j)}\right].
$$
Alternatively bring columns $1,\dots,N$ first, incurring the same sign, then remove these columns and the first $N$ rows by the Schur complement. The remaining columns are evaluations at the extra points of
$$
   \widetilde q_{d,p-1},\dots,\widetilde q_{d,0},
        \quad y^d q_{d,0}(1/y),\dots,y^d q_{d,s-1}(1/y).
$$
Indeed these have the prescribed outside powers, have corrections only among the eliminated powers, and agree at paired inverse endpoints since the two $d$th powers coincide. Multiplying the last $s$ rows by $z_i^d$ gives the identity
$$
 \mathbb E\prod_i U(z_i)\prod_j\overline{U(w_j)}
 =
 \frac{\det \begin{pmatrix}
      [\widetilde q_{d,l}(\bar w_j)]&
                     [\bar w_j^d q_{d,h}(1/\bar w_j)]\\
      [z_i^d\widetilde q_{d,l}(1/z_i)]&
                     [q_{d,h}(z_i)]
       \end{pmatrix}}
 {\Delta(\bar w)\prod_j\bar w_j^{1-p}\Delta(1/z)
                  \prod_{i,j}(1-z_i\bar w_j)} ,                  \tag{4}
$$
where $l=p-1,\ldots,0$ decreases and $h=0,\ldots,s-1$ increases. Empty blocks are allowed. At coincident points or zeros take removable values. This proves (2).

In particular for one argument of each kind (4) reduces to
$$
        \mathbb E[U(z)\overline{U(w)}]
          =\frac{1-(z\bar w)^d}{1-z\bar w} .
$$
Thus all $d$ random coefficients of $U$, including the constant, are exactly orthonormal in the finite probability space.

## 2. Passing to the limit

The estimates (4), (6), (7) of Chords give the diagonal block limits in (4) here. In particular $q_{d,j}$ tends to the monic polynomial $\overline{F_j(\overline{q(z)})}$ in $q(z)$ on compact subsets of $0<|z|<1$. The other diagonal block has conjugated coefficients. The off-diagonal blocks tend to zero. Indeed in $z^d\widetilde q_{d,l}(1/z)$ every fixed output coefficient tends to zero by the high-index part of (7) of Chords. All coefficients are bounded uniformly for fixed $l$ by (4) there, since $k(1-k/d)\ge 1/2$ on $1,\dots,d-1$. The other block has the same argument. These estimates also give exponential errors in $n$ on each fixed compact subannulus, by applying the weighted bounds to the series and using $|\gamma_{jk}|\le C_j/\sqrt k$ when $k\ge d/2$.

Monicity reduces each limiting determinant to a Vandermonde. In the first block the column indices descend, matching the sign of $\Delta(\bar w)\prod_j\bar w_j^{1-p}$ relative to $\Delta(1/\bar w)$. Thus the limit of (4) is
$$
 \boxed{\displaystyle
       \prod_{i<l}K(z_i,z_l)
       \prod_{j<k}\overline{K(w_j,w_k)}
       \prod_{i,j}(1-z_i\bar w_j)^{-1}.}                            \tag{5}
$$
Convergence holds locally uniformly in the unit polydisk. Take distinct nonzero radii for all variables larger than the desired compact radii. The denominator stays away from zero on the resulting torus. The maximum principle applies to the analytic expressions inside, treating conjugate variables as independent.

## 3. Cumulants

Use formal logarithms $L(z)=\log U(z)=-\sum_{m\ge1}T_m z^m/m$. Then every fixed finite collection of coefficients converges jointly in moments and distribution to a complex Gaussian collection (possibly degenerate), with formal mean and centered bilinear covariances
$$
 \begin{aligned}
        \mathbb E L(z)&=-\tfrac12\log K(z,z),\\
        \operatorname{Cov}(L(z),L(w))&=\log K(z,w),\\
        \operatorname{Cov}(L(z),\overline{L(w)})&=-\log(1-z\bar w).
 \end{aligned}                                                     \tag{6}
$$
To see this set a nonnegative integer number of the $z_i$ equal to each fixed argument $z$, and similarly for $w_j$. Each Taylor coefficient of the finite joint exponential transform of the formal logarithms is a polynomial in these multiplicities of degree bounded by the order of that coefficient. Convergence on the nonnegative integer grid from (5) therefore implies convergence of the coefficients of these polynomials by finite interpolation. The limiting transform has exponent quadratic in multiplicities, because the self-pairs at $z$ have count $m_z(m_z-1)/2$ and ordinary pairs count $m_z m_w$. Expanding this quadratic proves (6) and the vanishing of all higher joint cumulants. Positive semidefiniteness follows from the finite moments and the limit is moment determinate by Gaussianity.

Using the Grunsky expansion of $\log K$ now gives (1). In particular $\operatorname{Cov}(T_j,\overline{T_k})=j\mathbf1_{j=k}$ in the limit. Since $q$ is odd and $q(z)^2=q(z^2)-\bar c_*$,
$$
      K(z,w)K(z,-w)=K(z^2,w^2).
$$
Thus the logarithmic coefficients of unequal $2$-adic valuations vanish and the coefficient at $(2j,2k)$ is half the one at $(j,k)$. In consequence the limiting variables $2^{-l/2}T_{2^l}$ are independent complex Gaussians with identical centered law conditional on $t$. Each has unit conjugate variance and bilinear variance $\bar c_*/2$. The means may vary. An independent evaluation of the bilinear variance would determine the landing value.


## 4. Squaring all the selected points

Write $W=e^{2it}$. A subscript $n$ denotes the depth. Superscript $(\alpha)$ denotes probability reweighted by $|U(W)|^\alpha$ and divided by its expectation. At the irrational angles considered here $W$ is never among the endpoints.

At depth $n+1$ the multiset of squared points has exactly the law of an independent union
$$
            \{W\}\ \cup\ \{u_i\}_n\ \cup\ \{u_i\}_n^{(1)} .          \tag{7}
$$
Here union counts multiplicity. If $Z_n=\sum|\Delta(u)|$, then
$$
                  Z_{n+1}=2^d Z_n^2\mathbb E_{n,t}|U(W)| .           \tag{8}
$$

Insert any test product $\prod p(u_i^2)$ in (8) of Chords at the higher depth. The rank-zero pair always squares to $W$. Every lower pair $(a,b)$ produces the two higher pairs $(r(a),r(b))$ and $(-r(a),-r(b))$, where $r(v)$ is the square root of $v$ in the open semicircle of angles $(t,t+\pi)$. This follows directly by inserting the first sign.

Adding and subtracting the rows of each such pair of lifts separates even and odd columns. The absolute determinant factor for this splitting is $2^N$ in reconstructing the original determinant from the two blocks of single lifts. The even block is the lower matrix with test $p$. The odd block has columns of exponents $1,3,\dots,2d-1$. Extract $2e^{it}p(W)$ from the first row, which becomes $(1,W,\dots,W^{d-1})$. On expanding the other rows by endpoint choices the remaining Vandermonde differs from the ordinary lower determinant term by the product of the factors
$$
        \frac{r(v)(v-W)}v=i e^{it}|v-W|.
$$
These have common phase. Using $p=1$ first gives (8) by positivity. Dividing the tested determinant by that value proves (7), since arbitrary test products specify the generating polynomial of all the multiplicities.

In particular, the **entire joint law** at exponent one has a limiting Gaussian with unchanged centered covariances and new means
$$
       \mu_k^{(1)}=\mu_k+\tfrac12\overline{F_k(c_*)}-W^{-k}.         \tag{9}
$$
Indeed in joint moments (7) gives the independent decomposition of $T_{2k}$ at depth $n+1$ into $W^{-k}$ and the two versions of $T_k$ at depth $n$. Hence all joint cumulants of the tilted list are obtained by subtraction. The limiting covariances on the even indices are twice those at the original indices. To compute the means, differentiate $q(z)^2=q(z^2)-\bar c_*$. It gives $K(z^2,z^2)=zq(z)K(z,z)$. By the defining Faber expansion,
$$
      \log(zq(z))=-\sum_{l\ge1}\frac{\overline{F_l(0)}}{l}z^l,
        \qquad F_{2k}(0)=F_k(c_*).
$$
The latter follows since $F_k(\zeta^2+c_*)$ is monic of degree $2k$ and its composition with $\psi_*$ has leading term of degree $2k$ with only negative powers thereafter. Thus $\mu_{2k}-2\mu_k=\overline{F_k(c_*)}/2$, proving (9). The moment argument avoids taking boundary limits in (5).

## 5. Weights at points on the circle

Here is a second exact finite identity, at every unit $\eta$. The mean of $|U(\eta)|^2$ is $d$. We have
$$
  \boxed{\displaystyle
    \frac1d\mathbb E\big[|U(\eta)|^2 T_1\big]
          =\sum_{k=1}^{d-1}(1-k/d)x_{1k}\eta^k-(1-1/d)\eta^{-1}
          \ \longrightarrow\ q(\eta)-2\eta^{-1}.}                   \tag{10}
$$
The convergence is uniform on the circle at almost every fixed $t$.

To check (10) use the matrix of multiplication by $2-\eta/u-u/\eta$ in (8) of Chords. In the basis of the $V_k$ it has diagonal two and neighboring entries $-\eta$ above and $-\eta^{-1}$ below, since $V_0=V_d=0$. Call this matrix $B$. Its determinant is $d$ by the two-term recursion. The first row of $B^{-1}$ is $\eta^{k-1}(1-k/d)$, as is verified by multiplication. Insert the extra factor $1-z/u$ and differentiate at $z=0$. With sign reversed the derivative matrix has columns $2,\ldots,N$ equal to columns $1,\ldots,N-1$ of $B$, so these contribute zero to the logarithmic derivative. The first column is $\eta x_1-\eta^{-1}e_1$, giving (10).

For convergence we record, for every fixed $j\ge1$,
$$
  q_{d,j}(\eta)\to f_j(\eta),\qquad
            d^{-1}q_{d,j}'(\eta)\to0
             \quad\text{uniformly on }|\eta|=1,                     \tag{11}
$$
where $f_j$ is the conjugated Faber trace of Chords §3. The prime here is the complex derivative. Indeed
$$
        \sum_{k=1}^{d-1} \frac{1}{k(1-k/d)}=2\sum_{k=1}^{d-1}1/k.
$$
By Cauchy–Schwarz, (6) of Chords therefore bounds the sum of the absolute coefficient errors by $O_{j,t}(\sqrt{1+n}\exp(-c_{j,t}n))$ for some positive $c_{j,t}$. This suffices also for the scaled derivatives since $k/d\le1$. The true coefficients are absolutely summable by $H^{1/2+\epsilon}$ regularity. Use dominated convergence, with factors $k/d$ up to $d-1$ and zero thereafter, for their scaled derivatives. This proves (11) and hence the limit in (10).

At $\eta=W$ the limit in (10) is $\bar c_*-2/W$, twice the limiting mean of $T_1$ from (9). This conclusion at a single boundary point does not follow simply by extending convergence on the open disk.

### Several marked points

For distinct unit points $\eta_1,\ldots,\eta_b$, (11) resolves a simultaneous boundary limit:
$$
   \lim_{n\to\infty} d^{-b}
       \mathbb E\prod_{\nu=1}^b|U(\eta_\nu)|^2
     = \prod_{\mu<\nu}
        \frac{|\psi_{c_*}(\eta_\mu)-\psi_{c_*}(\eta_\nu)|^2}
             {|\eta_\mu-\eta_\nu|^4}.                              \tag{12}
$$
More generally one can include any fixed lists of interior factors $U(z_i),\overline{U(w_j)}$ inside the expectation. Then multiply the right side by (5) for those factors and by
$$
    \prod_{i,\nu}\frac{K(z_i,\eta_\nu)}{1-z_i/\eta_\nu}
       \prod_{j,\nu}\overline{\frac{K(w_j,\eta_\nu)}{1-w_j/\eta_\nu}} .
                                                                    \tag{13}
$$

For a proof include each mark once on each side in (4). Fix its upper-block row at $\bar w=1/\eta$ and bring its lower-block row to $z=\eta$. At equality the latter is $\eta^d$ times the former. Subtract that constant multiple before taking the limit and divide the lower row by $d(1-z/\eta)$. The resulting row consists of
$$
    \left(-\eta^d\widetilde q_{d,l}(1/\eta)
            +\frac{\eta^{d-1}}d\widetilde q_{d,l}'(1/\eta)\ ,\
                 -\frac\eta d q_{d,h}'(\eta)\right).
$$
Add $\eta^d$ times the upper row back to this new row, then subtract $\eta^{-d}$ times the new row from the upper one. By (11) the two diagonal blocks have the expected limits and the two off-diagonal blocks tend to zero. The operations for distinct marks involve distinct rows, and all the unused denominators for the distinct marks stay nonzero. Applying the same Vandermonde calculation as in (5) now gives (12) and (13). The argument with the maximum principle applies to the interior arguments.

In particular for a single mark, exponent two again leaves the centered Gaussian law unchanged. It shifts $\mathbb E L(z)$ by $\log K(z,\eta)-\log(1-z/\eta)$. At $\eta=W$ this gives twice the shift in (9) at all orders by the Faber expansion.

Formula (12) includes the case of zero on the right. For example, if the two marks are paired endpoints, one must be chosen and the product already vanishes. On taking $\eta_1=W$, $\eta_2=-W$ it gives $|c_*|^2/4$. The normalization $d$ per mark and the covariance in (1) are explicit. The marked expectations still contain the parameter coordinate, and these identities have not supplied a finite expression for the area.

### Exact finite checks

[This SymPy script](check_chords.py) tests the finite determinant and moment identities at $t=\pi/4,3\pi/4$ through $n=2$. It enumerates the endpoint choices using the common-phase formula and works in the 32nd cyclotomic field. The checks include (4) with three analytic and two reflected arguments, (8) squared, a test product for (7) and the finite equality in (10). They do not check the asymptotic estimates.
