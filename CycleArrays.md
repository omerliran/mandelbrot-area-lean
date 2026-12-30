# A complete linear system for all marked inverse multipliers

Informal proof for review, December 30, 2026. Use $f_c(y)=y^2+c$, $dm=dA/\pi$ and $a=m(M)$. Write $a_p$ for the normalized area of the union of attracting components of exact period $p$, so that the [exceptional-set theorem](swarm/exceptional/ZeroExceptional.lean) gives $\sum_p a_p=a$.

The familiar log derivative test at the parameter zero follows by summing individual multiplier derivatives divided by their parameters. It is only one scalar per period. Here we use every phase of every periodic orbit, with a different test for each binary subset of the time indices and an additional power of the parameter. Each array has only one nonzero right-hand side. These data constitute a square nonsingular linear system for the derivatives at any nonzero attracting multiplier. We compute the matrix transforming this system to polynomial tests, including its determinant, over the integers with the normalized multiplier as indeterminate.

## 1. The two arrays

Fix $n\ge1$, $D=2^n$, $N=n2^{n-1}$. For $0<|t|<1$ use the marked configurations
$$
      x_{j+1}=x_j^2+c,\qquad
                  D\prod_{j=0}^{n-1} x_j=t                         \tag{1}
$$
with cyclic indices. Each is counted once as an ordered tuple. In particular a point of exact period $p\mid n$ has $p$ different markings, even if its orbit is repeated $h=n/p$ times.

If $H$ is a component of period $p$ and $g_H$ its inverse multiplier chart, the parameters of (1) are $c=g_H(w)$ with $w^h=t$. Use a column for each marked configuration $i$, with entries $c_i,x_{i,j}$. Locally in $t$ all these configurations move holomorphically, since $w\ne0$ and $(f_c^n)'(x_0)=t\ne1$. They are all the solutions by the characterization of the attracting components. Their number is
$$
                   \sum_{p\mid n} p h M_p=nD/2=N
$$
where $M_p$ counts components of period $p$ and $\sum_{p\mid n}M_p=D/2$ counts the distinct centers among the roots of $f_c^n(0)=0$. We use the usual inverse multiplier and center correspondence as in [PeriodTrace](PeriodTrace.md). No $c_i$ is zero, since the only multipliers of the $n$th iterate at zero are $0$ and $D$.

For $S\subset\{0,\ldots,n-1\}$ put $x_{i,S}=\prod_{j\in S} x_{i,j}$, with empty product one. The arrays are
$$
 \boxed{\begin{array}{ll}
        A_{(S,k),i}=c_i^k x_{i,S},& 0\le k<n-|S|,\\
        B_{(S,k),i}=c_i^{-k} x_{i,S},& 1\le k\le |S|.
 \end{array}}                                                       \tag{2}
$$
Both have $N$ rows. Denote by $e_A,e_B$ the coordinate vectors for $(\varnothing,n-1)$ and $(\{0,\ldots,n-1\},1)$ respectively. With $v_i=dc_i/dt$ we have
$$
 \boxed{\begin{aligned}
        A v&=\frac{(-1)^n(t-1)}{D} e_A,\\
        B v&=\frac{1-t}{D-t} e_B,\\
        \left|\det B/\det A\right|&=|1-t/D|^{-N}.
 \end{aligned}}                                                      \tag{3}
$$
In particular a single column of $B^{-1}$ gives every marked derivative, including those in directions orthogonal to the sum within one period.

The main additional results are the constant integer matrix in (11), its local binomial formula (15), the exact small norm (19) and the finite rational sign calculation (25). The same binomial rule leads to [a return process for the exterior map](ReturnProcess.md). The limiting positive trace giving area has no known finite evaluation here.

## 2. The polynomial array

Suppress the label $i$, let $E$ denote the full index set and let $x_S$ denote the binary monomial. First $A$ is invertible. Use weight one for $x_j$, weight two for $c$. Reduce $x_j^2$ to $x_{j+1}-c$, which does not increase weight and strictly reduces the number of $x$ factors. For each $S$,
$$
    (t/D)x_{S^c}=x_E x_{S^c}
      =(-c)^{n-|S|}x_S+\text{terms of strictly lower weight}.          \tag{4}
$$
This follows by taking $-c$ from every squared factor. Selecting any successor instead decreases weight. Any binary term $c^k x_S$ with $k\ge n-|S|$ can therefore be reduced to lower weight at fixed $t$. The rows of $A$ span all polynomial evaluations. Since the $N$ marked tuples are distinct, interpolation gives every vector in $\mathbb C^N$, proving invertibility.

To get the first equation in (3), for a fixed proper subset $S$ form
$$
 \mathcal R_S(c,t)=\sum_{f_c^n(y)=y}
       \frac{\prod_{j\in S} f_c^j(y)}{(f_c^n)'(y)-t}.
$$
This is rational in $c$ by symmetry. At a collision of periodic points it has no pole unless the denominator vanishes, by local boundedness and the removable singularity theorem. The finite poles are at the parameters of (1). Each term from a marked point there has residue $x_{i,S}v_i$ by the inverse function rule. Residues from markings at the same parameter are added.

At a generic parameter the same sum with $t=1$ is zero. Indeed the numerator has degree $\sum_{j\in S}2^j<D-1$ in $y$, so interpolate on the roots of the monic polynomial $f_c^n(y)-y$ and take the leading coefficient. Subtracting gives
$$
  \mathcal R_S(c,t)=(t-1)\sum_{f_c^n(y)=y}
             \frac{\prod_{j\in S} f_c^j(y)}
                       {((f_c^n)'(y)-t)((f_c^n)'(y)-1)} .           \tag{5}
$$
At infinity every periodic phase is $O(|c|^{1/2})$ by the escape estimate, and its square is $-c+O(|c|^{1/2})$. Thus $\mathcal R_S=O(|c|^{-n+|S|/2})$. For the empty subset the leading term is $(-1)^n(t-1)c^{-n}/D$ since the sum has $D$ terms. Consequently in the range $0\le k<n-|S|$ the coefficient of $c^{-k-1}$ vanishes except at the indicated top coordinate, proving the first identity in (3) by partial fractions.

## 3. The exact basis change

There are integer matrices $J,H$, independent of $t$, with
$$
      \boxed{\displaystyle ((t/D-1)I-J)B=H A,\quad
         J^n=0,\quad J e_B=0,\quad
         |\det H|=1,\quad H e_A=(-1)^n e_B.}                       \tag{6}
$$
To prove this, multiply the row $c^{-k}x_S$ of $B$ by $x_E=t/D$. Expand the product $x_E x_S$ into terms $\pm c^b x_T$ by replacing each square by a successor or by $-c$. In any term, no site is used twice as the location of a square reduction. Otherwise the first site used twice would have required four factors, and it started with at most two and received at most one from its predecessor before the second use. This applies also to the one-site clock. Every site in $S$ must be used at least once.

If $r$ replacements occur, each lowers the total count of $x$ and $c$ factors by one, so
$$
              |S|\le b+|T|=n+|S|-r\le n.
$$
After restoring $c^{-k}$ the term belongs to $A$ when $b\ge k$ and to $B$ when $b<k$. When $b=0$ all successors are taken and the result is exactly $x_S$. For instance at $c=0$ this is the reduction of $y^{D-1+\sum_{j\in S}2^j}$ modulo $y^D-y$, and $S$ is nonempty. Thus $B$ on the right occurs with its identity term and with a matrix $J$ selecting strictly smaller $k$. This shows $J^n=0$. If $T$ is the full set then $b=0$ by the upper bound. Hence $J e_B=0$.

The leading term in weight is $(-1)^{|S|}c^{|S|-k}x_{S^c}$. These rows are a signed permutation of $A$ as $S,k$ vary, because $0\le |S|-k<|S|$. Every other $A$ term has strictly smaller weight. Ordering by these weights proves unimodularity of $H$. The unique largest weight $2n-2$ occurs at the row of $e_A$, so its column in $H$ is $(-1)^n e_B$. This proves (6). Taking determinants and applying (6) to $v$ now gives the rest of (3).


## 4. One positive entry

Let $A^\circ,B^\circ$ delete the distinguished row of the respective matrix and let $^*$ be Hermitian transpose. Write $\Delta(M)=\det(MM^*)$, with the empty determinant one. By (3) and Cramer's rule,
$$
 \boxed{\displaystyle
 \sum_i|v_i|^2
  =\frac{|1-t|^2}{D^2}\frac{\Delta(A^\circ)}{\Delta(A)}
  =\left|\frac{1-t}{D-t}\right|^2
                               \frac{\Delta(B^\circ)}{\Delta(B)} .} \tag{7}
$$
The determinant comparisons, including the two rectangular matrices, are
$$
       \frac{\Delta(B)}{\Delta(A)}=|1-t/D|^{-2N},\qquad
       \frac{\Delta(B^\circ)}{\Delta(A^\circ)}
                                  =|1-t/D|^{-2(N-1)}.
$$
Thus taking both comparisons together cancels precisely the area factor.

For the label $(H,w,j)$ we have $v_i=w g'_H(w)/(ht)$. Changing variables on the $h$ branches of $w^h=t$ gives
$$
       \int_{|t|<1}\sum_i |v_i|^2\,dm(t)=\sum_{p\mid n}p\, a_p .
                                                                    \tag{8}
$$
Although the arrays degenerate at zero, the singularities on the left are integrable. Averaging (8) over $X<n\le2X$ for positive integers $X$ gives a limit $a$ since the frequency of multiples of $p$ is $1/p+O(1/X)$ and $\sum a_p$ is finite.

### 4.1. Removing the angular average

In fact a single angle suffices in (7), even one changing arbitrarily with $n$ and the radius. Put
$$
 \begin{aligned}
 t&=e^{-ns+i\theta},\qquad
 E_n(s,\theta)=n |t|^2\sum_i |v_i|^2,\qquad s>0,\\
 E(s)&=\sum_{p\ge1}p\sum_{H:\,p(H)=p}
                 \sum_{k\ge1}k^2|g_{H,k}|^2 e^{-2pks},
 \qquad g_H(w)=\sum_{k\ge0}g_{H,k}w^k .
 \end{aligned}                                                       \tag{9}
$$
Then
$$
 \boxed{\displaystyle
 \int_0^\infty \sup_{\theta_n}
  \left|\frac1X\sum_{X<n\le2X}E_n(s,\theta_n)-E(s)\right|\,ds
   \le C\sum_{p\ge1}a_p\min(1,p/X)=o(1),\qquad
                   2\int_0^\infty E(s)\,ds=a.}                       \tag{10}
$$
There is also locally uniform convergence on $s>0$. A phase can be specified separately at each $n$ and $s$. Use measurable phases if integrating their values.

Indeed each $H$ with $p\mid n$ contributes to $E_n$ exactly $p^2$ times the average of $|w g'_H(w)|^2$ over the $h$ roots. By [the common derivative bound](PeriodTrace.md#2-all-the-weak-multipliers-together), $|k g_{H,k}|\le C |g'_H(0)| R^{-k}$ with $R>1$ and $|g'_H(0)|^2\le m(H)$. Subtract the circle average. Only Taylor pairs $k\ne l$ with $h\mid(k-l)$ contribute, so the absolute error after summing period $p$ is at most
$$
                 C p^2 a_p e^{-2ps} R^{-h}.
$$
This estimate follows by summing the geometric series over $|k-l|=jh$, $j\ge1$. At a fixed $p\le2X$, $\sum_{X<ph\le2X}R^{-h}$ is bounded. After averaging in $n$ and integrating in $s$, this costs at most $C p a_p/X$. Replacing the frequency of multiples by $1/p$ costs the same order. Periods above $2X$ cost $\sum_{p>2X}a_p/2$, by termwise integration. These arguments give the displayed bound and uniform convergence away from zero. Finally the area formula for the univalent $g_H$ gives the last equality in (10).

## 5. The entire signed matrix is constant

Here is an additional rigidity of (1). Write $T$ for ordinary transpose and $\alpha=(-1)^n(t-1)/D$. There is a symmetric unimodular integer matrix $K$, **independent of $t$**, such that
$$
 \boxed{\displaystyle
         A\,\operatorname{diag}(v_i)\,A^T=\alpha K^{-1},\qquad
         A^T K A=\operatorname{diag}(\alpha/v_i).}                   \tag{11}
$$
In particular all signed products in the polynomial basis are determined by a single integer matrix. This identity also gives a second proof of the first line of (3).

To see this, use two configurations $X=(x,c)$ and $Y=(y,d)$. Let $S_+$ send a list $(z_j)_j$ to $(z_{j+1})_j$ and put $q_j=x_j+y_j$, $b_i=\prod_{j<i}x_j\prod_{j>i}y_j$ with the ordinary order $0,\ldots,n-1$ in the latter products. Define
$$
 \begin{aligned}
  \mathcal K(X,Y)
  &=(-1)^n\det\begin{pmatrix}
      \operatorname{diag}(q_j)-S_+ & {\bf 1}\\ b^T&0
               \end{pmatrix}\\
  &=(-1)^{n+1}\sum_i b_i\sum_{l=0}^{n-1}
                                  \prod_{r=1}^l q_{i-r}.
 \end{aligned}                                                      \tag{12}
$$
The last equality follows by solving $q_j z_j-z_{j+1}=1$ once around the cycle. The upper left determinant is $\prod q_j-1$, which clears the denominator of that solution, so (12) holds as a polynomial identity. For different solutions of (1), the matrix annihilates $(x-y,c-d)$ by telescoping. On the diagonal the upper left determinant is $t-1$. Implicit differentiation in $c$ of $x_j^2+c-x_{j+1}=0$ gives the Schur complement $d(\prod x_j)/dc=1/(D v_i)$ at solution $i$. Thus (12) evaluates to the diagonal on the right of (11).

In (12) each summand after expansion omits index $i$ on both sides. The initial powers in each list separately are at most two. Reducing squares by $x_j^2=x_{j+1}-c$ and $y_j^2=y_{j+1}-d$ leaves binary monomials. Each initial doubled site requires a replacement, and each replacement decreases the ordinary total degree by one on its side. Thus the final ordinary degree on each side is at most the size of the initial support, at most $n-1$. Every term belongs to the chosen basis even **without using the multiplier equation**. Its integer coefficient matrix $K$ satisfies (11) and is symmetric by invertibility of $A$. The weighted degrees on the two sides add to at most $2n-2$.

Here is a direct check of unimodularity. Let $\mathcal L(P)=\sum_i v_i P(X_i)/\alpha$. By (3) it extracts the coefficient at $e_A$ after reduction. The entries of $K^{-1}$ are $\mathcal L(c^{k+l}x_S x_U)$. Write $w(S,k)=2k+|S|$. Such entries are zero when $w(S,k)+w(U,l)<2n-2$. At equality, to retain the top weight one must select $-c$ in every square and avoid any reduction (4). The resulting entry is $(-1)^{|S|}$ for $U=S$ and $l=n-1-|S|-k$, zero otherwise. Thus after the complementary column permutation the matrix is triangular by weight with diagonal $\pm1$, giving $|\det K|=1$. Conversely, in (12) the only way to obtain $c^{n-1}$ on the left is to take $i=n-1$, $l=n-1$, every $x$ instead of $y$, and then every $-c$. This gives coefficient $1$ with the constant row on the right. Hence $K e_A$ is the constant coordinate and (11) implies $A v=\alpha e_A$.

## 6. What the real part of the fiber sees

For real $0<|t|<1$, the difference of the positive and negative indices of $\alpha K^{-1}$ is exactly
$$
             \sum_{\text{real marked }i}\operatorname{sign}v_i
                                      =D/2 .                        \tag{13}
$$
Here every coordinate of a real marked point must be real. Indeed a conjugate pair in (11) gives one positive and one negative direction by taking real and imaginary parts of its columns, which with the real columns give a real basis. To compute the signature, multiply every entry of $K^{-1}$ in positions of weights $w,w'$ by $s^{w+w'-(2n-2)}$ for $s>0$. This is a congruence and (by the zeros in §5) tends at zero to a nonsingular signed permutation. Each two-cycle of that permutation contributes one of each sign. There is one fixed row for every $S$ with $|S|\equiv n-1\pmod2$, namely $k=(n-1-|S|)/2$. Multiplication by $\alpha$ makes every fixed entry positive.

A check outside the disk is possible at $t=-D$. All the real marked solutions are at $c=-2$, and they are
$$
   x_j=2\cos(2^j\theta),\qquad
   \theta=\frac{2\pi l}{D+1},\qquad 1\le l\le D/2 .
$$
Each is simple and
$$
                     v=\frac1{D\sum_{j=0}^{n-1}(2-x_j)^{-1}}>0.     \tag{14}
$$
In fact a real cycle requires $c\le1/4$ since otherwise $x^2+c>x$. Put $\beta=(1+\sqrt{1-4c})/2$. A real cycle other than $\{\beta\}$ is strictly inside $(-\beta,\beta)$, by escape and the image of $-\beta$. The product of its coordinates is negative here, excluding $\{\beta\}$. Taking products in
$$
     \beta^2-x_{j+1}^2
      =(\beta^2-x_j^2)(x_j^2+\beta+c)
$$
gives $\prod_j(x_j^2+\beta+c)=1$. But $\prod_j x_j^2=1$ and every $x_j^2+\beta+c=\beta+x_{j+1}>0$. Thus $\beta+c=\beta(2-\beta)=0$, as claimed. Doubling the angle gives the list since the derivative is $D\sin(D\theta)/\sin\theta$ and has negative sign.

The cycle depends analytically on $c$ near this parameter since the multiplier $\lambda=-D$ differs from one. Differentiate the product identity at $-2$ using $\beta'=-1/3$. This gives $\lambda'/\lambda=-\sum_j(3 x_j^2)^{-1}$. Also $1/x_j^2=1/(2+x_{j+1})$, and
$$
      \frac1{2-x_{j+1}}=\frac14
                    \left(\frac1{2-x_j}+\frac1{2+x_j}\right).
$$
Summing proves (14). This check needs no regularity assertion about the nonreal labels at $-D$.

For the actual area limit (10), the part of $E_n$ from real marked configurations contributes **zero** after integration and averaging along either real ray. At most two real $w$ are present per component. In the proof of (10) this bounds the integrated cost at period $p\mid n$ by $C p a_p/(n/p)$. The mean over $X<n\le2X$ is at most $C(p/X)a_p$ for $p\le2X$, by the bounded harmonic sum on a doubling interval. Dominated convergence gives the result. Thus even an exact real-fiber count misses the positive mass.

## 7. A local integer formula for arbitrary moments

The inverse of $K$, the multiplication matrices and all the higher signed moments can be calculated without solving for any orbit. We give a direct algebraic proof. Put $\tau=t/D$ and extend $\mathcal L$ by polynomial reduction over the ring $\mathbb Z[\tau]$. This is well-defined, since the reduction (4) works over this ring and any polynomial dependence among the basis rows specializes to zero on each punctured-disk fiber, hence has all coefficients zero.

For $P=c^k\prod_i x_i^{d_i}$ with nonnegative exponents let
$$
    j_b=2k+\sum_i d_i-2n+2-bn,\qquad
    u_i=(d_i-2-b+a_i)/2.
$$
Then
$$
 \boxed{\displaystyle
  \mathcal L(P)=(-1)^{n+k+1}\sum_{b\ge0}\tau^b
     \sum_{\substack{a_i\ge0,\ \sum_i a_i=j_b\\
                         u_i\in\mathbb Z\ {\rm all}\ i}}
                     \prod_{i\bmod n}\binom{u_i}{a_{i+1}} .}         \tag{15}
$$
All sums are finite, using the polynomial binomial coefficients at negative upper indices. For a fixed $b$ with $j_b\ge0$ this is the degree $j_b$ coefficient of the trace of a product of $n$ matrices. At site $i$ the entry from $a$ to $a'$ is
$z^a\binom{(d_i-2-b+a)/2}{a'}$ when the upper index is integral, zero otherwise. Only the indices $0,\ldots,j_b$ are needed.

To prove the identity, extend its right side linearly to all polynomials. On the basis (2) the only possible term has $P=c^{n-1}$ and $b=j_b=0$, and gives one. It suffices to check the relations on arbitrary monomial multiples.

* Inserting $x_i^2$ or $c$ raises $j_b$ by two in either case. The signs are opposite. The net change in the product at site $i$ is governed by
  $\binom{u_i+1}{a_{i+1}}-\binom{u_i}{a_{i+1}}=\binom{u_i}{a_{i+1}-1}$.
  Lower $a_{i+1}$ by one and increase $d_{i+1}$ by one. The unchanged upper indices, total degree and parity conditions give exactly the formula for $x_{i+1}P$. When $n=1$ the same two opposite changes occur at the single site.
* Inserting $x_E$ shifts $b$ up by one, yielding the required factor $\tau$, apart from a possible extra term at $b=0$. There every allowed upper index is $(d_i-1+a_i)/2\ge0$. A nonzero product would imply $\sum a_i\le\sum d_i-n$ on summing the lower-index bounds. But the required total is $2k+\sum d_i-n+2$, so no such term exists.

Thus the formula descends to the quotient and gives exactly its top coordinate.

For the two rows $(U,k),(S,l)$ of $A$ take $d_i=\mathbf1_U(i)+\mathbf1_S(i)$ and exponent $k+l$ in (15). This yields $(K^{-1})_{(U,k),(S,l)}$. The $b=1$ term vanishes directly by parity. Indeed $j_1\le n-2-|U|-|S|$, while $a_i$ must be odd at every site outside $U\triangle S$. Higher $b$ give $j_b<0$.

There is a particularly sparse answer for $l=0$. Write $\partial S=\{i\in S:i-1\notin S\}$ for the starts of its runs on the cycle. We have
$$
       \boxed{\displaystyle K^{-1}e_{S,0}
           =(-1)^{|S|}\sum_{S\setminus\partial S\subseteq U\subseteq S}
                       e_{U,n-1-|U|}.}                             \tag{16}
$$
Indeed $j_0\le |S|-|U|$ and $a_i$ must be odd on $U\triangle S$. The only possible cases have $k=n-1-|U|$, $U\subseteq S$, $a_i=\mathbf1_{S\setminus U}(i)$. The upper indices in (15) are now zero on $S$ and $-1$ elsewhere. So every site of $S\setminus U$ must have its predecessor outside $S$. This leaves the sign $(-1)^{n+k+1+|S|-|U|}=(-1)^{|S|}$.

## 8. A sparse derivative with small norm

Let $C(t)$ be multiplication by the parameter in the polynomial basis, in row convention, $C(t)A(t)=A(t)\operatorname{diag}(c_i)$. Its entries are polynomials by (4). Use $e_0$ for the constant coordinate, $P_0=e_0 e_0^T$ and put
$$
     J_0=\sum_{\varnothing\ne S\subsetneq E} e_{S,0}e_{S^c,0}^T .
$$
Then
$$
   \boxed{\displaystyle
     K\frac{C(t)-C(s)}{t-s}
        =\frac{(-1)^n}{D}\left[J_0+
                            \left(\frac{t+s}{D}-1\right)P_0\right].} \tag{17}
$$
In particular the quadratic coefficient is $(-1)^n e_A e_0^T/D^2$. For the constant term, each entry of $C(0)K^{-1}$ uses (15) on the pair of rows with one extra factor $c$, keeping only $b=0$.

Indeed for solutions $X,Y$ at multipliers $t,s$, respectively, the matrix in (12) maps $(x-y,c-d)$ to a vector vanishing except for $(t-s)/D$ in the last entry. Multiplication by the adjugate gives
$$
    (c-d)\mathcal K(X,Y)
      =\frac{(-1)^n(t-s)}D\left(\prod_i(x_i+y_i)-1\right).          \tag{18}
$$
By (11), $C(t)^T K=K C(t)$. The product in (18) contains two full-mask terms $t/D,s/D$ and the pairs of complementary proper nonempty masks. Testing on the two bases proves (17), first in the punctured disk and then identically.

Write $T(t)=C'(t)$. For $n\ge3$ any three such matrices multiply to zero, even at different multipliers. For all $n\ge1$ their squared Hilbert–Schmidt norm is
$$
       \boxed{\displaystyle
   \|T(t)\|_{\rm HS}^2
      =4^{-n}\left((1+\sqrt2)^n+(1-\sqrt2)^n-2+|1-2t/D|^2\right).}   \tag{19}
$$
Every column at $(S^c,0)$ for proper nonempty $S$ has $2^{|\partial S|}$ entries of modulus $1/D$ by (16). Summing over all cyclic binary strings counts the trace of the $n$th power of the matrix with rows $(1,2),(1,1)$, followed by removal of the two constant strings. The column for the constant adds the last term of (19). For the product statement, an output in (16) can feed a second derivative only if $|U|=n-1$, forcing $S=U$ in that output. The second step thus uses a singleton in place of $S$ and its output cannot feed a third step for $n\ge3$.

The diagonal of $A^{-1}T A$ consists of $v_i$. Indeed differentiating the diagonalization adds only a commutator with the diagonal eigenvalue matrix, which vanishes even on a whole repeated-eigenvalue block. Any diagonalizer of $C(t)$ therefore has the same diagonal velocities up to permutation. Yet the main cardioid $g(w)=w/2-w^2/4$ alone contributes
$$
       \sum_{w^n=t}\left|\frac{w g'(w)}{nt}\right|^2
                =\frac{1+r^2}{4n r^{2n-2}},\qquad
                             r=|t|^{1/n},\quad n\ge2 .
$$
Consequently every diagonalizer $V$ satisfies
$$
       \|V\|_{\rm op}\|V^{-1}\|_{\rm op}
          \ge \frac{\sqrt{1+r^2}}
                          {2\sqrt n\,r^{n-1}\|T(t)\|_{\rm HS}} .     \tag{20}
$$
The norm in (19) decays exponentially. Thus directly replacing the squared speeds in (7) by the squared matrix norm would lose the entire limiting mass. This quantitative obstruction uses the actual quadratic parameter recurrence.

### 8.1. Selection by degree

For $n\ge3$ and nonnegative integers $k_j$,
$$
    \operatorname{Tr}\prod_{j=1}^m T(t_j) C(s_j)^{k_j}=0
               \qquad\text{if}\qquad 2\sum_j k_j<m(n-2).           \tag{21}
$$
On columns $T$ raises weight by at least $n-2$ and $C$ lowers it by at most two. At equality a step of $T$ must complement a nonempty proper mask and take its highest allowed exponent. A step of $C$ must decrement the exponent without changing the mask since any forbidden-power reduction strictly loses weight on rows. Closing the path requires an even number of derivative steps. In particular
$$
    \operatorname{Tr}\left(T(t)C(s)^k T(u) C(v)^l\right)
             =\frac{(-1)^n}{D^2}\binom{n}{k+1}
                            \qquad(k+l=n-2),                       \tag{22}
$$
since the two signs from complementary masks have product $(-1)^n$ and one mask of size $k+1$ determines the path. These evaluated signed traces do not impose the Hermitian pairing of (7).

## 9. One radial integral, with a rational construction of the integrand

The cyclic symmetry lets us drop the average over iterate lengths in (10). On each orbit of the rows of $A$ under cyclic shift, take the sum over its distinct translates. The resulting invariant subspace carries multiplication by $c$, denoted $C_{\rm inv}(t)$ in this basis. By (17) it has degree at most two in $t$ and rational coefficients. The basis property of (2) identifies this subspace with the functions on the unmarked solutions. These have pairwise distinct parameters because the attracting cycle is unique. Write $c_i$ for the resulting eigenvalues, one per unmarked solution, and put
$$
        f_n(s)=n |t|^2\sum_{i\ \mathrm{unmarked}} |c_i'(t)|^2,
                    \qquad t=e^{-ns+i\theta_n(s)} .
$$
Use any measurable angles and any sequence $n\to\infty$ eventually divisible by each fixed positive integer, for instance $n=j!$. Then
$$
       \boxed{\displaystyle 2\int_0^\infty f_n(s)\,ds\longrightarrow a,\qquad
       \|f_n-E\|_{L^1}
         \le C\left(\sum_{p\mid n}a_p R^{-n/p}
                         +\sum_{p\nmid n}a_p\right).}               \tag{23}
$$
Indeed a component of period $p\mid n$ contributes exactly $p$ times the average of $|w g'_H(w)|^2$ over $w^{n/p}=t$. The integrated error in §4.1 therefore loses the factor $p$. Apply dominated convergence on the summable areas. For the disk integral the analogous formula is exact for every $n$, with value $\sum_{p\mid n}a_p$ by (8) with the marking removed.

### 9.1. The matrix sign

For fixed $n,t$ write $C=C_{\rm inv}(t)$, $T=C_{\rm inv}'(t)$ and define
$$
       B_\epsilon=\epsilon^2 I+
          i\left((1+i\epsilon)C\otimes I+
                          (1-i\epsilon)I\otimes\overline C\right).
$$
Conjugation of matrices is entrywise. For all sufficiently small $\epsilon>0$,
$$
     \boxed{\displaystyle
      \sum_i |c_i'(t)|^2=
          \Re\operatorname{Tr}\big((T\otimes\overline T)
                                      \operatorname{sgn} B_\epsilon\big).} \tag{24}
$$
The matrix sign is $+1$ on the right half-plane and $-1$ on the left, obtained by iterating $Y\mapsto(Y+Y^{-1})/2$. On any scalar off the imaginary axis this follows by squaring the Cayley coordinate on the appropriate half-plane.

In the tensor eigenbasis the real part of the eigenvalue of $B_\epsilon$ at $(i,j)$ equals
$$
             \epsilon^2-\Im(c_i-c_j)-\epsilon\Re(c_i-c_j).
$$
It is positive on the diagonal, and for any off-diagonal pair the two orders have opposite signs once $\epsilon$ is small. Their factors from $T\otimes\overline T$ are $c'_i\overline{c'_j}$ and its conjugate by the differentiated diagonalization. Thus they cancel after taking real parts. This proves (24).

### 9.2. A rational relative error bound

For real $0<t<1$ the following schedule avoids computing any spectrum. Let $r$ be the dimension of the invariant part, $M_0=r(r-1)$, and put
$$
       d=\frac{t(1-t)^2}{8n^2 16^n},\qquad
       \delta=\frac{d}{40(M_0+1)},\qquad
       z_m=1+i\,\frac{m}{\max(M_0,1)}
                       \quad (0\le m\le M_0).
$$
Distinct parameters are separated by at least $d$. Indeed the derivative in $c$ of a periodic orbit point of exact period $p$ with multiplier $w$ has modulus at most $(4^p-1)/(3|1-w|)$ by differentiating the return map, since $|x_i|\le2$. The product rule on the multiplier gives $|1/g'_H(w)|\le p16^p/|1-w|$. We have $1-|w|\ge(1-t)/h$ for $w^h=t$. A disk about $w$ of radius $t(1-t)/(2n)$ lies inside the unit disk and excludes all other roots of $w^h=t$ by the sine bound. By Koebe's quarter theorem its image contains the radius-$d$ disk about $g_H(w)$, and no competing parameter can be in this image.

For relative tolerance $0<\eta<1$, take the least integer $q$ with $2^q\ge128r/(\eta\delta)$. For each $m$ start the sign iteration at
$$
       Y_0=\delta I+i(z_m C\otimes I+\bar z_m I\otimes\overline C).
$$
Use $\Re\operatorname{Tr}((T\otimes\overline T)Y_q)$, or zero if an inverse fails to exist. Denote the median of these outputs by $J_{n,\eta}(t)$. Then
$$
          \left|J_{n,\eta}(t)-\sum_i |c'_i(t)|^2\right|
                            \le\eta\sum_i |c'_i(t)|^2 .            \tag{25}
$$

Indeed for each pair with difference $\Delta$ at most one $m$ can have $|\Im(z_m\Delta)|\le2\delta$. When $|\Re\Delta|\le d/4$ none does, and otherwise the spacing is at least $d/(4M_0)$. There are $M_0/2$ unordered pairs, so a strict majority of the choices are good for all pairs at once. In the case $r=1$ there are no pairs. For a good choice every eigenvalue $b$ of $Y_0$ satisfies $|\Re b|\ge\delta$ and $|b|\le7$. The off-diagonal signs cancel in pairs. With $\sigma=\operatorname{sgn} b$ we have $|(b-\sigma)/(b+\sigma)|^2\le1-\delta/16$. After $q$ squarings in this coordinate the sign error is at most $4\exp(-\delta\,2^q/32)\le\eta/r$. In evaluating the trace the total error is bounded by $(\eta/r)(\sum_i |c'_i|)^2$, proving (25). This exact-arithmetic estimate does not require a small condition number.

Finally put $L=n^5$ and $t_j=(1+n/L)^{-j}$ for $1\le j\le nL$. Along the divisible sequence in (23),
$$
     \boxed{\displaystyle
      a=\lim_n \frac{2n}{L}\sum_{j=1}^{nL}t_j^2 J_{n,1/n}(t_j).}    \tag{26}
$$
Take zero phases for (23). The common coefficient estimate in §4.1 gives $|f_n(s)|\le C\sum_{p\mid n}p a_p e^{-2ps}$ and $|f_n'(s)|\le C\sum_{p\mid n}p^2 a_p e^{-2ps}\le C' n^2$. The mesh in $s$ is $n^{-1}\log(1+n/L)=(1+O(n/L))/L$, so the right-endpoint rule costs $O(n^3/L)$ up to the last sample. The remaining integral is $O(e^{-n})$. The uniform integral bound allows replacement of the mesh by $1/L$ and application of (25), proving (26). The number of sign iterations per choice is $O(n^2)$ since $r\le N$, $1-t_1\gg n^{-4}$ and $t_{nL}\ge e^{-n^2}$. The matrix dimensions and the bit lengths are substantial.

The terms of (26) are rational. The error bound for the omitted periods in (23) still uses their areas. The new construction resolves the conjugate pairing at each fixed stage without yielding a finite evaluation of its limit.

## 10. Exact checks

The [Python check](check_cycle_arrays.py) requires `python-flint`. It constructs the two bases and (12) by ordinary square reductions and tests their triangular structure through $n=7$. For $1\le n\le5$ it specializes $t=1/3$ and $-1/2$ and computes the parameter and phase multiplication matrices. It differentiates the orbit at fixed parameter coordinate, then along the periodic branch, to compute the reciprocal multiplier derivative independently. The ordinary traces reproduce both right-hand sides of (3). The script checks (15) on every basis pair, on these pairs multiplied by $c$ and on further powers of $c$, as well as (17), (19), (22) and the cyclic restriction. At $n=2$, $t=-1/4$ it also checks (24) in the three unmarked eigenspaces over $\mathbb Q(i)$, including the two nonreal parameters. These finite checks do not verify a limiting formula in Lean.
