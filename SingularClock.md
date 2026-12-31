# Gaussian singular logarithms for binary multiplication

31 December 2026. Informal. We prove a version of [the critical multiplier transition](CriticalOrder.md) valid at **every parameter**, with a bounded integrand and no appeal to boundary nullity. Write $f(z)=z^2+c$, $X_j=f^j(0)$, $D=2^n$, $g(c)=G_M(c)/2$, $a=m(M)$ and $dm=dA/\pi$.

In the algebra $f^n(z)=b$ let $A_n(b)$ denote multiplication by $z$ on the basis
$$
          V_i(z)=\prod_{j<n} f^j(z)^{\epsilon_j(i)},\qquad 0\le i<D,
$$
with $\epsilon_j$ the bits of $i$, low bit first. Put
$$
       H_n(b)=\prod_{j<n}f^j(A_n(b)),\qquad H_0(b)=(1).
$$
The corresponding matrices for the cyclic algebra $f^n(z)=z$ will be $M_n$ and $C_n$ respectively. Both $H_n$ and $C_n$ multiply by $(f^n)'/D$. The entries of $C_n,H_n(0)$ are in $\mathbb Z[c]$ of degree at most $n$, since each factor is affine by binary carries. Use ordinary Euclidean singular values in the given basis.

For a matrix $Y$ of size $D$, let $S_u(Y)=2D^{-1}\operatorname{Tr}(I+uY^*Y)^{-1}$ for real $u>0$. Then
$$
 \boxed{\displaystyle
    S_1(C_n)\ \longrightarrow\ \mathbf1_M(c)\quad\text{everywhere},
       \qquad \lim_{n\to\infty}\int_{|c|<3} S_1(C_n)\,dm(c)=a.}       \tag{1}
$$
Each integrand is a rational function of real coordinates, between zero and two with no real-plane poles. For $u\ne1$ only the value at $c=0$ changes, to $2/(1+u)$. For $H_n(0)$ instead the limit of $S_u$ is $\mathbf1_M$ with the correction $1/(2^p-1)$ added at every center of exact period $p$. The integrals are unchanged in the limit.

We also allow weighting columns by
$$
      W_n e_i=e^{q(n-2\sum_j\epsilon_j(i))}e_i,\qquad q\ge0
$$
fixed. For $q>0$, $S_u(C_n W_n)$ converges to $\mathbf1_M$ everywhere for every $u>0$. The proof gives a Gaussian limit for log singular values and an explicit positive lower bound on its variance. The key steps are an independent-block estimate and a triangularization using the critical orbit.

## 1. Two estimates on laws

Use $W_2$ for quadratic Wasserstein distance on the line. For invertible matrices let $\ell(X)$ denote the law of the log of a uniformly chosen singular value. We use
$$
         W_2(\ell(XY),\ell(X))\le\|\ell(Y)\|_2,                       \tag{2}
$$
where the right side is the root mean square. For a proof write $Y=e^K U$ with $K$ Hermitian, $U$ unitary. Along $X e^{tK}$ the derivatives of the ordered singular logarithms at simple spectrum are the diagonal entries of $K$ in a right singular basis. Indeed differentiate the squared singular values using $e^{tK} X^* X e^{tK}$. Their log singular speeds have mean square bounded by the normalized trace of $K^2$. For $X$ with distinct singular values there are only finitely many exceptional times in $[0,1]$ by analyticity of the discriminant. Integrate on the remaining intervals and use continuity. Approximate general invertible $X$ by such matrices. This proves (2) by coupling in sorted order.

If the rank fraction of $X-Y$ is at most $\eta$, the two singular distribution functions differ by at most $\eta$, by min-max. For the log lists lying in $[-K,K]$ this gives
$$
                  W_2(\ell(X),\ell(Y))\le 2K\sqrt{\eta}.             \tag{3}
$$
Indeed the sorted coupling has mean absolute difference equal to the integral of the absolute difference of distribution functions, at most $2K\eta$, and the pointwise difference is at most $2K$. Without a bound on the lists the distribution function estimate itself remains true, including zero singular values.

## 2. Joining independent blocks

Fix $R>0$, $|c|\le R$. As in [BinaryPencil §2](BinaryPencil.md#2-a-square-root-bound-for-the-logarithms), choose $b$ from two fixed large real numbers four apart so that $|X_j-b|\ge1$ for every $j$. Keep it fixed at all lengths. Once the orbit enters either unit disk, its subsequent moduli are larger than both disks. We recall the estimates proved there,
$$
 \|\ell(A_k(b))\|_2\le C_R,\qquad
 \|\ell(A_k(b))\|_\infty\le C_R k\log(2k),\qquad
 \|\ell(H_k(b))-kg\|_2\le C_R\sqrt k .
$$
Also $\mathbf E\ell(H_n(b))=ng+O_R(1)$ by the determinant,
$$
 \mathbf E\ell(H_n(b))=\sum_{k=1}^n 2^{-k}\log|X_k-b|.
$$
By (2) the root mean square bound for the centered product persists on appending $W_n$, with extra cost $q\sqrt n$ and unchanged mean. In what follows constants can also depend on fixed $q$. Write $Y_n$ for the centered law of $\ell(H_n(b)W_n)$, $v_n$ its variance. If $n=l+r$ with $l,r>0$, then
$$
             W_2(Y_n,Y_l*Y_r)\le C_R\log(2n),                      \tag{4}
$$
where $*$ denotes independent addition.

Indeed compare $H_n(b)$ with the tensor product of $H_l(b)$ on the low bits and $H_r(b)$ on the high bits. Append the tensor column weights on both sides. Delete from each the $h=\min(l,\lceil 8\log_2(2n)\rceil)$ factors just before the cut. The factors commute within each product. A factor starting at bit $j$ acts as $A_{n-j}(b)$ on the high bits from there on, or the shorter version in the tensor product. Each deletion costs $O_R(1)$ by (2) on the left, using adjoints and moving the commuting factor to the far left. For the retained factors, the high side agrees and the one starting at $j<l-h$ agrees unless bits $j,\ldots,l-1$ are all one. By telescoping the product the difference has rank fraction at most $2^{-h}$, zero if $h=l$. Both retained lists are bounded by $C_R n^2\log(2n)$ in absolute value, by the norm and inverse norm bounds. Thus (3) costs $O_R(1)$. Centering both laws only decreases the distance. This proves (4).

## 3. The variance and the Gaussian limit

By the reverse triangle inequality for root mean squares, (4) yields
$$
               |v_{l+r}-v_l-v_r|\le C_R\sqrt n\log(2n).
$$
Consequently $2^{-j}v_{2^j n}$ converges for each $n$, by summing the errors with equal halves. The limit is additive in $n$ by the same inequality at rescaled lengths. Hence it equals $n\tau(c)^2$ for some $\tau(c)\ge0$, with
$$
            \left|\frac{v_n}n-\tau(c)^2\right|
                        \le C_R\frac{\log(2n)}{\sqrt n}.             \tag{5}
$$
Any two admissible $b$ give the same variance limit. Delete the last $\min(n,\lceil8\log_2(2n)\rceil)$ factors for the two boundary values, using the same rank estimate as above for the rest. This costs $O_R(\log(2n))$ in $W_2$. In particular $\tau$ is continuous. On each of the two closed sets of parameters where a given choice of $b$ is admissible, (5) is uniform convergence of continuous functions. These closed sets cover the disk and the limits agree on their intersection.

We claim that, with $Z$ standard normal,
$$
       W_2\left(\frac{\ell(H_n(b)W_n)-ng}{\sqrt n},\ \tau(c) Z\right)
                                             \longrightarrow 0.     \tag{6}
$$
Partition into blocks of length $L$ and at most one shorter remainder. Replace $Y_n$ by the sum of independent centered block variables. To bound the cost, pair blocks successively in a binary tree, carrying any unpaired final node to the next level. At level $j\ge1$ every pair has total length at most $2^j L$, and there are at most $2n/(2^j L)+1$ pairs. Apply (4) independently at that level. The differences in the couplings are centered, so the squares of the costs add. Summing the costs over levels and dividing by $\sqrt n$ gives a bound
$$
                C_R\sum_{j\ge1}
                     \frac{\log(2^{j+1}L)}{\sqrt{2^j L}}
                         \le C'_R\frac{\log(2L)}{\sqrt L}.
$$
Here $2^j L\le 4n$ on the levels used, for $n\ge L$. For fixed $L$ the independent sum divided by $\sqrt n$ tends to a normal of variance $v_L/L$ by the ordinary central limit theorem, also in $W_2$ by convergence of second moments. The remainder has negligible second moment after division. Let $L\to\infty$ and apply (5). Replacing the exact mean by $ng$ costs $O_R(1/\sqrt n)$. This proves (6), including possible zero variance. The convergence is uniform on $|c|\le R$ for admissible $b$. For fixed $L$ the centered block laws have fixed finite list size with entries in a bounded interval. The normalized independent sum is a contraction in $W_2$ for centered input laws by independent coupling. Hence the ordinary central limit convergence is uniform on this compact family by a finite net, using continuity of standard deviation in $W_2$.

## 4. The critical orbit in a block triangularization

Suppress $b$ and write $T_n(d)=(A_n-dI)H_n$ with $A_0=(b)$. In low bit order, even indices first, put $B=A_{n-1}-cI$, $H=H_{n-1}$. Direct multiplication gives
$$
      A_n=\begin{pmatrix}0&B\\I&0\end{pmatrix},\quad
      H_n=\begin{pmatrix}0&BH\\H&0\end{pmatrix},\quad
      T_n(d)=\begin{pmatrix}BH&-dBH\\-dH&BH\end{pmatrix}.            \tag{7}
$$
The $n-1$ higher bits each keep their own column weights. Put $s(d)=(e^{2q}+|d|^2 e^{-2q})^{1/2}$. Multiply $T_n(d)W_n$ on the right by the following block unitary, with scalar entries understood to multiply the identity,
$$
 \frac1{s(d)}\begin{pmatrix}
      e^q & d e^{-q}\\ -\bar d e^{-q}&e^q
 \end{pmatrix}.
$$
The result is lower triangular in blocks with diagonal
$$
              s(d)\,T_{n-1}(c)W_{n-1},\qquad
              s(d)^{-1}T_{n-1}(f(d))W_{n-1}.
$$
Indeed the top right vanishes and the lower right uses $B-d^2I$. For $H_nW_n$ interchange column blocks to obtain diagonal $e^{-q}T_{n-1}(c)W_{n-1}$ and $e^q H_{n-1}W_{n-1}$.

The singular logarithms of an invertible block triangular matrix majorize the concatenated singular logarithms of the diagonal blocks. The product of the largest $k$ singular values is the norm on the $k$th exterior power, at least the norm of each diagonal tensor block there, with equality for the determinant at full size. Thus iterating the displayed reductions gives a lower bound for the variance from the scalar diagonal list.

Here is the uniform random path to a diagonal entry. State $0$ denotes $H$, state $j\ge1$ denotes $T(X_j)$. Start at state $0$ and make $n$ fair independent choices. Each step records one log factor.

* At zero either jump to $1$ recording $-q$, or stay at zero recording $q$.
* At $j\ge1$ either reset to $1$ recording $\log s(X_j)$, or advance to $j+1$ recording $-\log s(X_j)$.
* At the end add $\log|b-X_j|$ for state $j\ge1$, zero for state zero.

Set $h_0=0$, $h_j=2^jg$ for $j\ge1$. Add $h_{\rm next}-h_{\rm current}-g$ to each step. The modified log factors have conditional mean zero, with values $\pm(g-q)$ at zero and
$$
      \pm r_j,\qquad
      r_j=\log s(X_j)-(2^j-1)g
$$
at state $j\ge1$. These are bounded by $C_R$ by the escape estimate, as is the terminal term minus $h_{\rm final}$. After $k$ steps state $0$ has probability $2^{-k}$ and state $j$ has probability $2^{-j}$ for $1\le j\le k$. By orthogonality the variance per step therefore tends to $\sum_{j\ge1}2^{-j}r_j^2$. The bounded terminal defect has no effect on this limit. Consequently
$$
        \boxed{\displaystyle
                 \tau(c)^2\ge\sum_{j\ge1}2^{-j}
          \left(\tfrac12\log(e^{2q}+|X_j|^2e^{-2q})-(2^j-1)g\right)^2 .}
                                                                    \tag{8}
$$
On $M$ this is at least $q^2$ and for $q=0$ it is at least $\log^2(1+|c|^2)/8$. At escape $r_j\to g-q$ by telescoping $\log|X_{j+1}|-2\log|X_j|=o(1)$. In particular for $q=0$ the bound is positive away from zero in the whole plane.

## 5. The cyclic product at every parameter

Let $\Pi$ be composition with $f$ on the cyclic algebra, a permutation of the bits. Then
$$
      C_n W_n=\left(\prod_{0\le j<n}\Pi^j M_n\Pi^{-j}\right)W_n .
$$
Order the factors so the largest $j$ are on the far left. Replace $M_n$ throughout by $A_n(b)$ for the good boundary. This changes rank fraction by at most $n/D$, since multiplication by $z$ differs only in the last column. The replacements need not commute.

Delete the $h=\min(n,\lceil8\log_2(2n)\rceil)$ leftmost factors. This costs $O_R(h)$ in $W_2$ on log lists by (2). For each remaining $j$, the rotated $A_n(b)$ agrees with $f^j(A_n(b))$ except on columns with bits $j$ through $n-1$ all one, by the carry rule. Comparing to $H_n(b)W_n$ with the last $h$ factors deleted therefore costs rank fraction at most $2^{-h}$. Reinsert those factors in the good product at $W_2$ cost $O_R(h)$.

The rank bounds control distribution functions directly, even for singular matrices with log value $-\infty$. Thus the log list of $C_nW_n$ centered at $ng$ and divided by $\sqrt n$ has the weak limit $\tau(c)Z$ from (6) for every $c$, with the comparison uniform on compact disks in Lévy distance. For $g>0$ the unscaled singular values go to infinity in probability. For $g=0$ and $\tau>0$ their laws tend to $\tfrac12\delta_0+\tfrac12\delta_\infty$ on the compactified positive half-line. By (8) this handles all points except possibly $c=q=0$. There $C_n$ multiplies by $z^{D-1}$ modulo $z^D-z$. Its columns are $e_{D-1}$ followed by $e_1,\ldots,e_{D-1}$, so all but two singular values are one. This proves the cyclic claims, using the test function $2/(1+u x^2)$ and dominated convergence for the integral.

In fact, for fixed $q>0$ we have the uniform profile on every compact parameter disk,
$$
 S_u(C_nW_n)=
          2\mathcal N\left(-\frac{\sqrt n\,g(c)}{\tau(c)}\right)+o_R(1),
                                                                    \tag{9}
$$
where $\mathcal N$ is the standard Gaussian distribution function and the term is zero for $g>0$ and $\tau=0$. Take a neighborhood of $M$ with $\tau\ge q/2$ by continuity. There uniform weak comparison gives uniform comparison of distribution functions by the bounded Gaussian densities. For the test function, sandwich by thresholds $e^{\pm n^{1/4}}$ with an error tending to zero. Outside that neighborhood use uniform tightness of the normalized lists and a positive lower bound for $g$.

## 6. Why the zero terminal value sees the centers

For fixed $h<n$ replace the first $n-h$ factors (indices $j<n-h$) in $H_n(0)$ by their good-boundary versions on all $n$ bits. Put these factors on the left. This costs rank fraction at most $2^{-h}$ by the carry rule. On the right remains $H_h(0)$ on the high bits. We compare the resulting product to the tensor product of $H_{n-h}(b)$ on the low bits and $H_h(0)$ on the high bits, with column weights on both products.

From both prefixes delete the $k$ factors immediately before the cut, moving them to the far left within the commuting prefix. Take fixed $k<n-h$. Each deletion costs at most $C_R$ in root mean square when coupling the sorted log lists and setting the difference of two $-\infty$ entries to zero. Indeed (2) for multiplication on the left by an invertible matrix has this extension to a singular right factor. Approximate the latter by invertible matrices and retain only the corresponding largest singular values, as the ranks before and after multiplication coincide. The retained prefixes agree up to rank fraction $2^{-k}$ by the same telescoping argument across the cut as in §2.

For fixed $h,k$, the deletion costs disappear after dividing by $\sqrt n$. In the tensor product, the normalized log law tends to the normal of (6) with the rank fraction of $H_h(0)$ as its mass, plus the missing mass at $-\infty$. Indeed the finite high-bit list is fixed and the low-bit limit is (6). The comparison errors in distribution functions from rank changes are at most $2^{-h}+2^{-k}$. Let $k,h$ go to infinity to obtain the asserted law with the limiting rank fraction.

To compute it, multiplication by $(f^h)'/2^h$ modulo $f^h$ has rank equal to the number $N_h$ of distinct roots of $f^h(z)=0$. At a root of multiplicity $m$ the derivative vanishes to order $m-1$, giving rank one on the local factor. Each backward step has two distinct preimages except over the critical value $c$. Thus $N_0=1$ and
$$
              N_h=2N_{h-1}-\mathbf1_{\{X_h=0\}} .
$$
The missing fraction tends to zero except at centers of exact period $p$, where it tends to $\sum_{l\ge1}2^{-lp}=1/(2^p-1)$. The atom at $-\infty$ comes from actual zero singular values since their fractions have this same limit. Applying the test function to the remaining part therefore gives the stated center correction, also for the weighted columns. At $c=0$ the zero fraction alone tends to one.

## 7. The bilinear identity

Use $J e_i=e_{D-1-i}$ for bit complementation. Then
$$
      (JH_n(b))_{ij}=D^{-1}\sum_{f^n(y)=b} V_i(y)V_j(y).             \tag{10}
$$
In fact the bilinear form given by the coefficient of $V_{D-1}$ in a product modulo $f^n(z)-b$ has matrix $J$. At the low site, a product retaining bit one must initially have exactly one copy there. Thus no carry can enter the next site and the same reasoning applies at every site. The coefficient equals the leading monomial coefficient at degree $D-1$ of the remainder. Lagrange interpolation therefore gives (10) on simple roots since $H_n$ multiplies by $(f^n)'/D$. Polynomial continuation gives all parameters.

The [rational checks](check_singular_clock.py) compare the binary products with monomial quotients, the triangular step and the rank formula. For the remaining evaluation, (7) splits the singular trace of $H_n$ into contributions from $H$ and $BH$. The second needs the relative singular directions of $B$ and $H$. Their commutation gives the determinant of the product but does not diagonalize its Hermitian square in a common orthonormal basis. Equations (1) and (9) do not yet evaluate the integrated trace in closed form.
