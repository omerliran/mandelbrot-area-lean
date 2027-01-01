# Removing both Laurent prefixes with a fixed family of ray pairs

1 January 2027. Informal proof. In the notation of [Spread](Spread.md), we strengthen the distributed polynomial construction to an exact gap in **both signs**, with a power bound for the error. A single law of nonreal pairs suffices at each desired error exponent.

## 1. Result

Write $dm=dA/\pi$, $a=m(M)$, $\Psi(w)=w-1/2+\sum_{j\ge1}b_jw^{-j}$. Use the monic Faber polynomials $F_j$ and the operators $J,C$ of [Spread §2](Spread.md#2-the-two-operators). Thus $H_x=\sum_j x_j F_j/\sqrt j$ has derivative $Jx$ on $M$ and weighted positive and negative Laurent vectors $x,Cx$. The operators obey $C=C^*$ and $J^*J=I-C^2$. Put $B=Ce_1=(\sqrt j\,b_j)_{j\ge1}$. Write $P_m$ for restriction or projection to indices $1,\ldots,m$ and $T_m$ for projection to indices above $m$.

For every $0<\gamma<1/2$ there are positive integers $A,A',D_0$ as follows. For every $m\ge1$ and $D\ge D_0 e^{A m}$ there are two explicit real algebraic polynomials $H_i$ of degrees at most $D$. For $h_{i,j}=[w^j]H_i(\Psi(w))$ we have
$$
 \boxed{\begin{aligned}
       h_{i,j}&=0\qquad(|j|\le m),\\
       \sum_{j=1}^D j h_{i,j}h_{l,j}&=2^{A'm}\delta_{il},\\
       \|H_i'-1\|_{L^2(M,dm)}&=O_\gamma(D^{-\gamma}),\\
       2^{A'm}\delta_{il}-\sum_{m<j\le T}j h_{i,-j} h_{l,-j}
            &=1-\sum_{j\le T} j b_j^2+O_\gamma(D^{-\gamma})
                                    \quad(D\le T\le\infty).
 \end{aligned}}                                                     \tag{1}
$$
In particular the positive cross sum is exactly zero. Its negative counterpart tends to $-a$ even with cutoff $D$. There is **no power error claimed for convergence to $a$ at that finite cutoff**. Each squared derivative tends in $L^1(M)$ to one. This includes the full interiors of all attracting components. We do not use exceptional nullity. Taking $m=\lfloor\sqrt{\log_2 D}\rfloor$ and replacing $2^{A'm}$ by $2^{\lceil(\log_2 D)^{2/3}\rceil}$ works for all sufficiently large $D$ without choosing the constants in the recipe.

## 2. The landing input

Use [Gao and Zeng, Non-recurrent parameter rays of the Mandelbrot set, Theorem 1.1](https://arxiv.org/pdf/1512.08078#page=2), together with [the definition in §4](https://arxiv.org/pdf/1512.08078#page=4) and [the proof of Proposition 5.1 and Proposition 5.2](https://arxiv.org/pdf/1512.08078#page=6). Here is the precise implication. Suppose $\alpha$ is irrational and its forward doubling orbit stays a positive distance away from $\alpha$ after time zero. In particular it is non-recurrent in their sense. The parameter ray lands at $c$ with a locally connected dynamical Julia set, and the proof of Proposition 5.1 gives the lamination identity $\lambda(c)=\lambda(\alpha)$. If $\beta$ has the same itinerary for the partition at $\alpha/2,(1+\alpha)/2$ and neither orbit hits the partition endpoints, the itineraries have no sided ambiguity. The definition of $\lambda(\alpha)$ identifies $\alpha,\beta$. Since the dynamical Julia set is locally connected, they are the same dynamical landing class. The class of $\alpha$ lands at the critical value. Hence $\beta$ is also a characteristic angle and Proposition 5.2 gives the same **parameter** landing point. The lamination identity is useful here since the bare forward landing assertion does not identify a second angle. No claim concerning local connectivity of the entire parameter boundary is needed.

Use the following binary test for this partition. For $x=(b+y)/2,\ b\in\{0,1\}$ and $0\le y<1$, the label for membership of $x$ in $(\alpha/2,(1+\alpha)/2)$ equals
$$
        \mathbf1_{\{y>\alpha\}}\quad(b=0),\qquad
        \mathbf1_{\{y<\alpha\}}\quad(b=1).                         \tag{2}
$$
We will only use this away from the endpoints.

## 3. A high-dimensional family that works for both signs

Both projections in this construction have large dimension. Fix any integer $r\ge6$, put
$$
   t_*=1/2-2^{-r},\qquad L=r^2+1,\qquad h=2L+4 .
$$
We describe a pair of binary expansions simultaneously. Write letters for ordered digit pairs
$$
      A=(0,0),\quad B_0=(1,1),\quad R=(0,1),\quad S=(1,0),
            \qquad M_0=A B_0^{r-2}.
$$
Juxtaposition means concatenation. Start with the fixed prefix $M_0 R S^h$. It has length $r+h$ and places the two resulting angles $\alpha,\beta$ on either side of $t_*$ in
$$
        t_*-2^{-(r+h)}<\alpha<t_*<\beta<t_*+2^{-(r+h)} .
$$
For the infinite tail concatenate independent uniformly chosen words of the following type.
* Let $U$ be a concatenation of $r$ words of length $r-2$ in $R,S$, each starting with $R$ and ending with $S$. All the inner letters are free.
* Use either $R S\, M_0 R S^{r-1} U$ or $M_0 R S^{r-1} U\, R S$.

Each word has length $L$, with $L-4r$ independent free bits including the choice between the two forms. Their projections to either coordinate are all distinct. For the first coordinate the two forms start $010$ and $011$, and for the second their first bits are distinct. With the form fixed the other choices can be read from either word. Set
$$
                     d=(L-4r)/L=1-\frac{4r}{r^2+1}.
$$
Both marginal laws satisfy $\mu_i(I)\le C_r |I|^d$ by counting full blocks in any dyadic cylinder, then covering an arbitrary interval by at most two dyadic intervals of comparable length. Thus both angles are irrational almost surely. The dimension exponent can be chosen arbitrarily close to one.

### Why the two rays land together

For all positive shifts of either coordinate the resulting value stays uniformly away from the interval $[\alpha,\beta]$, and the side is given by comparison to $t_*$. In the random tail each coordinate has both a zero and a one in every full length-$L$ word. After any $r$ digits the next $2L$ contain both symbols. As $t_*$ lies on the dyadic grid of step $2^{-r}$, the distance to it is at least $2^{-(r+2L)}$. For positive shifts starting within the fixed prefix, the digits of $B_0$ give values at least $1/2$. At $R$ in the prefix the first expansion starts with zero and at least $r$ ones, the second with one. In $S^h$ the first begins with one. The second begins with zeros and even at the last such zero is bounded away below $t_*$, since the random tail begins in that coordinate with $0$ or $10$. This proves the separation and in particular non-recurrence.

It remains to verify equality of itineraries for the partition associated to $\alpha$. At any digit position the two current symbols agree just when the digits are equal and the two **following tails** are on the same side of $t_*$, or the digits differ and those tails are on opposite sides. This is the binary test of §2. A following tail is below $t_*$ just when its first digit is zero and its next $r-1$ digits are **not** all ones, since the dyadic word of $t_*$ is $0\,1^{r-1}$.

To check the rule exhaustively, consider the letter at the start of the following tails.

1. If it is $B_0$, the two tails are above $t_*$ and the preceding digits agree.
2. If it is $A$, a marker begins. The next $r-1$ letters are $B_0^{r-2} R$, so exactly one tail is below. The preceding letter is $R$ or $S$ (in fact $S$) whenever it exists.
3. If it is $R$ or $S$, its two current digits are opposite. The tails are on opposite sides unless the following $r-1$ letters are all the opposite letter of the pair $R,S$. Indeed a marker within this run begins with $A$ and prevents the all-ones test. The exceptional run occurs exactly at the $R$ immediately after $M_0$, where $S^{r-1}$ or $S^h$ follows. These are the starts just after $B_0$, so the preceding digits agree. Everywhere else the preceding digits differ. For clarity, no run of length $r-1$ occurs inside $U$ or across its subword boundaries, since the boundaries are $S R$. The extra $R S$ at either end of a word also creates no such run. Inside an already long string of $S$ letters no transition into another long run is possible.

This proves exactly the required equality for the two entire sequences. The landing result in §2 now implies common parameter landing almost surely. The two angles here need not be complex conjugates. No tuning or landing continuity assumption is used.

### Uniform triangles at every scale

The support in the plane of pairs $(\alpha,\beta)$ is an affine image of a self-similar compact set with common contractions $2^{-L}$. It is not contained in a line. Fixing the form of a word and changing one free letter of $U$ changes the coordinate pair by a nonzero vector parallel to $(1,-1)$. Switching the form changes the sum of the two coordinates. Indeed the contribution of the marker relative to digits with sum one is $-2^{-k}2^{-(r-2)}$ when the marker starts at position $k$ within that word, and $k=1$ or $3$. Keep the same infinite suffix in these comparisons. In particular the support contains a fixed nondegenerate triangle of sample points.

After $l$ full words are fixed, the resulting cylinder has diameter at most $2\rho_l$, mass $2^{-dlL}$ and contains three points whose triangle has area at least $c_r \rho_l^2$, where $\rho_l=2^{-r-h-lL}$. This is a scaled copy of the previous triangle. Every support point is in such a cylinder at each scale. These uniform triangles are the improvement over a single tuning, which has a fixed sum of its two angles.

## 4. Quantitative interpolation at both endpoint eigenvalues

Use the probability law of §3. For a real density $f$ set
$$
       k_j=\mathbb E\!\left[f
                    \frac{e(j\alpha)-e(j\beta)}{\sqrt j}\right],
                  \qquad e(x)=e^{2\pi i x}.
$$
The common landing, Faber expansion and the tail bound below give $k+C\bar k=0$. Thus $\Re k$ belongs to the $-1$ eigenspace and $\Im k$ to the $+1$ eigenspace.

For any $D\ge1$ the bounds are
$$
         \|k\|\le C_r\|f\|_2,\qquad
         \|T_D k\|\le C_r D^{-d/2}\|f\|_2 .                       \tag{3}
$$
Indeed bound either angle separately. For a dyadic scale $V$, apply the Fejér kernel with cutoff $4V$, divided by $V$, to dominate the sum of squared coefficients in $V\le j<2V$. Its absolute kernel is bounded by $C(1+V\|x-y\|_{\mathbb T})^{-2}$. Integration in either variable of the law of pairs is $O_r(V^{-d})$ uniformly in the other variable, by the marginal interval bound and dyadic annuli. Use $2|f(u)f(v)|\le |f(u)|^2+|f(v)|^2$ and sum the geometric series.

The key assertion is the existence of real linear maps $K_m^\pm:\mathbb R^m\to\ell^2$, for $m\ge1$, with
$$
 \boxed{\begin{aligned}
      P_m K_m^\pm &= I,\qquad CK_m^\pm=\pm K_m^\pm,\qquad JK_m^\pm=0,\\
      \|K_m^\pm\|&\le e^{C_r m},\qquad
                \|T_D K_m^\pm\|\le e^{C_r m}D^{-d/2}.
 \end{aligned}}                                                     \tag{4}
$$
Here $P_m$ in an output to $\mathbb R^m$ means restriction to the first $m$ entries. Neither the exponent of $D$ nor the constant $C_r$ depends on $m$.

Consider either all sines or all cosines. For real $v$ with $\|v\|_2=1$ write
$$
  P(t)=\sum_{j=1}^m v_j\,\frac{\operatorname{trig}(2\pi j t)}{\sqrt j},
                  \qquad Q(x,y)=P(x)-P(y).
$$
We need $\mathbb E |Q(\alpha,\beta)|^2\ge e^{-C_r m}$. First, for the first marginal of the law and any one-variable nonzero trigonometric polynomial $T$ of degree at most $m$,
$$
               \sup_{\operatorname{supp}\mu_1}|T|
                    \ge e^{-C_r m}\sup_{\mathbb T}|T|.              \tag{5}
$$
Factor $z^m T(t)$ in $z=e(t)$. For each root $v$,
$\int\log|e(t)-v|\,d\mu_1(t)\ge\log^+|v|-C_r$ by integrating the interval bound for small distances and using the trivial estimate for $|v|>2$. On the full circle $|e(t)-v|\le 2\max(1,|v|)$. There are at most $2m$ factors, proving (5) by averaging the logarithm.

Apply (5) to $P'$. Parseval gives a positive absolute lower bound on its full-circle sup norm. Thus some point $z_0=(x_0,y_0)$ of the support has $|\nabla Q(z_0)|\ge e^{-C_r m}$, using just the first partial derivative. On the plane both the gradient and the Hessian of $Q$ are bounded by $C m^2$ by Cauchy–Schwarz. Take a cylinder containing $z_0$ with $\rho_l\le c_r e^{-C_r m}/m^2$ and maximal such radius, decreasing $c_r$ if necessary. Then $\rho_l\ge e^{-C'_r m}$ because the scale ratio is fixed. For the triangle of §3 within this cylinder at least one edge has projection in the gradient direction of magnitude at least $c'_r\rho_l$ by its area and diameter. Taylor expansion about $z_0$ now gives a difference of $Q$ between two vertices of at least $c''_r\rho_l e^{-C_r m}$. Indeed the remainder is at most $C m^2\rho_l^2$ and can be absorbed by the scale choice. At one vertex $|Q|\ge e^{-C'''_r m}$. By the gradient bound this persists up to a factor two in a further cylinder of radius at least $e^{-C''''_r m}$. That cylinder has mass at least $e^{-C'''''_r m}$. This proves the desired Gram lower bound for both choices of trigonometric function.

Take $f$ in the span of the first $m$ coordinate differences of the desired sign and solve the Gram system to prescribe the corresponding prefix. Its $L^2$ and sup norms are bounded by $e^{C_r m}$ times the target norm, by the last lower bound. Inserting in (3) proves (4).

## 5. Exact cancellation and normalization in a finite algebraic polynomial

Define on $\ell^2$ the low-coordinate map $L_m v=(P_m v,P_m Cv)$. A right inverse with zero derivative is
$$
        R_m(u,v)=K_m^+\big((u+v)/2\big)
                         + K_m^-\big((u-v)/2\big).
$$
It has the same bounds as (4) after adjusting $C_r$. In particular the norm lost to truncation is at most $\delta=e^{C_r m}D^{-d/2}$.

Here is a finite recipe. Use the Gram systems from §4 with the expectations replaced by uniform lists of initial words. End each list entry with the same periodic admissible continuation. Take $\lceil 10\log_2 D\rceil$ independent words in each list entry (or integer bit lengths giving that many). All angles are rational and all trigonometric entries algebraic. There is no need for a landing assertion about these periodic approximants. In the Gram and rectangular moment matrices through degree $D$ the entrywise error is $O(D\,2^{-10L\log_2 D})$ by cylinder diameter and the derivative of each trigonometric factor. The operator errors cost at most another factor $O(D)$, and inversion and multiplication cost at most $O(D^2)e^{C_r m}$ by (4) and the Gram bound. In particular, for $D\ge D_0 e^{A m}$ with $A$ sufficiently large we obtain a finite algebraic operator $R^0_m$ within $D^{-2}$ of $P_D R_m$. To check the error, bound the rectangular matrix norms by $4D$, the two Gram inverse norms by $e^{C_r m}$ and twice that number, and use the inverse difference identity.

The finite entries $C_{ij}$ needed for $1\le i\le m,\ 1\le j\le D$ are algebraic by Laurent expansion of the Faber polynomials. We can therefore compute the exact correction
$$
               \widehat R_m=R_m^0 (L_m R_m^0)^{-1}.
$$
The inverse exists as $\|L_m R_m^0-I\|\le\sqrt2(\delta+D^{-2})$. Hence $L_m\widehat R_m=I$, $\|\widehat R_m\|\le e^{C_r m}$ and
$$
     \|J\widehat R_m\|\le C(\delta+D^{-2}),\qquad
        \|T_D C\widehat R_m\|\le C(\delta+D^{-2}).                 \tag{6}
$$
For the first estimate use $JR_m=0$ before correcting the finite map. For the second, $T_D CR_m$ is small by (4) with the negative summand sign changed, and $R_m^0-R_m$ is small as well. This avoids paying a second inverse cost in (6).

## 6. Two rows with the required Gram matrix

Apply (6) with $M_1=m+2$ in place of $m$. Set
$$
     x_0=e_1-\widehat R_{M_1} L_{M_1}e_1,\qquad
          y_i=\widehat R_{M_1}(e_{m+i},0)\quad(i=1,2).
$$
All three inputs have both gaps through $m$, norm at most $e^{C_r m}$ and support through $D$. The two entries in positions $m+1,m+2$ of $y_1,y_2$ form the identity. Thus the coefficient map on their span $Y$ in this basis has norm at most one.

Take $x_*$ to be $x_0$ minus its orthogonal projection onto $Y$. Put $N=2^{A'm}$ with $A'$ a sufficiently large positive integer so that $N>2\|x_0\|^2$. Choose two vectors $u_i$ in $Y$ with Gram matrix
$$
                 N I_2-\|x_*\|^2\mathbf1\mathbf1^T .
$$
This matrix is positive definite, so one may use Gram-Schmidt on the $y_i$ and a real algebraic Cholesky factor. Then $x_i=x_*+u_i$ have the prescribed Gram matrix $NI_2$. Their changes from $x_0$ are combinations of the $y_i$ with coefficients $O(\sqrt N)$. Thus by (6),
$$
       \|Jx_i-1\|+\|T_D(Cx_i-B)\|
             \le e^{C'_r m}D^{-d/2}.                              \tag{7}
$$
Here $A'$ depends only on $r$. Choose $r$ first with $d/2>\gamma$, then $A'$ as above, then $A$ sufficiently large that the right side is at most $D^{-\gamma}$ for $D\ge D_0 e^{Am}$. The alternative indexing after (1) works since $\sqrt N=D^{o(1)}$ dominates $e^{C_r m}$ there.

Take $H_i=H_{x_i}$. The constant coefficient is zero by the Faber convention. The mixed derivative inner product is $a+O_\gamma(D^{-\gamma})$ and the negative tail inner product above $T\ge D$ is $\|T_T B\|^2+O_\gamma(D^{-\gamma})$ by (7). Adding these proves (1). The error estimate at a finite $T$ compares two finite sums. It gives no faster estimate for their common residual tail to the full area.
