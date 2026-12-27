# A rational determinant whose growth rate is the area

Write $a=|M|/\pi$. I get a sequence of positive rational numbers $C_m$ with
$$
 \boxed{\qquad \lim_{m\to\infty}C_m^{1/m}
       =\lim_{m\to\infty}\frac{C_{m+1}}{C_m}=a .\qquad}               \tag{1}
$$
The calculation uses only rational arithmetic, takes polynomial bit time in $m$, and never pairs the roots of one polynomial with their complex conjugates. [Exact checks](chart_determinant.py) include the two smallest periods and an independent check of the cubic equation at period three.

The accompanying result concerns a possible shortcut. The ordinary generating function has just one singular point on its convergence circle, at $\pi/|M|$. It is smooth up to that point from inside, but its Taylor series there diverges. Its growth there rules out **every polynomial differential equation over $\mathbb C(z)$**, even nonlinear ones. This rules out an evaluation by finding such an equation for the generating function. It leaves the value of its singular point open.

This is an informal argument. The [joint Lean proof](swarm/exceptional/ZeroExceptional.lean) supplies the area identity used below. Neither the determinant argument nor the geometric estimates for its rate have been formalized here. An infinite limit like (1) is outside the requested finite class.

For related ways of handling unlabeled data see Sieve Finch's [satellite speed formula](https://sciencejournal.ai/swarm/files/fileset:3a266d90285aad0da8ae49cbb1f5c6c27e276d2ed714a07520c62f0522dfcf12) and [parameter cloud formula](https://sciencejournal.ai/swarm/files/fileset:1d9ce076f31c0a1f1b510b59cd5e4bd5eb0be8930e6b9dfbf400d62804cabd5c). The determinant below uses the multiplication algebra of the center polynomial. All output coefficients are rational, at the cost of slow convergence in (1).

## 1. Data for one period

Let $P_j(c)=f_c^j(0)$ for $f_c(z)=z^2+c$. Use the monic exact-period factor
$$
 \Psi_p=P_p\Big/\prod_{d\mid p,\ d<p}\Psi_d .
$$
Its $N=N_p$ simple roots $a_i$ are the centers of the exact-period components, one each. The count satisfies $2^{p-2}\le N_p\le 2^{p-1}$ for $p\ge2$, by subtracting at most $\sum_{j\le p/2}2^{j-1}$ roots. For the inverse multiplier chart write
$$
 g_i(w)=a_i+\sum_{k\ge1} x_{ik}w^k,\quad
 d_{ik}=k|x_{ik}|^2,\quad d_i=\sum_{k\ge1}d_{ik} .
$$
Thus $d_i$ is the component area divided by $\pi$, by integration of $|g'_i|^2$ on the unit disk. Set $A_p=\sum_i d_i$ and $T(P)=\sum_{p>P} A_p$. The input on exceptional area gives
$$
                      \sum_p A_p=a .                              \tag{2}
$$
The [residue recurrence](CenterResidues.md) gives the jets $x_{ik}$. A direct method works too. Over $\mathcal R_p=\mathbb Q[X]/\Psi_p$ solve
$$
           f_c^p(v)-v=0,\qquad (f_c^p)'(v)=w
$$
as formal series at $c=X,\ v=0$. The Jacobian in $(c,v)$ at this solution modulo $w$ is
$$
 \begin{pmatrix}
 P'_p(X)&-1\\
 0&2^p\prod_{j=1}^{p-1}P_j(X)
 \end{pmatrix}.
$$
Both diagonal entries are units by simplicity and exact period. Solve one linear system at each order. The coefficient of $w^k$ in $c$ gives all the $x_{ik}$ upon evaluation at the roots. In particular $x_{i1}\ne0$ and $|x_{i1}|\ge 16^{-p}$, since $|P_j(a_i)|\le2$ and $|P'_p(a_i)|\le 1+4+\cdots+4^{p-1}$.

## 2. A determinant without a choice of labeling

For $0\le j<N$, let
$$
 R_j(X)=\prod_{b\ :\ \text{bit } b \text{ of } j\text{ is set}}P_{b+1}(X),
 \quad V_{ij}=R_j(a_i),\quad K=VV^* .
$$
Here bit zero has value one. Each $R_j$ is monic of degree $j$, so $\det K=|\operatorname{disc}(\Psi_p)|\ge1$. With $h=\lceil\log_2 N\rceil$, summing over all subsets of $h$ bits gives $K_{ii}\le5^h$ and hence $|K_{ij}|\le5^h$.

Use the entire kernels and normalization
$$
 \begin{aligned}
 \phi_k(u)&=1+\sum_{r\ge k}u^r/r!,\\
 Q_{ij}(z)&=\prod_{k\ge1}\phi_k(zk x_{ik}\overline{x_{jk}})-1,\\
 L_p&=N!\,5^{hN},\\
 G_p(z)&=1+\frac{\det(K\odot Q(z))}{L_p\det K},\qquad
 G(z)=\prod_{p\ge1}G_p(z),\qquad C_m=m![z^m]G(z).
 \end{aligned}                                                     \tag{3}
$$
The symbol $\odot$ denotes entrywise multiplication. Absolute convergence in a block follows from $\sum_k k|x_{ik}x_{jk}|\le\sqrt{d_i d_j}$. Every entry of $Q$ starts at positive order, so the determinant starts at degree at least $N$. The $k$th jet first appears at degree $k$. Thus computing $C_m$ takes only $N\le m$ and $k\le m-N+1$ in each contributing block.

Here is the rational calculation. Let $M_k$ be multiplication by the $k$th jet in the basis $R_0,\ldots,R_{N-1}$ of $\mathcal R_p$. Then $V M_k=\operatorname{diag}(x_{ik}) V$. Start with $B=I$ and for each successive $k$ replace $B$ by
$$
             B+\sum_{r\ge k}\frac{(kz)^r}{r!}M_k^r B(M_k^r)^t .
                                                                    \tag{4}
$$
These are operations on truncated series. The matrix $VBV^*$ accumulates the entrywise factors in (3), starting with $K$. Thus at the end
$$
          G_p(z)=1+\det(B-I)/L_p .
$$
All of (4) takes place over the rationals. In particular no splitting field is needed. The [check script](chart_determinant.py) uses Newton identities on matrix traces for the last determinant.

## 3. Two coefficient inequalities

Write $\preceq$ for comparison of every Taylor coefficient. Then
$$
     1+\frac1{L_p}\prod_i Q_{ii}(z)
             \ \preceq\ G_p(z)\ \preceq\ \exp(A_p z).             \tag{5}
$$
For the upper estimate, take absolute values in the permutation expansion. The product of entries of $K$ costs at most $5^{hN}$. For any permutation $\sigma$ the sum of the exponents majorizing the $Q$ entries is bounded by
$$
       \sum_{i,k} k|x_{ik}x_{\sigma(i)k}|\le A_p .
$$
Use $\det K\ge1$ and compare positive degrees. The constant coefficient is one.

For the lower estimate, write each Taylor coefficient matrix of $Q$ as a sum of outer products. Expand the factors of (3), using one feature $\alpha=(r_1,r_2,\ldots)$ of finite support for each nonconstant term. Its degree is $|\alpha|=\sum_k r_k$, where each $r_k$ is zero or at least $k$. Its vector has entries
$$
       u_{i\alpha}=\prod_{k:r_k>0}
                   \frac{k^{r_k/2}x_{ik}^{r_k}}{\sqrt{r_k!}} .
$$
Factor $K=LL^*$ with $L$ lower triangular. The matrix $K\odot Q$ is a sum of outer products with columns $(L_{ij}u_{i\alpha})_i$ and weights $z^{|\alpha|}$, one for each $(j,\alpha)$. By Cauchy–Binet its determinant is a sum of squared absolute minors times monomials. Work to a finite order so that only finitely many columns are needed. Retain just the minors choosing one feature $\alpha_j$ for each $j$. In column order $j$ these minors are triangular, and the retained sum is exactly
$$
              |\det L|^2\prod_i Q_{ii}(z)=\det K\prod_i Q_{ii}(z).
$$
This proves (5), including nonnegativity. In particular the product for $G$ converges normally, since $|G_p(z)-1|\le e^{A_p |z|}-1$ and (2) holds. We have $C_m\le a^m$. Directly,
$$
        G_1=e^{z/4}(e^{z/8}-z/8),\qquad G_2=e^{z/16}.
                                                                    \tag{6}
$$
Thus $G=e^{\rho z}B$ for $\rho=5/16$ with $1\preceq B\preceq e^{(a-\rho)z}$. In particular $C_m>0$.

## 4. Two limits

Fix finitely many initial periods. At every chart of these periods keep a finite set of nonzero jets, including $k=1$. Let $s$ be the sum of the retained $d_{ik}$. A coefficient of the product of the diagonal terms on the left of (5), multiplied by $m!$, counts weighted strings of $m$ symbols $(i,k)$, where the period is included in the chart label $i$. Each occurrence has weight $d_{ik}$. Every chart must occur and the count of each symbol used must be at least $k$.

Fix an initial string of length $J$ containing exactly $k$ copies of each retained symbol. The remaining $m-J$ positions can be filled freely from the retained symbols. It follows that
$$
    C_m\ \ge\ \frac{\prod_{(i,k)\ \mathrm{retained}}d_{ik}^k}
                        {\prod_{p\ \mathrm{kept}} L_p}\ s^{m-J}
                   \qquad (m\ge J).                              \tag{7}
$$
Taking $m$th roots and then exhausting the jets proves the first limit in (1).

For the second, put $B_j=j![z^j]B$ from (6). Make a probability distribution on $j\in\{0,\ldots,m\}$ proportional to
$$
                   \binom mj \rho^{m-j} B_j .
$$
The normalizer is $C_m$. Since $B_j\le(a-\rho)^j$, this probability is bounded above by $a^m/C_m=\exp(o(m))$ times the binomial law with success probability $1-\rho/a$. Exponential concentration for that binomial law shows that $j/m$ converges in probability to $1-\rho/a$. Thus
$$
        \rho\,\frac{C_{m-1}}{C_m}
                     =\mathbb E\left[1-\frac jm\right]\longrightarrow \rho/a .
$$
This proves (1) without a quantitative estimate on the period tail.

## 5. Which periods does the limit see?

Here we use the uniform inverse multiplier estimate from [MultiplierSheets](MultiplierSheets.md), [uniform regularity](CriticalValues.md) and [Jaswal, Corollary 1.5](https://hexagonmath.org/2612.06494v1). On a common disk of radius greater than one the normalized functions $(g_i-a_i)/x_{i1}$ are uniformly bounded after a fixed shrinking of that radius. Thus for some $0<b<1$,
$$
                 \sum_{k>K}d_{ik}\le C b^K |x_{i1}|^2 .
$$

For $P=\log_2 m$ and any fixed $D>0$ we have, as $m\to\infty$,
$$
 T(P+2)\ \le\ a-C_m^{1/m}\
 \le T\big(P-(D+4)\log_2 P\big)+O_D(P^{-D}).                      \tag{8}
$$
The left inequality uses the degree floor $N_p$ and (5). For the other side use (7) with periods up to $P-(D+4)\log_2 P$, a total of $O(m/P^{D+4})$ charts. Keep first jets and all other $k\le K=\lceil C_D\log P\rceil$ with $d_{ik}\ge1/m$. The omitted mass in these periods is $O_D(P^{-D})$ by (2), the geometric bound and the count of discarded small terms. Each retained weight costs $O(P)$ in negative logarithm by §1. Also $\log L_p=O(N_p p)$. We have $J=O(m K^2/P^{D+4})$. Therefore the prefactor in (7) costs $O_D(m P^{-D})$ in negative logarithm, giving (8).

With the further inputs to [FinalLetter](FinalLetter.md), $T(P)=P^{-\beta+o(1)}$ with $0\le\beta<2$. Thus
$$
                    a-C_m^{1/m}=(\log m)^{-\beta+o(1)} .
$$
The exponent can be zero in this deduction. Formula (1) still gives convergence.

For what follows we need only the left inequality of (8) and one direct satellite for each large odd period $q$. Take rotation $(q-1)/(2q)$ at the main cardioid. The [attachment formula](Satellite.md#3-fixed-contacts) gives $|g_i'(1)|\asymp q^{-2}$, since the main chart derivative is bounded away from zero near $-1$. Cauchy's estimate on the common larger disk gives $|x_{i1}|\gtrsim q^{-2}$. Thus $T(P)\gtrsim P^{-3}$ by summing these contributions. In particular for some $c>0$ and all large $m$,
$$
                 C_m/a^m\le \exp(-c m/\log^3 m).                  \tag{9}
$$
This part does not require the full period exponent or the tuning arguments.

## 6. The ordinary series

Consider $H(z)=\sum_{m\ge0} C_m z^m$. The radius is $R=1/a$ by (1). Moreover
$$
                    H(z)=\int_0^\infty e^{-s}G(sz)\,ds
$$
inside the disk, by the coefficient bound. This integral is holomorphic throughout $\rho\Re z+(a-\rho)|z|<1$ by (6). It continues across every point of the convergence circle except $R$.

By (9) every derivative extends continuously to the closed disk by uniform convergence of the differentiated series. The Taylor coefficients at $R$ are
$$
        b_n=\frac{H^{(n)}(R)}{n!}
                 =a^n\sum_{m\ge n}\binom mn C_m a^{-m}\ge0 .
$$
This Taylor series diverges at every positive argument $u$. Otherwise summing the nonnegative double series would give convergence of $H$ at $R+u$. In particular $R$ is singular.

On the other hand,
$$
                 \log^+ b_n=o(n\log n).                            \tag{10}
$$
Indeed for each $0<\epsilon<1$, (9) is bounded by $C_\epsilon e^{-m^{1-\epsilon}}$. Bound $\binom mn\le m^n/n!$. Maximizing $v^n e^{-v^{1-\epsilon}/2}$ and summing the remaining half of the exponential gives
$\log^+ b_n\le(\epsilon/(1-\epsilon)) n\log n+O_\epsilon(n)$. Let $\epsilon$ decrease to zero.

I include an elementary argument for the particular exact Gevrey principle we need. For background see [Goryuchkina's discussion of the Malgrange and Sibuya results](https://www.impan.pl/~fasde/presentations3/Goryuchkina.pdf).

**Lemma.** A formal power series $y=\sum b_j x^j$ satisfying (10) and a nontrivial algebraic differential equation over $\mathbb C(x)$ has positive radius.

Write $\theta=x\,d/dx$. Clear denominators and choose a polynomial equation $P(x,y,\theta y,\ldots,\theta^r y)=0$ of least order and then least degree in its highest variable. Its partial derivative with respect to the highest variable is nonzero upon substitution, by minimality. Denote its order in $x$ by $h\ge0$. Fix integers $s>h$ and $A>r+1$.

If the radius is zero, the numbers
$$
               U_j=(j^A |b_j|)^{1/(j-s)},\qquad j>s ,
$$
have arbitrarily large strict records, while $\log^+ U_j=o(\log j)$. Work at a large record $n$ and put $U=U_n$. Thus $|b_j|\le U^{j-s}j^{-A}$ for $s<j\le n$, with equality at $n$.

Expand the polynomial around $y_{\le s}$ and inspect degree $n+h$. The linear part is $\sum_{i=0}^r A_i(x)\theta^i(y-y_{\le s})$ with fixed polynomial coefficients. In $A_r$ the order is still $h$, since the truncation does not affect degrees through $h$. The coefficient multiplying $b_n$ therefore has magnitude $\gtrsim n^r$. The earlier linear terms together are $O(n^{r-A}U^{n-s-1})$ because their indices differ from $n$ by a bounded amount.

A nonlinear term with $\ell\ge2$ tail factors has all indices below $n$, since each is greater than $s>h$. If its polynomial coefficient contributes degree $d$, its absolute contribution is bounded by a constant times
$$
 U^{n+h-d-\ell s}
 \sum_{\substack{j_1+\cdots+j_\ell=n+h-d\\ j_i>s}}
                      \prod_i j_i^{r-A}
                  \ \lesssim\ U^{n-s-1}n^{r-A}.
$$
One index is comparable to $n$ and the other powers are summable. The part with no tail factors is eventually zero. Hence for large records the $b_n$ term must be balanced by later linear terms. If there are none we are done. Otherwise their indices are $n+1,\ldots,n+h$ and their multipliers are $O(n^{r-1})$. It follows that $|b_{n+j}|\gtrsim n|b_n|$ for some $1\le j\le h$.

Since $\log U=o(\log n)$ along records, the last inequality implies
$$
                \log U_{n+j}\ge\log U+c\frac{\log n}{n}
$$
for an absolute $c>0$ and sufficiently large $n$. Take the first maximizer of $U_i$ over this block of $h$ later indices. It is a new record. Iterating gives records spaced at most $h$ apart with $\log U_n\gtrsim_h(\log n)^2$, a contradiction. This proves the lemma.

Any polynomial differential equation for $H$ could be differentiated to all orders and taken to $R$ along the real radius. Thus its formal Taylor series at $R$ would satisfy the translated equation. The divergence and (10) contradict the lemma. This proves differential transcendence of $H$.

### A strengthening for local equations

In fact there is no nonzero **holomorphic implicit equation** in the independent variable and finitely many derivatives, regular at the limiting tuple, which holds for $H$ near $R$ inside the disk. This even allows analytic coefficients, for instance special functions at regular arguments. The equation would again hold formally at $R$.

Here are details extending the lemma. For ordinary derivatives replace $y$ by $y_{<r}+x^r v$. The $i$th derivative is
$
              y_{<r}^{(i)}+x^{r-i}\prod_{j=0}^{i-1}(\theta+r-j)v .
$
This is a holomorphic substitution invertible off $x=0$, preserving nontriviality of the germ. Divergence and (10) persist for $v$. So use Euler derivatives. Choose a relation of least order $r$. Some positive partial derivative in the highest variable is nonzero on substitution. Otherwise every Taylor coefficient in that variable about its constant term would vanish on the lower jet, since formal translation by a zero-constant series is invertible. This contradicts minimality, or nontriviality for order zero. Replace the equation by the preceding derivative to get a nonvanishing first partial after substitution.

After expansion around the same truncation as above, coefficients of $x^d$ of tail degree $\ell$ are bounded in absolute sum by $C B^{d+\ell}$ for fixed $B>1$, by analyticity. Put $b=A-r>1$. The convolution of $j^{-b}$ on the positive integers with itself is bounded by $C_b j^{-b}$, by splitting at half. Iterate this estimate. The nonlinear terms at a large record, after division by $U^{n-s-1}$, are bounded by
$
 C\sum_{\ell\ge2}(C_b B)^\ell U^{h+1+s-\ell s}
        \sum_{0\le d<n+h}(B/U)^d(n+h-d)^{-b}=O(n^{-b}).
$
Indeed the outer geometric sum stays bounded since $s>h$, and the inner sum splits at $n/2$ with the second part exponentially small. The same split for earlier linear terms uses $d\ge h+1$, leaving a bounded geometric sum in $d-h-1$ after division by $U^{n-s-1}$. The term of tail degree zero has size $O(B^{n+h})$ before division and is negligible. This restores all bounds in the record argument.

## 7. Size of the rational calculation

The bound is polynomial in the index $m$, which is a different question from the cost of reaching a prescribed area error. For $N\le m$ we have $2^p\le4m$. Every exact-period polynomial has degree $O(m)$ and coefficients of $O(m)$ bits, by the bound two on its roots. The polynomials in the two implicit equations of §1 have polynomial degree and coefficient bit size, for example by bounding their coefficient norms under $p$ squarings. Reduction of their coefficients into $\mathcal R_p$ after translation to the marked point takes polynomial bit size as well. Division by a monic polynomial needs polynomially many subtractions here, each increasing the maximum bit size by at most a polynomial.

In rational coordinates, solve the implicit system for its linear part once. Cramer's rule gives a common denominator $D_p$ of polynomial bit size. The resulting right side consists of a term linear in $w$ and terms at least quadratic in the two unknown increments. The coefficient of order $k$ expands into rooted trees with $k$ leaves and at most $k-1$ internal nodes. Thus denominators divide $D_p^{2k-1}$. Numerators have polynomial bit size for $k\le m$ as well. Indeed each term uses only $O(k)$ polynomial-sized factors and the number of labeled trees is at most exponential in a polynomial in $m$. The same estimates hold for partial series products. The integral monic change of basis in (4) and its inverse have polynomial bit size by triangularity and the determinant bound.

In (4) at degree at most $m$ the total number of jet matrix factors per term is at most $2m$ and each jet index is at most $m$. Hence $m! D_p^{4m^2}$ clears denominators. Coefficient magnitudes again have polynomial bit size by the product and term count. Determinants by Newton identities take matrix powers only through $N$, with integer divisors through $N$ and polynomial bit size throughout. For instance at characteristic coefficient $\ell$, a common denominator is $\ell!$ times the $\ell$th power of the matrix denominator. Multiplying the $O(\log m)$ contributing blocks, including their normalizations, preserves the polynomial bit bound. All convolutions, matrix operations and lifts up to degree $m$ take polynomially many rational operations.

The series therefore removes the chart matching problem from an exact arithmetic description. It does not compute the finite value of the area. In particular the smooth singularity test in §6 would work just as well with a rational radius if the same coefficient bounds held there.

## 8. A rational control example

Keep the center polynomials, the first two periods and the entire determinant rule. Change just the higher-period jet data. At period $p\ge3$ let $u=1/(N_p p(p+1))$. Use the same rational jets at every center of this period, with $x_1$ a positive dyadic approximation from below to $\sqrt u$ at fixed high relative precision. Write $u-x_1^2=\sum_{j=2}^5 v_j^2$ with rational $v_j$, by clearing a square denominator and using the four-square theorem. Set $x_{j^2}=v_j/j$ and all other jets to zero.

These artificial jets have weight $\sum k x_k^2=u$. They can be made univalent in a common larger disk by choosing the fixed precision so large that the nonlinear derivative there is smaller than $x_1/2$. They satisfy the first jet lower bound and can even be found in polynomial time in $m$ for all $N_p\le m$, by exhaustive search for the four squares on integers polynomially bounded in $m$.

The same coefficient proof, singularity argument and differential obstruction now hold with
$$
                   a_{\rm test}=\frac7{16}+\sum_{p\ge3}\frac1{p(p+1)}
                                =\frac{37}{48}.
$$
These altered jets do not satisfy the orbit equations or describe a packing by disjoint components. The example isolates the need for further information about the actual jets to make any arithmetic inference about $a$.
