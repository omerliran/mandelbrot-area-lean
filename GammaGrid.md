# A finite Gamma grid for the area

Informal proof, 31 December 2026. We test a possible summation by separating the quadratic steps with a Mellin transform. In [CyclicBeta](CyclicBeta.md) the critical issue was the parameter diagonal in a closed cycle. Here an open critical orbit gives an exact product on a **finite** frequency grid with only algebraic arguments of Gamma. The number of different Gamma values needed through one stage is polynomial in the number of steps. The whole sum is a coefficient of a power of a single matrix.

We can do the limiting calculation exactly at low angular cutoff. This gives only the disk $|c|\le1/4$, even when keeping all radial frequencies. [AngularCutoff](AngularCutoff.md) proves the sharp distinction for the filter used here. The high cutoff limit in (4) is still a limit, outside the finite grammar of the area goal.

## 1. The finite expressions

Write $a=|M|/\pi$. For $n\ge24$ set
$$
 h=1/(n+2),\quad J=\lceil\log_2(n+2)\rceil,\quad D=J^2,\quad
 R=16(n+2)J,\quad L=2\pi R.
$$
Use any integer $0\le B\le n^2$ and the rational weights
$$
 \begin{aligned}
 d_B(k)&=\binom{2B}{B+k}/\binom{2B}{B},\\
 P_D(y)&=\frac1{(2D-1)!}\sum_{j=0}^{2D}
                 (-1)^j\binom{2D}j (y+D-j)_+^{2D-1},\\
 w(k,l)&=d_B(k)P_D(l/R)/P_D(0).
 \end{aligned}                                                       \tag{1}
$$
Here $x_+=\max(x,0)$. Index a finite matrix by $u=(k,l)$ with integers $|k|\le B$, $|l|\le RD$, and write $0$ for $(0,0)$. Define
$$
 \begin{aligned}
 t(u)^\pm &=h+\frac{i l/R\pm k}2,\qquad
 \gamma(x)=\frac{\Gamma(x^+)}{\Gamma(1-x^-)},\\
 \mathcal B(x,y)&=\frac{\gamma(x)\gamma(y)}{\gamma(x+y)},\\
 M_{u,v}(X,Z)&= w(k,l) X^k Z^l\,\mathcal B(t(u),2t(v)-t(u)).
 \end{aligned}                                                       \tag{2}
$$
Addition of pairs and scalar multiplication act componentwise. The symbols $+$ and $-$ on a pair indicate entries. The Gamma arguments have real parts congruent to $h,2h,1-h$ or $1-2h$ modulo half integers, so there are no poles. All powers in the matrix are integers.

Put $\mathbf e_0$ for the coordinate vector at index zero and $\mathbf1$ for the all-ones column. Form the number
$$
 \boxed{\displaystyle
  S_{n,B}=(2L)^{1-n}[X^0 Z^0]\ \mathbf1^{\mathsf T} M(X,Z)^n\mathbf e_0 .}     \tag{3}
$$
For example the coefficient extraction can be done with Laurent polynomials supported through $nB,nRD$ in the two variables. Only $O((B+1) RD)$ distinct Gamma values are needed, since $2v-u$ has both coordinates bounded by three times the index bounds.

**Theorem.** Each $S_{n,B}$ is real and positive. We have
$$
 \boxed{\begin{aligned}
   S_{n,B}\to a &\quad\Longleftrightarrow\quad B/\log n\to\infty,\\
   S_{n,B}\to 1/16 &\quad\text{if}\quad B=o(\log n).
 \end{aligned}}                                                       \tag{4}
$$
In particular one can use $B=D$ in the first line. In this case $O(n\log^5 n)$ different Gamma values suffice at step $n$. The [radial spacing theorem](RadialSpacing.md) gives the exact condition if $R$ is reduced. No problems of branch choice occur. Neither the arithmetic sizes nor the condition numbers of such an evaluation are bounded here.

## 2. The product transform

Use $dm=dA/\pi$ on the plane and $d^\times v=dm(v)/|v|^2$ on the punctured plane. In $v=e^{r+i\theta}$ this is $2\,dr\,d\theta/(2\pi)$. For a pair $x$ with integral difference put
$$
         [v]^x=|v|^{x^++x^-}e^{i(x^+-x^-)\theta}.
$$
The integer difference is called the spin. With independent complex variables $v_1,\ldots,v_n$ use
$$
        Y_0=1,\quad Y_j=1+v_jY_{j-1}^2,\qquad
            G(\mathbf v)=|Y_n|^{-4h}\prod_{j=1}^n |v_j|^{2h}.
$$
Write $t_j^\pm=h+(iy_j\pm k_j)/2$ with $k_j$ integral and $y_j$ real. Set $t_{n+1}=(h,h)$. We use the plus sign in the transform. Then
$$
 \int G(\mathbf v) \prod_j e^{i(k_j\theta_j+y_j r_j)}d^\times v_j
                  =\prod_{j=1}^n \mathcal B(t_j,2t_{j+1}-t_j).        \tag{5}
$$
Indeed set $z_j=v_jY_{j-1}^2$. This triangular change preserves multiplicative measure and is invertible off algebraic null sets, with $Y_j=1+z_j$. The integrals separate as
$$
   \int [z]^{t_j}[1+z]^{-2t_{j+1}}d^\times z
          =\int [u]^{t_j-1}[1-u]^{2t_{j+1}-t_j-1}dm(u),
       \qquad u=\frac{z}{1+z}.
$$
A scalar added to a pair acts on both components. The absolute values are integrable since the two real weights are $h,h>0$ and $2h<1$. This proves absolute integrability of $G$ as well. The last integral is the [complex beta formula](https://arxiv.org/pdf/1812.07341#page=4). We include a derivation for the exponents here in §7.

## 3. A positive integral for the finite grid

Let $X_j$ be independent real random variables with the common probability density proportional to
$$
              \left(\frac{\sin(x/2)}{x/2}\right)^{2D}
$$
with respect to $dx$, taking the limiting value at zero before normalization. Let $\Theta_j$ be independent with density $K_B$ as in [AngularCutoff](AngularCutoff.md#1-the-angular-cutoff), independent also of the $X_j$. The characteristic function of $X_j$ is $P_D(y)/P_D(0)$. Indeed $P_D$ is the density of a sum of $2D$ independent uniforms on $[-1/2,1/2]$, by inclusion-exclusion on the simplex and differentiation in its size. Its transform is the displayed even power. Fourier inversion gives the claim and $P_D(0)>0$.

With these variables the exact value of (3) is
$$
 \boxed{\displaystyle
 S_{n,B}=\int_{-L/2}^{L/2}\!\!2\,dr\int_0^{2\pi}\!\frac{d\theta}{2\pi}
 \ \sum_{\mathbf m\in\mathbb Z^n}\mathbb E G\left(
          (e^{r+L m_j+X_j+i(\theta+\Theta_j)})_{j=1}^n\right).}       \tag{6}
$$
For a direct proof periodize the independent log radii of $G$ with period $L$. The periodized function is integrable on the product of tori by (5). For Haar **probability** in each pair of coordinates its coefficients with positive exponent convention are $(2L)^{-n}$ times (5) at $y_j=l_j/R$. Averaging after the shifts multiplies them by $\prod_j w(k_j,l_j)$. The periodization of the radial density is continuous by its integrable power tail and has only finitely many Fourier terms by its characteristic function. The angular densities have finite series as well. Thus the averaged integral is a continuous trigonometric polynomial, with pointwise agreement even on the diagonal by direct integration against the finite series. Evaluating there and integrating enforces $\sum k_j=\sum l_j=0$ and introduces a factor $2L$. This is exactly the matrix path sum in (3) with final state zero. This proves (6), including strict positivity.

## 4. Discarding the repeated copies

We need a bound uniform in $n$, despite periodizing $n$ different variables. For fixed $r_j$ set $v_j=e^{r_j+i(\theta+\Theta_j)}$. We claim
$$
       \mathbb E_\Theta G(\mathbf v)
           \le C n^8 \exp\left(-\frac h2\sum_{j=1}^n |r_j|\right).    \tag{7}
$$
To prove this set $b_{n+1}=h$ and
$$
             b_j=h(1+\tfrac14\operatorname{sgn}(r_j)).
$$
In particular $0<b_j\le2b_{j+1}$. Use [AngularCutoff (3)](AngularCutoff.md#2-uniform-integrability-and-large-angular-cutoffs) at the last angle, then successively backwards, with $u=4b_{j+1}\le1/2$ and $H=2B+1$. The factor $\min(1,|v_jY_{j-1}^2|^{-4b_{j+1}})$ is at most $e^{-2b_j r_j}|Y_{j-1}|^{-4b_j}$. The cost of all the constants together is at most
$$
        (C H)^{\sum_{j=1}^n 4b_{j+1}}\le (C H)^5 ,
$$
using $(1-u)^{-1}\le e^{2u}$. To get the exponent in (7) one can use the sharper $H\le C\sqrt{B+1}\le C(n+1)$ for $K_B$, from the central binomial estimate. Alternatively integrate $\cos^{2B}(\theta/2)$ on $|\theta|\le (1+B)^{-1/2}$ to bound its normalizing factor below. This gives even $C n^5$. The remaining exponential in (7) follows on multiplying by the original weight in $G$, since $2(h-b_j)r_j=-h|r_j|/2$.

The radial law satisfies, for $\delta_n=J^{-1/4}$,
$$
          \Pr\{|X_j|>\delta_n\}=O_A(n^{-A})\qquad\text{for every }A>0 .
                                                                    \tag{8}
$$
Indeed its normalizing integral is at least $c/\sqrt D$ by the interval $|x|\le1/\sqrt D$. On $|x|\le4$ the absolute sinc is at most $e^{-c x^2}$ by Taylor expansion and compactness. Beyond four use $2/|x|$. Thus the exponent in the bound from the first region is at least $cD\delta_n^2=cJ^{3/2}$.

For $|r|\le L/2$ and a single radial perturbation $X$ define
$$
   U_m(r)=\mathbb E \exp\left(-\frac h2|r+Lm+X|\right).
$$
We have $U_0\le1$ and
$$
                  \sum_{m\ne0}U_m(r)\le C n^{-17}.                  \tag{9}
$$
On $|X|\le L/4$ use the geometric tails starting at $e^{-h L/8}=e^{-4\pi J}\le (n+2)^{-18}$. On the complementary event, the entire sum including $m=0$ is at most a constant for *every* $X$, by shifting to the nearest lattice point, then use (8). Hence all nonzero vectors in (6) together contribute at most
$$
                C L n^8\, n(C n^{-17})(1+C n^{-17})^{n-1}=o(1)
$$
by (7), independence and (9).

For the zero vector the exceptional event $\max_j|X_j|>\delta_n$ costs $o(1)$ by (7) and (8). Conditional on its complement, the expression is the integral in [AngularCutoff (1)](AngularCutoff.md#1-the-angular-cutoff), restricted to the log-radius interval, since $2nh=2-4h$. The omitted tails for that integral are $o(1)$ by the bounds in its §2. The conditioning event has probability tending to one. Thus (4) follows.

## 5. What the other copies do to the dynamics

There is a separate exact identity for the periodization, also at smaller $L$. For fixed $v_j$ replace them by $v_j e^{L m_j}$ and reindex by integers
$$
             u_0=0,\qquad u_j=m_j+2(u_{j-1})_+ .
$$
This is a bijection of $\mathbb Z^n$. Set
$$
  Z_0=1,\quad Z_j=e^{-L(u_j)_+}
                    +v_j e^{-L(-u_j)_+} Z_{j-1}^2 .
$$
In fact $Y_j=e^{L(u_j)_+}Z_j$ for the altered recurrence, exactly. Also
$\sum m_j-2(u_n)_+=-\sum |u_j|$. Thus with $q=e^{-2hL}$,
$$
   \sum_{\mathbf m} G\big((v_j e^{L m_j})_j\big)
       = \left(\frac{1+q}{1-q}\right)^n
                 \left(\prod |v_j|^{2h}\right)\mathbb E|Z_n|^{-4h},  \tag{10}
$$
where the $u_j$ are independent with probabilities $(1-q)q^{|u_j|}/(1+q)$ at the indicated integers. At zero use the ordinary map. At a negative integer the input term is suppressed, effectively restarting from one on bounded sets. At a positive integer the constant term is suppressed, giving a pure square in the large $L$ limit. There are no approximations in (10). The prefactor and the changes to the orbit both matter when reducing $L$.

## 6. Keeping all radial frequencies

The zero vector in §4 can also be studied without perturbing or discretizing the log radii. Take $X_j=0$ in AngularCutoff (1). In (3) replace each factor $w$ by $d_B(k_j)$, keep only the angular coefficient constraint and sum over $k_j$. Now integrate the product in (5) with $y_n=-\sum_{j<n}y_j$ against $\prod_{j<n}dy_j/(4\pi)$ in place of the radial sums and factor $(2L)^{1-n}$. This continuous formula gives exactly (1) of AngularCutoff. It converges absolutely for fixed $n\ge24$, and (4) holds with this formula as well.

Here are details of convergence. Put $b_j=2t_{j+1}-t_j$ and $b_0=2t_1$. The product in (5) is
$$
          \frac{\prod_{j=0}^n\gamma(b_j)}{\gamma(2h)}
                      \prod_{j=1}^n\frac{\gamma(t_j)}{\gamma(2t_j)}.
$$
For fixed spins $\gamma$ at real weight $\rho$ and frequency $y$ has modulus comparable to $(1+|y|)^{2\rho-1}$ by Stirling on vertical lines. All real parts here avoid the poles. Each last ratio therefore costs at most $C(1+|y_j|)^{-2h}$, allowing dependence on $n$ and the spins. Combine the first ratio with $\gamma(b_0)$ to bound the product by
$$
             C\prod_{j=0}^n(1+|z_j|)^{-1+2h},\quad
  z_0=2y_1,\quad z_j=2y_{j+1}-y_j,\quad y_{n+1}=0 .
$$
These coordinates satisfy $\sum_{j=0}^n z_j=\sum_{j=0}^n 2^j z_j=0$. They have rank $n-1$ on $\sum y_j=0$ by backward substitution. Thus any $n-1$ of them are independent, since two missing entries are determined by the displayed constraints. For each choice of $n-1$ entries keep just their factors raised to the power $(n+1)/(n-1)$. These products are integrable by the independent variables and $(1-2h)(n+1)/(n-1)>1$. Their geometric mean is the full product, proving the bound by Hölder.

To justify pointwise evaluation, first shift the independent log radii by independent smooth probability densities supported on $[-\delta,\delta]$. In the ratio coordinates $r_j-r_n,\theta_j-\theta_n$ the integral over the shared radius and angle defines an integrable function by (5) at zero frequencies. Its transform is (5) on the zero-sum constraints, by changing variables. The averaged value at the origin follows by Fourier inversion of the shift densities in those variables, with an extra product of characteristic functions bounded by one. Send $\delta\downarrow0$ by the last absolute estimate. On the physical side for fixed $c$ use continuity away from $Y_n=0$ and (4) of AngularCutoff for uniform integrability, since the last angle has a density. The bounds near zero and infinity there are uniform for small $\delta$. This proves the continuous formula.

For instance one might try to evaluate the Gamma product using only the completely radial term $k_1=\cdots=k_n=0$. This term tends to $1/16$ also in the finite formula. The sum of all remaining terms at the larger bandwidth therefore tends to $a-1/16$. The exact evaluation of those coupled terms is open.

The joint filters of [AngularCutoff §§5–7](AngularCutoff.md#5-necessity-for-other-positive-filters) work on the same grid. Replace the product of the $d_B(k_j)$ in the path expansion by the joint Fourier coefficient at $(k_j)_j$ for the usual negative-exponent coefficient convention. Indeed the averaging in (6) uses $\exp(-i\sum k_j\Theta_j)$. For the real even filters of §6 there is no sign distinction. The estimate in (7) can use $C n^{10}$ for $B\le n^2$ by the one-coordinate density bound $2B+1$ and conditioning in reverse order. For the signed case apply it under the normalized modulus as in AngularCutoff §7. This still gives $o(1)$ after (9). For the polynomial built from AngularCutoff (8) the extra coefficients are finite sums of products of the displayed $c_k$, divided by the squared norm of the retained polynomial, using only the finite grammar.

The [exact checks](check_gamma_grid.py) cover the radial polynomial weights, (10), the spin and frequency constraints in the matrix expansion and the finite Gamma recurrence used in §7. They keep the beta factors formal and do not test the area limit.

## 7. The beta factor

For completeness write $a,b$ for two pairs in a single integral of §2, each of real weight $h$. We prove
$$
             \int [z]^{a-1}[1-z]^{b-1}dm(z)
                  =\gamma(a)\gamma(b)/\gamma(a+b).                  \tag{11}
$$
Consider first opposite spins $m\ge0$ and $-k\le0$, writing $A=a^-$ and $B=b^+$. The integrand is
$$
         z^m(1-\bar z)^k |z|^{2A-2}|1-z|^{2B-2}.
$$
Use the ordinary Laplace integrals for the absolute powers, with parameters $u,v>0$ and weights $u^{-A}v^{-B}/(\Gamma(1-A)\Gamma(1-B))$. Fubini holds by taking absolute values first, since the original absolute values are integrable. The exponential factor is
$$
 e^{-(u+v)|z-(1-x)|^2-\lambda x(1-x)},\qquad
                   \lambda=u+v,\quad x=u/\lambda.
$$
In the centered Gaussian only equal powers of the centered variable and its conjugate contribute. At equal power $j$ the moment of the centered exponential with measure $dm$ is $j!/\lambda^{j+1}$. Thus after integration in $z$ the factor multiplying $e^{-\lambda x(1-x)}$ is
$$
  \sum_{j=0}^{\min(m,k)}
    (-1)^j\binom mj\binom kj j!\,\lambda^{-j-1}
                           (1-x)^{m-j}x^{k-j}.
$$
Now $du\,dv=\lambda\,d\lambda\,dx$. The $\lambda$ integral gives $\Gamma(1-A-B-j)[x(1-x)]^{A+B+j-1}$, valid as $\Re(1-A-B-j)\ge1-2h>0$. The last integral in $x$ is the ordinary beta integral with parameters $B+k,A+m$. The result is
$$
   \frac{\Gamma(1-A-B)\Gamma(B+k)\Gamma(A+m)}
        {\Gamma(1-A)\Gamma(1-B)\Gamma(A+B+m+k)}
       \sum_{j=0}^{\min(m,k)}
          \frac{(-m)_j(-k)_j}{j!(A+B)_j}.
$$
Here $(x)_j$ denotes the rising factorial. The finite sum is $(A+B+k)_m/(A+B)_m$. For example expand $(1-x)^m$ against a beta density with parameters $s,A+B-s$ in the convergence region and continue the finite rational identity to $s=-k$. Using the Gamma recurrence gives (11).

For nonnegative spins $m,k$ take $A=a^-, B=b^-$. The polynomial is $z^m(1-z)^k$, so only the value at the Gaussian center remains. This gives just the prefactor of the last display, which is exactly (11) for these spins. The remaining cases follow by exchanging factors or interchanging both pairs' entries via $z\mapsto\bar z$. Swapping one pair changes its $\gamma$ by $(-1)^{\mathrm{spin}}$ by reflection, so the signs cancel in the ratio.
