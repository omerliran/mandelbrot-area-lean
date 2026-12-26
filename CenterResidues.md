# An area series from residues along the critical orbit

This is an informal argument. The [exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean) is the Lean input that makes a sum over attracting components exhaustive. The calculation below needs only rational functions of the parameter, their poles and their residues. It also exhibits an arithmetic obstruction to evaluating the series by differential equations. A finite expression for the sum remains open.

## The recurrence

Use $f_c(z)=z^2+c$, $P_j(c)=f_c^{j+1}(0)$, $d_0=1$ and
$$
 d_j(c)=(f_c^j)'(c)=2^j\prod_{0\le i<j}P_i(c).
$$
The prime here differentiates in the dynamical variable. Set
$$
 S(t,c)=\sum_{j\ge0}\frac{t^j}{d_j(c)},\qquad
 L_n(c)=[t^n]\log S(t,c)
 =\frac1{d_n(c)}-\frac1n\sum_{k=1}^{n-1}\frac{kL_k(c)}{d_{n-k}(c)} .
 \tag{1}
$$
All operations are formal in $t$. For $n\ge1$ put
$$
 E_n=\sum_{b\ \mathrm{pole\ of}\ L_n}
     \operatorname{ord}^{\mathrm{pole}}_b(L_n)\,
                 |\operatorname{Res}_b L_n|^2 .
$$
The order in this formula is positive. Then
$$
 \boxed{\quad \frac{|M|}{\pi}=\sum_{n\ge1}E_n,\qquad
 F(1)=1-\sum_{n\ge1}E_n .\quad} \tag{2}
$$
The variable in $\sum E_n t^n$ counts the period times a Taylor index. It differs from the exterior index in [$F$](AtOne.md).

The [exact test](center_residues.py) uses python-flint 0.9.0 to check pole denominators, residues against direct multiplier inversion, and the reciprocal series through $n=9$. It works modulo whole center polynomials, without numerical root selection.

Each $E_n$ is real algebraic. In fact, for any positive rational weights $w_1,\ldots,w_N$ the degree satisfies
$$
 \left[\mathbb Q\left(\sum_{n=1}^N w_n E_n\right):\mathbb Q\right]
 \ \gg\ \frac{N^{1/4}}{\sqrt{\log N}}\qquad(N\to\infty).
 \tag{3}
$$
Consequently the series $\sum E_n t^n$ satisfies **no nonzero algebraic differential equation over $\mathbb C(t)$**. [Counting real centers](#much-faster-degree-growth-using-the-real-centers) improves (3) to a bound faster than every power of $N$. The argument does not require irreducibility of center polynomials. It gives no lower bound on the degree of the limiting value.

## Recovering a complete inverse multiplier from poles

Fix a parameter $b$ where the critical point has exact period $p$. Such parameters are the centers. Write $\alpha(c)$ for the multiplier of the continued cycle and $g_b$ for the inverse multiplier of the component with center $b$. We use the usual conformal parametrization by $|u|<1$ and write
$$
 g_b(u)=b+\sum_{m\ge1}u_{b,m}u^m.
$$
The principal parts of the rational functions in (1) are as follows.
* If $p\nmid n$, then $L_n$ is regular at $b$.
* If $n=pm$, then $L_n-1/(m\alpha^m)$ is regular at $b$. In particular $L_n$ has pole order exactly $m$, even when the residue vanishes.
* There are no other poles. For a polynomial $Q$ and $n=pm$,
$$
 \operatorname{Res}_b\big(Q'(c)L_n(c)\big)=[u^m]Q(g_b(u)).
 \tag{4}
$$
In particular $\operatorname{Res}_b L_{pm}=u_{b,m}$.

To see this, mark the cycle at the critical **value**. Put $F_c=f_c^p$ and continue $w(b)=b$ by $F_c(w)=w$. This is analytic by the implicit function theorem because $F_b'(b)=0$. Write $\beta=f_c^{p-1}(w)$ and $J=(f_c^{p-1})'(w)$. Then
$$
 w=c+\beta^2,\quad J(b)\ne0,\quad \alpha=2\beta J,\quad
 \beta'(b)=P_{p-1}'(b).
$$
Indeed $w'(b)=1$. The monic polynomial $P_{p-1}$ reduces modulo 2 to $\sum_{i=0}^{p-1} c^{2^i}$, with derivative 1, so all its roots are simple. Thus $\alpha$ is a local coordinate, with $\alpha'(b)=d_p'(b)$ where the last prime differentiates the parameter polynomial.

Set $x_k=F_c^k(c)$, $D_k=(F_c^k)'(c)$ and $e_r(x)=(f_c^r)'(x)$ for $0\le r<p$. For each fixed $k$ we have, as $\alpha\to0$,
$$
 x_k-w=-\frac{\alpha^{k+2}}{4J^2}(1+O_k(\alpha)),\qquad
 D_k=\alpha^k(1+O_k(\alpha)).
$$
This follows by starting at $c-w=-\beta^2$ and applying Taylor expansion at $w$ one iterate at a time. Every $e_r(w)$ is a unit. With $x=x_k$ the needed cancellation is
$$
 \begin{aligned}
 \frac1{d_{(k+1)p+r}}-\frac1{\alpha d_{kp+r}}
 &=\frac1{D_k e_r(x)}
     \left(\frac{e_r(x)}{F_c'(x)e_r(F_c(x))}-\frac1\alpha\right)\\
 &\longrightarrow\frac1{2d_r(b)} .
 \end{aligned}
$$
In detail, the factor $e_r(x)/e_r(F_c(x))=1+O(x-w)$ contributes an error $O(\alpha)$ after both divisions. The remaining difference of reciprocals is $-(F_c''(w)+O(\alpha))(x-w)/\alpha^2$. We have $F_b''(b)=2J(b)^2$ by differentiating the last squaring.

It follows that $(1-t^p/\alpha)S$ has coefficients holomorphic at $b$ with specialization
$$
 A_b(t)\frac{1-t^p/2}{1-t^p},\qquad
 A_b(t)=\sum_{r=0}^{p-1}\frac{t^r}{d_r(b)} .
 \tag{5}
$$
Taking its formal logarithm proves the principal-part assertions. Equation (1) excludes poles away from centers. For (4) change the coordinate in the residue to $u=\alpha(c)$, obtaining the residue of $(Q\circ g_b)'(u)/(m u^m)$. No uniform limit in $k$ is used.

As a second check on the cancellation, coefficient by coefficient one gets the simple-pole expansion
$$
 S(t,c)^{-1}=1-\sum_{p\ge1}\sum_{b:\operatorname{per}(b)=p}
 \frac{u_{b,1}}{c-b}\frac{t^p(1-t^p)}{(1-t^p/2)A_b(t)} .
 \tag{6}
$$
Indeed invert the regular series in (5), multiply by $1-t^p/\alpha$ and use the value at infinity. The finite polynomials $A_b$ also occur as reversed characteristic polynomials in [Buff, Epstein and Koch, Proposition 9.7](https://websites.umich.edu/kochsc/eigenvalues.pdf#page=25).

## Area and polynomial moments

Apply change of variables on each component and angular orthogonality on the unit disk. For $q=Q'$ this gives
$$
 \frac1\pi\int_M |q(c)|^2\,dA(c)=
 \sum_{n\ge1}\sum_{b\ \mathrm{pole\ of}\ L_n}
 \operatorname{ord}^{\mathrm{pole}}_b(L_n)
              |\operatorname{Res}_b(q L_n)|^2 .
 \tag{7}
$$
Indeed, for each $b$ the disk integral is the squared norm of $(Q\circ g_b)'$ with normalized area measure. It equals $\sum_{m\ge1}m|[u^m]Q(g_b(u))|^2$ by integration on smaller disks and monotone convergence. The component complement in $M$ is null. This proves (7) and then (2) with $q=1$.

The [uniform extension and growth estimate](MultiplierSheets.md) gives constants $R>1$ and $C$ with $|u_{b,m}|\le C R^{-m}|u_{b,1}|$ for every $b,m$. Hence for any integer $1\le P\le N$,
$$
 \sum_{n>N}E_n\le
 \frac1\pi\sum_{p>P}|H_p|+
 C^2\frac{|M|}{\pi}\sum_{m>N/P}m R^{-2m},
$$
where $H_p$ denotes the union of exact period $p$ components. This controls the Taylor truncation uniformly. The tail in the periods still matters.

The main and period-two inverses are $u/2-u^2/4$ and $-1+u/4$. Thus $E_1=1/4$ and $E_2=3/16$. To give the next term, take the unique real root $b$ of $C(X)=X^3+2X^2+X+1$. We get
$$
 E_3=\frac{15 b^2+9 b-4}{1472}.
$$
In fact $u_{z,1}=1/d_3'(z)=-(11z^2+26z+10)/184$ for each root $z$ of $C$. Sum the square of the real value and twice the product of the other two, using $C(b)=0$. The cubic is irreducible by the rational root test. The resulting value has degree three.

## Arithmetic separation of the labels

For each odd prime $p$, the vector $(u_{b,1},\ldots,u_{b,p-1})$ determines the period $p$ center $b$. Also $[\mathbb Q(b):\mathbb Q]\ge p$.

To prove this, work in a splitting field and reduce at one fixed prime above 2, using capitals $B$ for the reductions of centers. Distinct roots of $P_{p-1}$ have distinct reductions by the simple-root calculation. Write
$$
 T_i(X)=\sum_{h=0}^{i-1} X^{2^h}.
$$
Here $T_p(B)=0$, so $B^{2^p}=B$ by squaring and adding. The center of period one is 0 and $T_p(1)=1$. Thus $B$ belongs to $\mathbb F_{2^p}\setminus\mathbb F_2$, hence has degree $p$ over $\mathbb F_2$. Reducing the monic minimal polynomial of $b$ gives the degree bound.

For separation we need the local series beyond its constant term. Continue the marked periodic point through **zero** at parameter $b+\delta$, writing the solution as $z_b(\delta)$ with $z_b(0)=0$. The coefficients are algebraic integers since the derivative in the implicit equation at the base point is a unit, equal to $-1$. The same is true for
$$
 H_b(\delta)=2^{-p}\alpha(b+\delta)
 =\prod_{i=0}^{p-1} f_{b+\delta}^i(z_b(\delta)).
$$
Equality of the stated vectors at two centers implies equality of $H_b$ through degree $p-1$ by inversion of the translated series $g_b(u)-b$ in characteristic zero. Only then do we reduce the integral coefficients.

In characteristic two the marked-point equation becomes $z^{2^p}+T_p(\delta)=z$. The unique solution with zero constant term is $U(\delta)=\sum_{j\ge0}\delta^{2^j}$. It satisfies $U^2+\delta=U$. The $i$-th iterate is $U+T_i(B)$. Substituting $\delta=X^2+X$ gives
$$
 H_b(X^2+X)\bmod 2=\prod_{i=0}^{p-1}(X+T_i(B)).
$$
The coefficient $s$ of $X^{p-1}$ satisfies
$$
 s^2+s=\sum_{i=0}^{p-1}(B^{2^i}+B)=B.
$$
Thus the finite vector recovers $B$, which distinguishes all the labels.

## Degree of a positive sum

Let $a=\sum_{n=1}^N w_n E_n$ and $K=\mathbb Q(a)$, with $w_n$ positive rational. Let $L$ be the joint splitting field over $\mathbb Q$ of the center polynomials through $N$, and $\tau$ complex conjugation there. For $i=(b,m)$ with $p=\operatorname{per}(b)$ and $pm\le N$, put $u_i=u_{b,m}$ and $W_i=mw_{pm}$. Residues in (4) give $u_i\in\mathbb Q(b)$ with $\sigma u_i=u_{\sigma i}$ for $\sigma\in\operatorname{Gal}(L/\mathbb Q)$ acting on the center. All weights are invariant under this permutation.

We can track equality in the bound on conjugates exactly. Writing $\rho=\sigma\tau\sigma^{-1}$, we have
$$
 \sigma a=\sum_i W_i u_i u_{\rho i},\qquad
 \sum_i W_i |u_{\rho i}-\overline{u_i}|^2=2(a-\Re(\sigma a)).
 \tag{8}
$$
In particular $|\sigma a|\le a$ by Cauchy–Schwarz. If $\sigma$ fixes $a$, then $u_{\rho i}=u_{\tau i}$ for every $i$. By separation, $\rho b=\tau b$ for all centers of any odd prime period $p$ with $p(p-1)\le N$. Hence $\sigma$ sends each real center of such a period to a real center. All conjugates over $K$ of a real period $p$ center are therefore real.

Such a center $b$ exists since $P_{p-1}(-2)=2$ and $P_{p-1}(-1)=-1$, and the only smaller period dividing $p$ is 1. Let $e=[K:\mathbb Q]$, $k=[K(b):K]$. We have $p\le ek$. Write $\Delta$ for the discriminant of the monic minimal polynomial of $b$ over $K$. Its roots are distinct algebraic integers so $\Delta$ is a nonzero algebraic integer in $K$.

In the given embedding all $k$ roots lie in $[-2,1/4]$. Real parameters outside this interval escape, by the escape radius on the left and strict increase without a real fixed point on the right. In the Vandermonde determinant replace the monomials of degrees $0,\ldots,k-1$ by monic Chebyshev polynomials on that interval. The degree $j$ polynomial has norm at most $2(9/16)^j$, since the interval has length $9/4$. Hadamard's inequality and squaring give
$$
 |\Delta|\le (4k)^k(9/16)^{k(k-1)}.
$$
For every other embedding the roots still belong to $M$. There the monic degree $j$ polynomial
$$
 B_j(c)=\prod_{\ell:\ \text{bit }\ell\text{ of } j\text{ is }1}P_\ell(c)
$$
has norm at most $2^{\mathrm{wt}(j)}\le j+1\le k$, since $|P_\ell|\le2$ and $\mathrm{wt}(j)$ counts the ones in the binary expansion. This time Hadamard gives $|\sigma\Delta|\le k^{3k}$. The absolute norm of $\Delta$ is an integer at least 1, so
$$
 (k-1)\log(16/9)\le\log 4+(3e-2)\log k .
 \tag{9}
$$
If $k\le p$, we get $p\le ek\ll e^2\log p$. If $k>p$, monotonicity of $x/\log x$ for $x\ge3$ gives $e\gg p/\log p$. Taking a prime $p$ between $\sqrt N/2$ and $\sqrt N$ up to integer rounding by Bertrand's postulate proves (3).

## Why a differential equation would contradict this bound

Let $y(t)=\sum E_n t^n$. Suppose a nonzero polynomial in $t,y,\ldots,y^{(r)}$ with complex coefficients vanishes. The finitely many monomials in that relation have series with algebraic coefficients. Their linear dependence descends to a number field, since the coefficient rows have a finite basis over $\overline{\mathbb Q}$ and the same rank over $\mathbb C$. Choose a nonzero relation $P$ over a number field of least total degree in the jet variables. At least one partial derivative $P_{Y_i}$ evaluated on the solution is a nonzero series by minimality.

Write $A_i=P_{Y_i}(t,y,\ldots,y^{(r)})$, and let $h=\min_i(\operatorname{ord}_t A_i-i)$, ignoring zero series. If $y_{<n}$ is the truncation before degree $n$, Taylor expansion gives for all sufficiently large $n$
$$
 0=[t^{n+h}]P(t,y_{<n},\ldots,y_{<n}^{(r)})+
 E_n\sum_i ([t^{h+i}]A_i)\,n^{\underline i}.
$$
Here $n^{\underline i}=n(n-1)\cdots(n-i+1)$ and negative coefficient indices give zero. Indeed all terms quadratic in the tail have order at least $2(n-r)>n+h$. In the linear terms only $E_nt^n$ can contribute at the indicated order. The displayed multiplier of $E_n$ is a nonzero polynomial in $n$ since the falling factorials are independent. Thus after adjoining finitely many initial coefficients and the finitely many leading data, all further coefficients belong to the same number field. This contradicts (3).

This excludes in particular a hypergeometric or D-finite description of this generating function. It also excludes an algebraic differential equation after any termwise positive rational reweighting, by the same argument. It places no such restriction on [the exterior series](AtOne.md), whose coefficients are rational, or on a formula specific to the single value in (2).

## Which part of the sum survives a holomorphic trace?

There is an exact cancellation that matters when trying to evaluate (2) directly. At fixed period $p$, let $N_p$ be the number of centers and let $Q$ have degree $d$. Then
$$
 \sum_{b:\operatorname{per}(b)=p}\big(Q(g_b(v))-Q(b)\big)
 \quad\text{is a polynomial in }v\text{ of degree at most }\lfloor 2d/p\rfloor .
 \tag{10}
$$
Here is one way to see it. For generic $c$ form the product $D_p(c,v)=\prod_C(\lambda_C(c)-v)$ over exact period $p$ cycles, each counted once with its multiplier. Its coefficients are single valued off the finite exceptional set by permutation of cycles. Periodic points stay bounded over compact parameter sets by $|z|^2\le |c|+\max_{z'\in C}|z'|$ on a cycle. Thus the coefficients extend across that set and are polynomials by polynomial growth. The number of cycles is $2N_p/p$ since $\sum_{p\mid n}N_p=2^{n-1}$ and the generic number of fixed points of $f_c^n$ is $2^n$. The latter polynomial has simple roots already at $c=0$.

For $|c|$ large, every periodic point has modulus comparable to $|c|^{1/2}$ by the same bound and $z^2=f_c(z)-c$. Thus $|\lambda_C(c)|$ is comparable to $|c|^{p/2}$ for fixed $p$. So $D_p(c,v)$ has degree $N_p$ in $c$ with leading coefficient independent of $v$. Near $v=0$ its $N_p$ distinct roots are exactly $g_b(v)$, by local continuation at each center. Consequently
$$
 \prod_b\frac{c-g_b(v)}{c-b}=\prod_C(1-v/\lambda_C(c)).
$$
On taking a logarithm the coefficient of $v^j$ on the right is $O(|c|^{-pj/2})$ for $j\ge1$. Comparing the coefficient of $c^{-\ell}$ on both sides proves (10) for $Q(X)=X^\ell$, hence for polynomials.

For $Q(X)=X$ all period $p\ge3$ traces vanish. The orthogonal split into means and deviations in (2) therefore yields
$$
 \frac{|M|}{\pi}
 =\frac7{16}+
 \sum_{p\ge3}\sum_{m\ge1}\frac{m}{2N_p}
    \sum_{\operatorname{per}(b)=\operatorname{per}(b')=p}
                         |u_{b,m}-u_{b',m}|^2.
 \tag{11}
$$
Indeed the means account for just the main and period-two components, and the last sum uses ordered pairs. This isolates what is lost on replacing individual labels by holomorphic traces. A route via resultants would have to calculate the squared differences or an equivalent correlation of the labels.

## Much faster degree growth using the real centers

One can replace (3) by the stronger bound
$$
 \boxed{\quad [\mathbb Q(a):\mathbb Q]\ \ge\
 \exp\!\left(c_0\frac{(\log N)^2}{\log\log N}\right)\quad}
 \tag{12}
$$
for some absolute $c_0>0$ and all sufficiently large $N$. In particular no uniform polynomial bound in $N$ is possible. This argument uses [positive transversality at real centers](MandelbrotArea/PositiveCrossing.lean#L97) in addition to the earlier algebra. Here is a proof that accounts for the possible exceptions to the simplest prime counting argument.

The relation between real centers and the irreducible factors of the center polynomial modulo 2 is classical. See [Buff, Floyd, Koch and Parry](https://doi.org/10.5802/jtnb.1228) and the [necklace description by Baker, Chen, Li and Qian](https://arxiv.org/abs/2508.12924). We give the odd-period counts needed for the orbit argument below.

Let $r_p$ count real centers of exact period $p$. For odd $n$ we claim
$$
 \sum_{p\mid n}p r_p=2^{n-1}.
 \tag{13}
$$
For a real parameter $c$ count real fixed points of $f_c^n$ with **negative** dynamical derivative. They are simple roots of $f_c^n(x)-x$, so none can be lost locally except at derivative zero. In detail, a change of count requires a limiting fixed point with derivative $\le0$, by compactness on bounded parameter intervals. At every such point there is a unique real continuation by the implicit function theorem.

At $c=-2$ the parametrization $x=2\cos\theta$ gives $f_{-2}^n(x)=2\cos(2^n\theta)$. On each of the $2^{n-1}$ decreasing full branches in the $x$ coordinate there is exactly one fixed point, interior to the branch. No point outside $[-2,2]$ is periodic. At $c>1/4$ there are no real fixed points of any iterate. A zero of the dynamical derivative occurs only on a critical cycle of some exact period $p\mid n$. There are then $p$ continued fixed points of $f_c^n$ on that cycle with derivative $\alpha(c)^{n/p}$. At the center $b$ we have
$$
 \alpha'(b)=2d_{p-1}(b)P_{p-1}'(b)>0.
$$
The inequality is the theorem `center_positive` with index $p-1$. Since $n/p$ is odd, exactly $p$ negative derivatives disappear as $c$ increases through $b$. Counting all the changes gives (13).

For an odd prime $\ell$ and $k\ge1$ set $p=\ell^k$. Subtract (13) for $p/\ell$ from (13) for $p$ to get
$$
 p r_p=2^{p-1}-2^{p/\ell-1},\qquad
 v_\ell(r_p)=v_\ell(2^{\ell-1}-1)-1=:s_\ell .
 \tag{14}
$$
Indeed $p-p/\ell=(\ell-1)\ell^{k-1}$, and raising a number congruent to 1 modulo $\ell$ to the power $\ell$ raises the valuation of the difference from 1 by exactly one by binomial expansion. The loss $s_\ell$ is independent of $k$. We do not assume $s_\ell=0$.

Return to the splitting field $L$ used in (8) and choose a Frobenius element $\phi$ above 2. It acts on reductions by $B\mapsto B^2$. This uses the [existence of Frobenius elements for finite Galois extensions](https://kconrad.math.uconn.edu/math5230f12/handouts/frobeniuspf.pdf). Inertia is trivial here since all the roots of each $P_j$ have distinct reductions. If $p$ is **any odd period**, every period $p$ center has orbit length exactly $p$ under $\phi$. Indeed the degree $d$ of its reduction divides $p$. If $d<p$ then $T_p(B)=(p/d)T_d(B)=T_d(B)$ in characteristic two. Hence $B$ would be the reduction of a root of $P_{d-1}$. All these roots are roots of $P_{p-1}$ as well, contradicting distinctness of reductions in that polynomial. Conversely the $p$-th Frobenius power fixes the reduction and therefore the center.

Let $f$ be the length of the orbit of $a$ under $\phi$, so $f\le[\mathbb Q(a):\mathbb Q]$. The separation proof uses only oddness in the identity $s^2+s=B$. Thus (8) applied to $\sigma=\phi^f$ shows that $\phi^f$ permutes the real period $p$ centers whenever $p$ is odd and $p(p-1)\le N$. Its cycles on that set have length $p/\gcd(p,f)$. For $p=\ell^k$ this length divides $r_p$, so
$$
 v_\ell(f)\ge k-s_\ell .
 \tag{15}
$$

Set $D=\lfloor\sqrt N\rfloor$ and take all odd primes $\ell\le(\log D)/(2\log 2)$. For each choose $k$ maximal with $\ell^k\le D$. Since $\ell^{s_\ell+1}\le 2^{\ell-1}-1$,
$$
 \ell^{v_\ell(f)}\ge\ell^{k-s_\ell}>
 \frac{D}{2^{\ell-1}}\ge\sqrt D .
$$
There are $\gg\log D/\log\log D$ such primes by the elementary Chebyshev bound. Multiplying these coprime contributions proves (12).

The same reasoning applies, without a change of constants, to any finite positive rational weighting of the individual terms $m|u_{b,m}|^2$ in which the weight depends on $(p,m)$ and the support contains all odd prime powers $p\le\sqrt N$ and all $1\le m<p$ for those periods. No estimate on the sizes of the weights is necessary.

## The periodic orbit interpretation

The series in (1) is a Ruelle zeta function. See [Eremenko, Levin and Sodin, p. 3](https://arxiv.org/pdf/1707.03441#page=3), who credit Levin, Sodin and Yuditskii for the explicit formula in the real escaping case. In the present notation the identity, as a formal series over the parameter field, is
$$
 L_n(c)=\frac1n\sum_{x:f_c^n(x)=x}\frac1{(f_c^n)'(x)},\qquad
 S(t,c)=\prod_C\left(1-\frac{t^{\operatorname{per}(C)}}{\lambda_C(c)}\right)^{-1}.
 \tag{16}
$$
The product ranges over primitive cycles and $\lambda_C$ is their multiplier. Indeed the first sum with multiplicities is rational by symmetry. It is locally bounded away from centers even at collisions, because all periodic points stay bounded on compact parameter sets and the only vanishing multipliers occur on critical cycles. At a center of period $p\mid n$ the cycle contributes exactly $1/(m\alpha^m)$ after division by $n=pm$. The other terms remain bounded. This matches the principal parts proved above. Both sides vanish at infinity, proving the first identity. The second follows on expanding the logarithm.

There is also a direct link to the exterior conformal map $\Phi=\Psi^{-1}$. At an escaping parameter,
$$
 S(1,c)=\frac{c\Phi'(c)}{\Phi(c)}\, S(2,c).
 \tag{17}
$$
For a common truncation through $j=k$, the two sums are $P_k'(c)/d_k(c)$ and $2^kP_k(c)/(c\,d_k(c))$, respectively. Their ratio gives $cP_k'(c)/(2^kP_k(c))$. The first finite identity follows by differentiating $P_{k+1}=P_k^2+c$ in $c$. The second follows by subtracting the expressions at $k+1$ and $k$. Both infinite sums converge since the orbit escapes at double exponential speed. The second is nonzero, by the convergent product $\prod_{j\ge0}(1+c/P_j^2)$ with no zero factors. The locally uniform Green function limit $2^{-k}\log|P_k|\to\log|\Phi|$ gives convergence of the logarithmic derivatives by harmonicity, proving (17).

In particular as a **formal Laurent series at infinity** one has
$$
 \log\!\left(\frac{c\Phi'(c)}{\Phi(c)}\right)
 =\sum_{n\ge1}(1-2^n)L_n(c).
 \tag{18}
$$
For each Laurent coefficient this sum is finite since $\deg d_j=2^j-1\ge j$. Formula (18) gives a holomorphic combination of the same rational functions that encode the component areas. Recovering the squared magnitudes in (2) is a separate step.
