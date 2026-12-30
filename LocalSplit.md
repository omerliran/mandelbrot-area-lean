# A local test for recurrences after Hankel transformations

Informal proof, December 30, 2026. The [scalar p-curvature formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PCurvature/EquivalentForms/Variants.lean#L28-L36) in `constantterm/gln` asks for a fixed linear differential equation over the integer polynomials and enough polynomial solutions modulo every sufficiently large prime. The original area series fails the first test by [a Lean theorem](MandelbrotArea/Obstruction.lean). The question here is what happens **after forming determinants, ratios and extrapolants**. We do not rely on the validity of any theorem from that repository.

Write $\Phi$ for the exterior map, normalized at infinity, $\Psi(w)=w+b_0+\sum_{n\ge1}b_n w^{-n}$ for its inverse, and
$$
   A_n=[c^{-1}]\Phi(c)^n=-n b_n,\qquad
   w_n=n b_n^2=A_n^2/n,\qquad
   S_n=\sum_{j=1}^n w_j,\qquad S_0=0.
$$
Thus $S_n\to 1-|M|/\pi$. Call a sequence recurrent here if it satisfies a nonzero linear recurrence with polynomial coefficients in the integer index on a tail. This is the P-recursive property. A fixed linear polynomial ODE for an ordinary generating function implies such a recurrence by coefficient extraction.

* Any fixed size Hankel determinant of the consecutive $w_n$ fails this recurrence test. So does the sliding version of the quotient involving the second power and the cube of the first in [Rational Hankel](RationalHankel.md), whenever its denominators are eventually defined.
* The fixed-order Shanks transforms of the actual partial sums fail the test whenever defined on a tail. A bounded modification defined at **every** index converges to the desired endpoint and still fails the test, for every positive fixed order.
* For nonlinear expressions that genuinely use one or more partial sums, §5 rules out even a fixed finite state with a rational update. §6 gives determinant tests for that hypothesis. The argument does not rule out growing matrix sizes, a nonlocal summation or a finite expression for a single number.

## 1. Separating one index in an eventual identity

Use any finite list of distinct integer shifts $j$. Suppose
$$
                      P(n,(w_{n+j})_j)=0                             \tag{1}
$$
for all sufficiently large $n$, where $P$ is a polynomial over $\mathbb C$. Fix one shift $j_*$ and an index $n_0$ in that tail, with every $n_0+j$ positive. Suppose
$$
  v_2(n_0+j_*)\ne v_2(n_0+j)\quad(j\ne j_*),\qquad w_{n_0+j_*}\ne0.
$$
Then, **at this very index**, (1) is a polynomial identity in a free variable replacing $w_{n_0+j_*}$, with all the other evaluations unchanged.

To prove the assertion we can use rational coefficients. Expand the finitely many constants of $P$ in a basis of their rational span. Since all arguments in (1) are rational, every rational component gives its own eventual identity on the same tail.

### Splitting the binary valuations

Take $h_j=v_2(n_0+j)$ and $d_j=2^{h_j+1}-1$. Restrict to an arithmetic progression through $n_0$ fixing these valuations and the residues $e_j=(n+j+1)\bmod d_j$. For a common positive step $H$ divisible by that modulus write $n=n_1+Hu$, with $n_1$ **any** index of the restricted tail. Take $H$ divisible by all $d_j$ and $u\ge0$ sufficiently divisible by two. Write $H/d_j=2^{a_j}k_j$ with $k_j$ odd. The $k_j$ distinguish the $h_j$ exactly since $d_j$ is odd.

Recall [DilatedSums §§1, 4–5](DilatedSums.md). On the fixed progression put $N=n+j$ and $J=(N+1-e_j)/d_j$. We have
$$
                   w_N=\frac{2^{-2J}}{(J!)^2 N}\,B_j(J)
$$
with $B_j$ continuous in the two-adic topology on the indicated residue class. Only continuity is used. When $J$ increases from a fixed $J_1$ by $M=(H/d_j)u$, separating $(M+1)\cdots(M+J_1)$ from the factorial and repeatedly separating the even factors in $M!$ gives
$$
        w_{n_1+j+Hu}= 2^{-4(H/d_j)u}
           \left(\frac{2^{k_j u}}{(k_j u)!}\right)^2 C_j(u),          \tag{2}
$$
where $C_j$ is continuous at zero and $C_j(0)=w_{n_1+j}$. The remaining odd unit for the split factorial is
$\prod_{i=1}^{a_j}\prod_{l=1}^{2^{i-1}k_j u}(2l-1)^{-2}$.
It tends to one at zero since modulo a fixed power of two the factors are periodic units and the number of complete periods becomes divisible by the order of their product.

Assign to a monomial with exponents $\alpha_j$ the weight
$\lambda=\sum_j\alpha_j/d_j$ and vector $B=(B_k)_k$ with
$B_k=\sum_{j:k_j=k}\alpha_j$. The vector determines the weight. We claim that each vector group vanishes separately throughout the restricted tail.

Suppose the claim fails. Choose the **largest** weight with at least one vector group nonzero somewhere on that tail. Larger weights vanish everywhere there. Choose $n_1$ where one of the remaining top vector groups is nonzero. Multiply (1) by $2^{4\lambda H u}$ and insert (2). The top terms are
$$
     \sum_B C_B(u)\prod_k
               \left(\frac{2^{ku}}{(ku)!}\right)^{2 B_k}.           \tag{3}
$$
Here $C_B(u)$ is continuous at zero and $C_B(0)$ is precisely its group evaluation at $n_1$. Every term of lower weight has valuation tending to $+\infty$ on $u=2^t z$, $t\to\infty$, for fixed positive $z$. This follows from the positive linear gap in $u$, boundedness of the continuous factors near zero and $v_2(2^N/N!)=\operatorname{popcount}(N)$.

Choose $z$ such that the values
$$
        v_2(C_B(0))+2\sum_k B_k\operatorname{popcount}(kz)
                 \qquad(C_B(0)\ne0)
$$
are all distinct. Here is the digit argument. The functions $\operatorname{popcount}(kz)$ for distinct odd $k$ are linearly independent over the rationals. Otherwise in the first difference at $z$, each contributes $k-\sum_{i=1}^k v_2(kz+i)$. Approach $-1/k$ two-adically through positive integers for the largest $k$ with nonzero coefficient. Only $v_2(kz+1)$ is unbounded. Thus each pair of distinct vectors has a separating witness. Take positive integer combinations of the finitely many witness vectors, using successive powers of one sufficiently large integer to avoid the finitely many equality hyperplanes. Repeating the combination makes all separations larger than the fixed valuation shifts. This is realized by one $z$ by concatenating binary blocks wide enough for every product with every $k$, so no carries occur between blocks.

Now (3) has a unique term of least valuation for large $t$. The coefficients vanishing at zero tend to zero and the diagonal factorial valuations are unchanged by powers of two. This contradicts (1), proving the claim. Since the chosen $j_*$ has a unique $k_{j_*}$, each group has a fixed exponent of $w_{n+j_*}$. Add all groups for each exponent at $n_0$ and divide out the nonzero power of $w_{n_0+j_*}$. This proves the free variable assertion.

It applies to rational identities by clearing denominators that are nonzero along the tail. At the base point each cleared factor is still a nonzero polynomial in the free variable because its original value is nonzero. The same proof also works after a restriction to any fixed arithmetic progression, with $H$ divisible by its modulus.

### A supply of indices

For any finite set of shifts, choose $n_0+j_*=D(2D-3)$ for arbitrarily large powers of two $D$. The valuation at the chosen shift tends to infinity, whereas every other valuation eventually equals $v_2(j-j_*)$. Moreover
$$
                  -D(2D-3)b_{D(2D-3)}
                       =4^{1-D}\binom{2D-2}{D-1}\ne0.              \tag{4}
$$
See [the reciprocal coefficient calculation](HighRows.md). Briefly, expand $\Phi^N$ down to the monic critical polynomial of degree $D$ for $N=Dq$, $q=2D-3$. With binomial choices $l_i\ge0$ at levels $i$ above that polynomial, its power is $u=q-\sum_i 2^i l_i$ and the accompanying power of $c$ is $\sum_i l_i$. A residue needs $u=-r<0$ and $Dr-1\le\sum_i l_i\le(q+r)/2$. This forces $r=1$ and $l_1=D-1$ with all other choices zero. Thus only $\binom{D-3/2}{D-1}$ contributes.

## 2. Moving windows and determinants

Write $H_k(n)=\det(w_{n+i+j})_{0\le i,j<k}$. For every fixed $k\ge1$, the sequence $H_k(n)$ is not recurrent. In fact suppose on a tail that
$$
                   \sum_{j=0}^l p_j(n) H_k(n+j)=0,\qquad p_0\ne0 .
$$
Take a base index from (4) with $j_*=k-1$ and $p_0(n_0)\ne0$. The variable $w_{n_0+j_*}$ is now free. In the first determinant it occupies the entire antidiagonal, so the coefficient of its $k$th power is $(-1)^{k(k-1)/2}$. In each of the remaining determinants the variable occurs strictly fewer than $k$ times. Thus the polynomial cannot vanish.

There is a similar test for a rational function of a fixed window
$$
                        Y_n=F(n,w_n,\ldots,w_{n+l}).
$$
Assume denominators are nonzero on the tail. If, at arbitrarily large indices from (4) for $j_*=0$, replacing $w_n$ by a variable makes $F$ nonconstant, then $Y_n$ is not recurrent. Indeed, in a recurrence beginning at $n$ no later term contains this variable, and the leading coefficient is nonzero for all sufficiently large $n$. The free variable conclusion contradicts nonconstancy.

For example with $H_k^{[p]}$ formed from the $p$th powers of the $w_j$, take
$$
    Q_p(n)=H_{k+1}^{[p]}(n)/H_k^{[p]}(n+2),\qquad p=1,2 .
$$
Expansion at the upper left entry gives $Q_p(n)=w_n^p+C_p$ with $C_p$ independent of $w_n$. Hence $Q_2(n)/Q_1(n)^3$ passes the nonconstancy test by its degrees whenever defined on a tail. These are sliding determinants of **area weights**. The increasing-size determinants of the critical orbit in [RationalHankel](RationalHankel.md) use different inputs.

## 3. A partial sum with any fixed rational correction

**Theorem.** For every $B\ge0$ and rational function $F$ with complex coefficients, the sequence
$$
           Y_n=S_n+F(n,w_{n-B},\ldots,w_{n+B})                       \tag{5}
$$
is not recurrent, provided the expression is defined on a tail. The same is true after multiplying by a nonzero rational function of $n$ and adding a rational function of $n$.

**Proof.** Suppose it is recurrent. Choose an integer $K>2B+2$ and form $V_n=Y_{n+K}-Y_n$. All shifts of $Y$ lie in a fixed finite-dimensional space over $\mathbb C(n)$ of sequences on a tail, by solving the recurrence at its last nonzero coefficient. Thus the shifts of $V$ by multiples of $K$ are linearly dependent. Shifting back if necessary, there is a relation
$$
                       \sum_{j=0}^l p_j(n)V_{n+jK}=0,\qquad p_0\ne0
$$
with polynomial coefficients. But
$$
 V_n=\sum_{i=1}^{K} w_{n+i}
        +F(n+K,w_{n+K-B},\ldots,w_{n+K+B})
        -F(n,w_{n-B},\ldots,w_{n+B}).
$$
The shift $j_*=B+1$ lies strictly between the two correction windows. Its weight has coefficient one in $V_n$ and appears nowhere else in the relation. Use §1 with (4), choosing $p_0(n_0)\ne0$. The resulting identity in a free variable has nonzero linear coefficient $p_0(n_0)$, a contradiction. The last assertion follows since shifts of a rational function and of a rational multiple of a recurrent sequence again span a finite-dimensional space.

In fact this proof still works when each correction may use fixed shifts of any $A_{a n+b,m}=[c^m]\Phi(c)^{a n+b}$ for finitely many positive integer slopes $a$ and fixed $b,m$. Here we spell out what changes.

* Choose $B$ to exceed all $|b/a|$. At every occurrence of an affine sample in the correction windows, its index has the form $a(n+jK)+b$ with $j\ge0$. At $n_0+j_*=D(2D-3)$ its valuation is eventually that of the nonzero integer $a(jK-j_*)+b$. It stays bounded as $D$ increases.
* For each such sample use [DilatedSums (10)](DilatedSums.md). On a fixed arithmetic progression the resulting analogue of (2) is $2^{-2Mu}$ times $2^{ku}/(ku)!$ times a continuous function at zero, with $M=aH/(2^{h+1}-1)$, $h$ the valuation of the sample index and $k$ the odd part of $M$. The exponent of the power of two in that factor is linear in $u$. The leading weight and digit proof works verbatim using that linear exponent for ranking and counting the odd part once, twice for the original $w$ factors. Vector groups at each weight still vanish separately, even if a vector alone no longer determines the weight.
* The odd part divided by the odd part of $H$ is the odd part of $a$ divided by $2^{h+1}-1$. Only the chosen middle weight has this ratio tending to zero. Thus its degree still separates, and no correction can change its coefficient.

## 4. Application to an extrapolation that preserves the endpoint

For an integer $k\ge1$ put
$$
 N=\det(S_{n+i+j})_{0\le i,j\le k},\qquad
 D=\det(w_{n+i+j+2}-w_{n+i+j+1})_{0\le i,j<k}.
$$
The classical order-$k$ Shanks quotient is $N/D$. To see the needed identity subtract each preceding row from the next in descending order, then do the same with columns. Only the top left entry still contains $S_n$. Its minor is $D$, so
$$
               N=S_nD+Q(w_{n+1},\ldots,w_{n+2k}) ,
$$
with $Q$ a homogeneous polynomial of degree $k+1$. It follows by (5) that this quotient is not recurrent if defined on a tail. We do not assume convergence or nonvanishing of its denominators.

For a test that always preserves the endpoint put $B_n=\sum_{i=1}^{2k}w_{n+i}$ and
$$
            Y_n=S_n+\frac{D Q}{D^2+B_n^{2k}}\qquad(n\ge0).               \tag{6}
$$
Here $B_n>0$ since among the inputs there is an odd index $N$, at which $b_N\ne0$. Indeed in [DilatedSums (3)](DilatedSums.md) take $h=0,e=0$. The only term of valuation zero has $k=0$ and all higher choices zero. Its coefficient is one, so $A_N$ is nonzero. When $D\ne0$, (6) is a convex combination of $S_n$ and the Shanks quotient.

For fixed $k$ we have $|Q|\le C_k B_n^{k+1}$ by homogeneity and nonnegativity, and $2|D|B_n^k\le D^2+B_n^{2k}$. Thus $|Y_n-S_n|\le C_k B_n/2$. Since $\sum_{n\ge0} B_n\le 2k S_\infty<\infty$, the corrections are absolutely summable. In particular the generating function
$$
                 G(z)=1-Y_0-\sum_{n\ge1}(Y_n-Y_{n-1})z^n              \tag{7}
$$
has rational coefficients, converges absolutely on the closed unit disk and has $G(1)=|M|/\pi$. It has no fixed linear polynomial ODE. Otherwise the differences are recurrent, so summation makes $Y_n$ recurrent by substitution into their recurrence, contrary to (5).

This obstruction applies even though (7) preserves the actual endpoint and has no exceptional initial indices. It addresses the first necessary hypothesis for the scalar p-curvature route, before reduction modulo primes. The endpoint of a non-D-finite function may still be very simple.

## 5. Nonlinear dependence on partial sums

Here is a strengthening of §3 using the same local rule. It also excludes a fixed finite number of rationally updated auxiliary variables. This is relevant to extrapolation with several step sizes, including nonlinear mixing of the sums themselves.

Let
$$
   Y_n=F\left(n,\mathbf A(n),\mathbf T(n)\right),\qquad
   T_i(n)=S_{a_i n+b_i},\qquad
   A_j(n)=A_{u_j n+v_j,m_j} ,
$$
with $F$ rational, positive integer slopes, integer intercepts and actual denominators nonzero on a tail. Merge equal sum slopes by moving the finitely many terms between the endpoints into the sample list $\mathbf A$. Thus the $a_i$ are distinct. Assume that for arbitrarily large $n$ the specialization $F(n,\mathbf A(n),\mathbf T)$ is nonconstant in the formal variables $\mathbf T$. The samples here are specialized to their **actual values**.

**Theorem.** For any $r$ there are $r+1$ nonnegative integer shifts $s$ of $Y_n$ algebraically independent over $\mathbb C(n)$ in the following sense. No nonzero polynomial in the shifted sequences with coefficients in that field vanishes for every sufficiently large $n$. In particular $Y$ cannot be read out rationally from any fixed finite state with a rational update from $n$ to $n+1$, with denominators defined on the tail. Such a state of dimension $r$ would make every $r+1$ shifts rational functions of $n$ and $r$ variables, hence algebraically dependent. This applies to (5) and (6) and to their differences as observations of a putative rational state, since an additional variable can accumulate differences.

### Two formal substitutions

First, in an eventual identity on any fixed arithmetic progression with coefficients polynomial in $n$ and the affine samples, we can replace partial sums at distinct slopes by formal variables after clearing denominators. More precisely each polynomial coefficient is an eventual zero on that progression, by [DilatedSums §7](DilatedSums.md). All endpoint offsets are fixed integers here.

Second, by the last part of §3, on any sufficiently late base point of the progression every cleared sample identity survives the simultaneous substitution
$$
 A_{u n+v,m}\longmapsto A_{u n+v,m}\,U^{\rho}V_\kappa,\qquad
 \rho=\frac{u}{2^{h+1}-1},\quad
 \kappa=\frac{u_{\rm odd}}{2^{h+1}-1},\quad h=v_2(u n+v).             \tag{8}
$$
The variables $U,V_\kappa$ are independent. Clear fractional exponents by a common denominator. Each $w$ scales by the square of the indicated factor. This is exactly the separation of the weight and the digit vector in (2)–(3).

Two observations will be used.

* A polynomial coefficient in $n$ and the samples that is nonzero at a late $n_*$ stays nonzero **as a polynomial under (8)** throughout some progression $n\equiv n_*\bmod H$, $n\ge n_*$. Indeed fix valuations and residues as in §1 and take one weight and vector component nonzero at $n_*$ in a rational basis direction. In that component the exponential and factorial factors are common and the continuous remaining coefficient stays nonzero when the step is sufficiently divisible by two.
* For finitely many slopes and sufficiently high $h$, the label $\kappa$ can coincide only with a label having the same $h$ and the same odd part of the slope. In fact the other height must also be large. Cross multiply and reduce modulo two to the power one above the smaller height to force equality of the bounded odd parts. In particular two samples with indices $a t$ for different slopes $a$ at the same high-valuation $t$ have distinct labels.

### Choosing the shifts

Choose an $i$ and a sufficiently large $n_*$ witnessing a nonzero numerator of $\partial_{T_i}F$ as a polynomial in the formal sums. Apply the first observation to one nonzero coefficient, obtaining $H$. Let $A$ bound all slopes and $B$ all absolute intercepts. Take $n_*>B+2$.

Choose heights $h_0>\cdots>h_r$ sufficiently large for the label observation, with $2^{h_r}>8[A(n_*+H)+B+1]$ and
$$
    2^{h_j}>8[A(2^{h_{j+1}+1}+n_*+H)+B+1]\qquad(0\le j<r).
$$
Set $W_j=-\sum_{l=1}^j2^{h_l}$ and $s_j=H\lceil W_j/H\rceil$. Then $0=s_0>s_1>\cdots>s_r$. A common translation at the end makes all shifts nonnegative. Restrict to
$$
     n=n_*+\Delta,\qquad \Delta=H2^{h_0}(2u+1),\qquad u=0,1,2,\ldots .
$$
All $n+s_j$ are on the required progression for the derivative once $u$ is large.

For any suffix $j,\ldots,r$, $j<r$, take $\mathbf T(n+s_j)$ as common sums. Each later output at $l>j$ uses, for a sum with slope $a$ and intercept $b$, the common variable minus
$$
      \sum_{a(n+s_l)+b < N\le a(n+s_j)+b} w_N .                       \tag{9}
$$
These are finitely many fixed affine samples, despite the large offsets.

Each sum (9) contains the term at $N=a(\Delta+W_j)$ once. The difference of the upper endpoint from that index is $a(n_*+s_j-W_j)+b>0$, whereas the corresponding lower difference is negative since $s_l-W_j\le-2^{h_{j+1}}+H$. For each slope, all indices used in this suffix, including the original sample list, have the form $a(\Delta+W_j)+e$ with $|e|<2^{h_j}$ since $|W_l-W_j|<2^{h_{j+1}+1}$. None of the original samples has $e=0$, by the strict endpoint inequalities valid for all allowed intercepts. Now $\Delta+W_j$ has fixed height $h_j$ for $j>0$, and $h_0+v_2(H)$ at $j=0$. Thus $e\ne0$ gives strictly smaller height. By (8) the term $w_{a_i(\Delta+W_j)}$ has its own label, occurring only as this repeated term in (9). Its value is nonzero for all sufficiently large $u$, since [Valuations §4](Valuations.md) proves finite zeros on each fixed valuation class.

### Eliminating one output at a time

Suppose a polynomial relation among the outputs of the suffix holds eventually on the progression. Clear denominators. Use the two formal substitutions above, the second on the finitely many coefficients of the first. The rational relation is still defined over the resulting function field because each original denominator specializes to a nonzero value.

The selected term $w_{a_i(\Delta+W_j)}$ after scaling can be treated as a free variable $Z$ since only that term uses its label. Change the formal sum at coordinate $i$ to $T'_i+Z$. All later outputs become independent of $Z$, since each subtracts the same term. The first output depends nontrivially on $Z$ by the preserved derivative. Therefore it is transcendental over the field of the remaining variables, and each polynomial coefficient in this output vanishes as a rational expression in the later outputs. Return to actual values to obtain eventual relations on the same progression for the shorter suffix.

The last output itself depends nontrivially on the formal sum at coordinate $i$ after (8), so all remaining rational coefficients in $n$ must vanish on the late progression, hence identically. Induction proves the stated independence. Only one term needs to be isolated at each stage. Its label need not be unique in the larger systems from previous stages.

## 6. Testing determinants of the sums themselves

The nonconstant-dependence condition in §5 admits another explicit test. Any finite product of shifted Hankel determinants of the $w$ or of their first differences is nonzero at arbitrarily late indices. To prove this take a progression fixing all finitely many heights and a late index there with every input nonzero by [Valuations §4](Valuations.md). At that index replace $w_N$ by $w_N Z_{v_2(N)}$ by (8), setting $U=1$ and using the independent squares of the $V$ variables. If a product vanished eventually, the scaled polynomial would vanish.

On a contiguous interval the highest valuation occurs just once, since between two indices of equal valuation there is one of strictly higher valuation. For a Hankel matrix that highest variable occupies one antidiagonal. The top power uses all its entries and leaves a smaller square Hankel corner. For a first-difference matrix of size $k$ with entries $w_{s+i+j+1}-w_{s+i+j}$, $0\le i,j<k$, suppose the highest label is at $s+l$. Its coefficient is supported on two adjacent antidiagonals with sums $l-1,l$. If $l<k$ it is invertible in the top left square of size $l+1$ by reversing the columns, and zero elsewhere. If $l\ge k$ use instead the bottom right square of size $2k-l$. Again its highest power forces this entire corner and leaves a smaller contiguous square. Induction proves a nonzero scaled determinant in both cases, and hence a nonzero product.

Put
$$
 D_{k,p,s}=\det(S_{n+s+i+j}^{\,p})_{0\le i,j<k},\qquad k,p\ge1 .
$$
View these as polynomials in $Y=S_n$ by expanding the endpoint shifts. Then
$$
 \deg_Y D_{k,p,s}\le 1+(p-1)k,\qquad
 [Y^{1+(p-1)k}]D_{k,p,s}
   = p^{k-1}\det(w_{n+s+i+j}-w_{n+s+i+j-1})_{1\le i,j<k}.
$$
In fact after the descending row and column differences used in §4 only the upper left entry can reach degree $p$, and the lower right block has the displayed leading coefficients at degree $p-1$. Thus every finite list of these determinants attains its upper degrees simultaneously at arbitrarily late indices.

In particular set $Q_p=D_{k+1,p,-p}/D_{k,p,2-p}$. At those indices the order of growth of $Q_p$ as a rational function of $Y$ at infinity is $p-1$. Hence $Q_2/Q_1^3$ grows linearly and satisfies the hypothesis of §5 whenever its actual denominators are eventually defined. This tests the [same shifts and powers](RationalHankel.md) with the inputs changed to partial sums. The result concerns a fixed size and moving index. Neither the denominator condition nor a closed evaluation of the limit follows from the argument.
