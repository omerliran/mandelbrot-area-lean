# Arithmetic tests for the mixed area

Informal arguments, December 30, 2026. We test three summation principles against $a=|M|/\pi$. Here $M$ is the Mandelbrot set, $f_c(z)=z^2+c$ and $x_j(c)=f_c^j(0)$. For the inverse exterior map $\Psi(w)=w+b_0+\sum_{n\ge1}b_n w^{-n}$ the area theorem gives
$$
                 a=1-F(1),\qquad F(t)=\sum_{n\ge1}n b_n^2 t^n .
$$
The input coefficients are rational. The mixed products below retain the actual complex conjugate.

* Fixed angular averages of a bounded Hankel test are algebraic. The same equation cannot work over all levels. For each finite exterior approximation, every possible polynomial linear annihilator of the integrated energy fails the full modular rank test at all sufficiently large primes.
* The periodic trace on integer times cannot have the archimedean term and spectral strip in the proposed Lefschetz datum. We give a separate evaluated mixed sum at exponent four and identify the missing term at the area exponent.
* The ordinary exterior coefficients and the energy coefficients have unbounded rank at pairs of distinct primes. This excludes an interpretation as a fixed finite sum of Euler products.

These tests are motivated by [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). They use **no claimed theorem from that repository**. The [scalar definition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/PCurvature/EquivalentForms/Variants.lean#L28-L34), [trace datum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/Defs/Lefschetz.lean#L7-L34) and [Rankin–Selberg statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/LFunctions/RankinSelberg/Statement.lean#L26-L50) are different interfaces. The [comparator](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/comparator.json) distinguishes the challenge from the [solution imports](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/All.lean). Inspecting these files does not certify their proofs. See also [the exact checks](check_jets.py).

## 1. What the scalar test would require

The [statement included in the proposed result](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Main.lean#L280-L286) starts with one operator
$$
             L=\sum_{i=0}^r a_i(t)\partial_t^i,\quad
                       a_i\in\mathbb Z[t],\quad a_r\ne0.
$$
For every sufficiently large prime $p$, it requires $r$ polynomial solutions modulo $p$ independent over $\mathbb F_p[t^p]$ or with nonzero Wronskian. A single algebraic reduction, or even the existence of one nonzero polynomial solution per prime, does not suffice when $r>1$.

If the stated conclusion applied to a formal series with algebraic coefficients and a finite radial limit at $1$, its limit would be algebraic. Take the coefficient field to be $\overline{\mathbb Q}$, divide the resulting polynomial relation by any common powers of $t-1$ and specialize by continuity. For a convergent sequence one can apply this argument to its generating function times $1-t$ by Abel convergence. One would still need to exhibit a polynomial and specify the root. Algebraicity over $\mathbb C(t)$ alone without information on the constants says nothing of this kind, as the constant solutions of $y'=0$ show.

The original $F$ already has a [Lean obstruction to the first hypothesis](Research.md). [Local splitting](LocalSplit.md) treats rational corrections to the actual partial sums and fixed-size extrapolants. We next examine increasing-size and integrated tests.

## 2. A bounded detector

Use $a_j=1/\prod_{i=1}^j x_i$ and $a_0=1$. For $L\ge2$ put
$$
 U_L=1-\frac{\det(a_{i+j+1}-a_{i+j+2}/2)_{0\le i,j<L}}
              {\det(a_{i+j+1})_{0\le i,j<L}},\quad
 B_L=\frac{2|U_L|^2}{1+|U_L|^2}.
$$
Extend at poles by continuity. By [Rational Hankel §§8–10](RationalHankel.md) and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean), $U_L\to\mathbf1_M$ almost everywhere. Thus for $T>4$,
$$
 A_L(t)=\frac1{2\pi}\int_0^{2\pi}B_L(\sqrt t\,e^{i\theta})\,d\theta,
 \qquad J_L(T)=\int_0^T A_L(t)\,dt\longrightarrow a
$$
by $0\le B_L\le2$. For each fixed $L$, $A_L$ is algebraic over $\mathbb Q(t)$ and real analytic for $t>0$. In the rational integrand replace $c,\bar c$ by $z,t/z$ and use $dz/(2\pi i z)$. There is no pole on the circle since the denominator after reduction is the sum of two squares of moduli with no common zero. Locally one can fix the circle, and the integral is a sum of algebraic residues for generic $t$.

### Full modular rank at each fixed level

For completeness, any algebraic function over $\mathbb Q(t)$ satisfies some scalar test of §1. Take a basis of the $\overline{\mathbb Q}$-span of all conjugates. The monic Wronskian operator has rational function coefficients over $\mathbb Q$ by invariance under the automorphisms over $\mathbb Q(t)$. The Wronskian is nonzero by linear independence over the constants in characteristic zero. Clear denominators. All derivative identities, the basis and the inverse Wronskian live in one finite separable extension. Using a primitive element and avoiding the finitely many primes killing its discriminant or the norms of denominators as rational functions, reduce to a finite separable extension $E/\mathbb F_p(t)$, using any irreducible factor of the reduced defining polynomial. Derivatives reduce by implicit differentiation.

By separability and pure inseparability a basis of $E^p$ over $\mathbb F_p(t^p)$ forms a basis of $E$ over $\mathbb F_p(t)$. These basis elements have derivative zero. Expanding each reduced solution in this basis gives rational solutions whose derivative columns span all the original columns over $E$. Choose a full-rank subset and multiply each solution by a $p$th power clearing its denominator. This gives the required polynomial solutions.

### Why a single operator cannot serve all levels

At infinity $a_j=c^{1-2^j}(1+O(1/c))$. Only final segments of columns can be shifted in the numerator of $U_L$, since otherwise a column repeats. For any given final segment the unique leading permutation in the determinant reverses order. Swapping any ascending pair strictly reduces the sum of the $2^{i+j+1}$ costs, using the shifted column indices. For $k$ shifted columns the order in $1/c$ exceeds the unshifted one by $k2^L$. Thus
$$
        U_L=\tfrac12 c^{-2^L}+\cdots,\qquad
        A_L(1/y)=\tfrac12 y^{2^L}+\cdots.                             \tag{1}
$$
The second follows by keeping equal powers of $1/z,1/\bar z$. These expansions also make sense formally at every odd prime with the same leading terms.

A fixed differential equation in $y$ in characteristic zero would have to admit infinitely many distinct leading exponents among the roots of its nonzero indicial polynomial. Neither generating function in the **level** variable $v$, with coefficients $U_L$ or $A_L(1/y)$, satisfies a nonzero linear polynomial ODE in $v$, over $\mathbb Q(c)$ or $\mathbb Q(y)$ respectively. Indeed coefficient extraction relates finitely many shifts by polynomial coefficients in $L$. Each multiplier that is not identically zero has eventually constant order at the expansion point by its first nonzero coefficient, a polynomial in $L$. The distinct exponential orders in (1) forbid a cancellation. In characteristic $p>2$ the same proof excludes all orders below $p$. Write the operator after clearing powers of $v$ as $\sum_j v^j P_j(v\partial_v)$. Some nonzero $P_j$ must survive on a residue class since its degree is below $p$. On such a class the orders of surviving multipliers are fixed.

There is a useful check even after radial integration. If $4<T_1<T_2$ then
$$
           0<J_L(T_2)-J_L(T_1)\le C e^{-\delta\, 2^L}
$$
for some $\delta>0$ by [the uniform escape bound](RationalHankel.md) on the intervening annulus. Strict positivity follows from (1) and the isolated zeros of $U_L$. A positive sequence with such a bound cannot satisfy any polynomial recurrence on a tail. Solve backwards from the first nonzero shift. The cost at index $n$ is at most $C n^b$ times the maximum of a fixed finite list of later terms. Iterating $k$ times from any fixed late $n$ costs at most $\exp(O_n(k\log k))$ against a tail starting at least $k$ steps later. This forces the term at $n$ to be zero. By closure under subtraction, at most **one** $T>4$ could give a D-finite generating function in the level for $J_L(T)$. This argument alone does not identify or exclude an exceptional radius.

## 3. A local obstruction after integration

Here is a direct test for a different family, with no appeal to any conjecture. Suppose $E(t)=\sum e_n t^n$ satisfies at some algebraic $T>0$
$$
   T^n e_n=n^{-2}\left(C+\sum_{\omega\ne1}c_\omega\omega^n\right)+O(n^{-3}),
          \qquad C\ne0,\quad |\omega|=1,\quad E(T)=a_0\ne0,           \tag{2}
$$
with finitely many frequencies. Then **every fixed polynomial scalar annihilator over a number field fails the full modular test at every sufficiently large prime**.

Put $x=1-t/T$, $D=x\partial_x$. For $x\downarrow0$,
$$
            E(T(1-x))=a_0+Cx\log x+b x+O(x^2|\log x|).
$$
The error satisfies this same bound after each fixed number of $D$ derivatives. The terms in parentheses sum to dilogarithms, analytic at the off-axis arguments, and $\partial_x\operatorname{Li}_2(1-x)=\log x/(1-x)$. For the remainder the second derivative is $O(|\log x|)$ by the coefficient bound and derivatives of order $j\ge3$ are $O(x^{2-j})$ by geometric summation. Integrate the second derivative twice for the expansion through first order.

Write the equation of order $r$ in the form
$$
              \left(I_0(D)+x I_1(D)+\cdots\right)E=0
$$
by clearing a common power of $x$, with $I_0\ne0$, $\deg I_j\le r$. The coefficients of $1,x\log x,x$ give
$$
         I_0(0)=I_0(1)=0,\qquad C I'_0(1)+a_0 I_1(0)=0.              \tag{3}
$$
Reduce at a sufficiently large prime, over the algebraic closure $k$ of the residue field. If there were full rank there would be $r$ solutions independent over $k((x^p))$ in $k((x))$. Indeed a nonzero Wronskian suffices, and independence over the polynomial constants also passes to this extension by writing the solutions in the basis $1,t,\ldots,t^{p-1}$ over the $p$th powers. The algebraic change of variable is invertible outside finitely many primes.

Such a space of solutions realizes at least $r$ distinct leading orders modulo $p$. Given one solution, restrict to the kernel of the coordinate of its leading residue class, and induct on dimension. Every leading order is a root of $I_0$ modulo $p$. Therefore $I_0$ has degree $r$ and $r$ distinct roots, impossible if $I'_0(1)=0$ in characteristic zero. Otherwise (3) implies the algebraic number $I_1(0)$ is nonzero. Some solution realizes residue class zero, and a constant times a $p$th power normalizes it to $1+O(x)$. Its equation at $x$ forces $I_1(0)=0$ after reduction since $I_0(1)=0$. This fails at all sufficiently large primes, proving the claim.

### 3.1. Simple branch points

For algebraic functions $g_j$ over $\overline{\mathbb Q}(z)$ consider
$$
         E(t)=\sum_{n\ge1} n\sum_j |[z^n]g_j(z)|^2 t^n .
$$
Allow removal of a Laurent pole at zero. Suppose the nearest singularities among these finitely many branches are simple square-root points at radius $R$. At such a point $\zeta$ the term $B_{j,\zeta}(1-z/\zeta)^{1/2}$ contributes
$-B_{j,\zeta}\zeta^{-n}/(2\sqrt\pi n^{3/2})$ to leading order, with error $O(R^{-n}n^{-5/2})$. This follows by binomial expansion and deforming the remainder contour to short radial cuts with jumps of order $3/2$ at their ends. Taking squares yields (2) with
$$
            T=R^2,\qquad C=\frac1{4\pi}\sum_{j,\zeta}|B_{j,\zeta}|^2>0 .
$$
Only matching singularities within each branch give the constant term. Thus genuine mixed squares preclude the cancellation needed at (3), despite D-finiteness by Hadamard closure.

The [period-three charts](MandelbrotArea/RadialSumCandidateCubic.lean) provide a small exact test. Write
$$
      W=11-27z/8,\qquad U^3+15U=W,\qquad V=U^2+10,\qquad
                         g=(U-V)/9-2/3 .
$$
Before integration $U,V$ solve $(W^2+500)f''+Wf'-(k/3)^2 f=0$ for $k=1,2$ respectively by differentiation. For each prime $p\ge7$ take $1\le n<p$ with $n\equiv k/3\bmod p$. The two polynomials $Q_n,Q_{p-n}$ from
$$
      Q_0=1,\qquad Q_1=W,\qquad Q_{j+1}=2W Q_j+500 Q_{j-1}
$$
give a full basis, since $Q_j$ solves the equation with $j^2$ in place of $(k/3)^2$ and the leading Wronskian coefficient is $(p-2n)2^{p-2}\ne0$. The polynomial claim also follows by writing $Q_j$ as the half sum of the $j$th powers of $W\pm\sqrt{W^2+500}$.

On the other hand at $U_0=\pm i\sqrt5$ two inverse branches meet simply, at $z_0=(8/27)(11-10U_0)$ with $|z_0|^2=1472/27$. There are no nearer singularities. The derivative of $g$ in $U$ is nonzero there, so the mixed energy of the three charts fails the full-rank test by (2).

### 3.2. All finite outer approximants

For $n\ge2$, $d=2^{n-1}$ let
$$
       x_n(X_n(z))=z^{-d},\qquad
       X_n(z)=z^{-1}+b_{n,0}+\sum_{k\ge1} b_{n,k} z^k,\qquad
       E_n(t)=\sum_{k\ge1}k b_{n,k}^2 t^k.
$$
Every critical point of $x_n$ is simple by the Newton polygon proof of [Distinct §1](Distinct.md). Its critical values are nonzero since $x_n$ is monic with derivative congruent to one modulo two. The nearest singularities of the inverse are square-root points at radius
$$
                 \left(\max_{x_n'(c)=0}|x_n(c)|\right)^{-1/d}.
$$
Indeed rotations of the argument by $d$th roots of unity give all inverse sheets near zero. They continue through the open disk, allowing their pole at zero, since the finite critical values are avoided and monodromy around zero is trivial in the lifted variable. At the first critical circle at least two sheets meet. Thus (2) applies separately to every $E_n$.

For perspective, the actual outer area is
$$
          \frac{|\{c:|x_n(c)|\le2\}|}{\pi}
                       =2^{2/d}-E_n(2^{-2/d}).
$$
All critical values lie inside the circle of radius two. Indeed this lemniscate contains the connected $M$ and all roots, and has smooth boundary by [the critical-value calculation](ComponentPeriods.md). Every component contains a root, so its interior is connected. This interior is simply connected by the maximum principle and the proper degree-$d$ map onto the disk accounts for all $d-1$ finite critical points. The formula now follows by the exterior area theorem. The failure just proved concerns each **function** $E_n$, even allowing a new operator for each $n$. It is independent of any arithmetic conclusion about their values or limit.

## 4. The trace identity and the time lattice

The [proposed Lefschetz datum](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/Defs/Lefschetz.lean#L7-L34) requires the trace identity as a field of the input. The orbit multiplicity $m_\ell$ is integral with finite nonzero support below each bound and some exponential damping giving absolute summability. Nonnegativity is extra. Each repetition has weight $m_\ell\ell$. The spectral parameters $\rho_i$ have bounded real parts, $\sum_i(1+|\rho_i|)^{-2}<\infty$, and an index permutation inducing $\rho\mapsto1-\rho$. The latter does not specify complex conjugation of inverse charts. For smooth tests compactly supported in $t>0$ the identity reads as distributions
$$
 \sum_{\ell>0,\ k\ge1}m_\ell\ell\,\delta_{k\ell}
    = e^t-\sum_{n\ge1}e^{-2nt}-\sum_i e^{\rho_i t}.                   \tag{4}
$$

In fact no orbit measure of at most exponential growth supported on a finite union of positive grids $L_j\mathbb N_{>0}$ can satisfy (4), even allowing arbitrary complex amplitudes at each time. Pair against $t e^{-st}$ for $\Re s$ large to get
$$
 \sum_{\ell,k}k m_\ell\ell^2 e^{-k\ell s}
          =\frac1{(s-1)^2}-\sum_{n\ge1}\frac1{(s+2n)^2}
                               -\sum_i\frac1{(s-\rho_i)^2}.            \tag{5}
$$
To justify the test first insert smooth cutoffs near zero and infinity. The orbital side has a gap above zero and the $t$ factor cancels the archimedean singularity there. For the spectral sum integrate twice by parts against the exponential. On the lower transition $[\epsilon,2\epsilon]$ the second derivative of $t$ times its cutoff has uniformly bounded $L^1$ norm. Exponential decay controls the upper transition uniformly by the strip bound. This gives the summable majorant $C_s(1+|\rho_i|)^{-2}$.

The right side extends meromorphically by local normal convergence. On each line $\Re s=-2n$ for sufficiently large $n$ it has exactly one pole, at $-2n$. Each grid on the left gives a function of imaginary period $2\pi i/L_j$ in the original half-plane, assigning any overlaps to one grid. The product of the differences between translation by these periods and the identity kills the left side. On the right all nonempty subsets of translations are strictly upward, so at $-2n$ only the untranslated term has a pole. This contradicts continuation. The proof depends on the specific archimedean term in (4).

## 5. An evaluated all-period sum and its correction

Let $g_U$ be the inverse multiplier chart of an attracting component $U$, and $H_d$ the sum of the normalized areas at period $d$. Write
$$
 \sigma_d(q)=\frac1q\sum_{U:\operatorname{per}(U)=d}
             \sum_{w^q=1}w g_U'(w)\overline{g_U(w)}.
$$
The [Lean pairing](MandelbrotArea/RadialSumPairing.lean#L150) gives $\sum_{d\mid n} d\sigma_d(n/d)=0$ at every $n\ge1$. From $g(w)=w/2-w^2/4$ one has $\sigma_1(q)=3/8$ for $q>1$. Thus
$$
 \boxed{\displaystyle
 \sum_{d\ge2}d^{-3}\sum_{q\ge1}q^{-4}\sigma_d(q)
                       =-\frac38\left(\frac{\pi^4}{90}-1\right).}      \tag{6}
$$
Indeed collect $n=dq$ and use $\zeta(4)$. The series of aggregated samples is absolutely convergent by [PeriodTrace (7)](PeriodTrace.md), which gives $|\sigma_d(q)-H_d|\le C d R^{-q}$ with $R>1$.

The same cancellation at the limiting weight has a different consequence. By the [Lean exceptional nullity result](swarm/exceptional/ZeroExceptional.lean), $\sum H_d=a$. Hence
$$
 \lim_{N\to\infty}\frac1{\log N}
       \sum_{\substack{dq\le N\\d\ge2}}\frac{\sigma_d(q)-H_d}{q}
                =-a.                                                  \tag{7}
$$
The $\sigma$ part is $-(3/8)\sum_{2\le n\le N}1/n$ before normalization. For the area part use dominated convergence with the bound $\sum_{q\le N/d}1/q\le1+\log N$. Although for each fixed $d$ the normalized difference vanishes, their sum survives. In fact the part with $q>K\log N$ vanishes for $K>2/\log R$ by the same bound from PeriodTrace. The unknown area is already in the correction at low repetitions over growing periods. Identity (6) leaves (7) unevaluated in known constants.

## 6. An exact Euler-product test

The [arithmetic interface](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/AllFields/AdelicFamilies/HeckeDictionary.lean#L113-L137) requires actual eigenform data. The first direct check already gives
$$
 b_1=\frac18,\quad b_3=\frac{15}{128},\quad b_5=-\frac{47}{1024},
     \quad b_{15}=\frac{59250963}{2147483648}.
$$
Thus $b_1 b_{15}-b_3 b_5=151656723/17179869184$ and even the absolute values of the products are unequal. To check these values by rational arithmetic take $Q_0=1$, $Q_j=Q_{j-1}^2+t^{2^j-1}$, then
$$
 b_n=-\frac1n[t^{n+1}]Q_m(t)^{n/2^m}
               \quad\text{when }2^{m+1}-1>n+1
$$
by [the reciprocal formula](HighRows.md).

Even allowing finitely many exceptional primes and arbitrary finite sums does not repair the rank defect. For odd $n$,
$$
           v_2(b_n)=-2(n+1)+\operatorname{popcount}(n+1).
$$
Indeed take $h=0$ in [DilatedSums §1](DilatedSums.md). There $J=n+1$ and the first binomial term times a two-adic unit gives $-n b_n$. The higher corrections have positive valuation. For either sequence $a_n=b_n$ or $a_n=n b_n^2$, the columns $a_{u_i n}$ at distinct positive odd $u_i$ are linearly independent on any infinite set of odd positive $n$, even over $\mathbb C$. A dependence gives a rational one by rationality of the rows and finite-dimensional linear algebra. In such a relation the largest active $u_i$ would give the unique lowest valuation for sufficiently large $n$, since digit counts grow only logarithmically.

Choose distinct odd primes $p,q$ avoiding any prescribed finite set. The array $a_{p^i q^j}$ has unbounded rank by the preceding argument. A multiplicative sequence contributes rank at most one there. This rules out a fixed finite sum of Euler products, even with finitely many ordinary Dirichlet derivatives since powers of $\log(p^i q^j)$ split by the binomial theorem. It applies to coefficient identities and identities of Dirichlet series in a convergent half-plane. It gives no restriction on isolated special values or on families of increasing arithmetic complexity.

None of the tests here rules out a finite expression for $a$.
