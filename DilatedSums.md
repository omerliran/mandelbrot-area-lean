# Algebraic independence of dilated partial sums of the area series

Informal proof, December 27. Put $T_n=\sum_{k=1}^n k b_k^2$ for the rational coefficients of the exterior map $\Psi$. The limit is $1-|M|/\pi$. I obtain the following obstruction **after summing**.

**Theorem.** Let $a_1,\ldots,a_l$ be any distinct positive integers. For every nonzero polynomial $P$ with coefficients in $\mathbb C(n)$ the equality
$$
            P(T_{a_1 n},\ldots,T_{a_l n})=0                           \tag{1}
$$
fails on infinitely many positive integers $n$. This holds even on every prescribed arithmetic progression of positive integers.

In particular a rational iteration using only the single transition $n\mapsto2n$ cannot generate these partial sums from any fixed finite state with rational readout. This conclusion needs no transition for odd children. Sections 7–9 also allow fixed Laurent coefficients, factorials, classical harmonic sums and several weighted partial sums. The result is about identities valid for all sufficiently large indices and places no arithmetic restriction on the individual limit.

It suffices to treat rational coefficients polynomial in $n$. Indeed clear denominators and collect the finite monomials, including powers of $n$. An eventual dependence over $\mathbb C$ gives an eventual rational dependence by the equality of the two ranks for the rows of rational evaluations, since a basis of their span uses finitely many rows.

## 1. A continuous normalization before summing

Use $v=v_2$, $v(0)=+\infty$. Fix $h\ge0$, $D=2^h$, $d=2D-1$, $N=Dq$ with $q$ odd positive. Define $e,J$ by
$$
   N+1=dJ+e,\quad 0\le e<d,\qquad
           J\equiv e-1-D\pmod{2D}.
$$
Here and below continuity is over the two-adic numbers unless specified. We use the following elementary part of the [interpolation calculation](Valuations.md). For each $h,e$ there is a continuous map $B_{h,e}$ on this residue class of $J$ in $\mathbb Z_2$ with values in $\mathbb Z_2$ and
$$
       N b_N^2=\frac{2^{-2J}}{J!^2}\frac{B_{h,e}(J)}{N}
                        \qquad(N>0).                                  \tag{2}
$$
We include the proof since only continuity is needed. We also allow $N=-1$ at $h=0,J=0,e=0$ with the left side defined to be $-1$.

Write $A=[c^{-1}]\Phi(c)^N=-N b_N$ for $N>0$, and $A=1$ at $N=-1$. In (3) of [the reciprocal calculation](HighRows.md) keep the indices $\ell_i$ with $i\ge2$ and set
$$
 a=\sum_{i\ge2}2^{i-1}\ell_i,\qquad b=\sum_{i\ge2}(2^{i-1}-1)\ell_i,
 \qquad \ell_1=J-a-k,\qquad r=q-2J,\qquad L=e+dk-b.
$$
The needed exponent from $Q_h^{r+2k}$ is $L$, so $k\ge0$. Dividing the first binomial coefficient by $\binom{q/2}J$ gives
$$
 \frac{A}{\binom{q/2}J}=
 \sum_{k\ge0,\,(\ell_i)_{i\ge2},\,L\ge0}
 \frac{(J)_{\underline{a+k}}}{(q/2)_{\underline a}(r/2+1)_{\overline k}}
 [t^L]Q_h(t)^{r+2k}
 \prod_{i\ge2}\binom{2^{-i}(q-\sum_{j>i}2^j\ell_j)}{\ell_i}.           \tag{3}
$$
The subscripts denote falling and rising products respectively. Each tuple has finite support. At integer samples the terms with $a+k>J$ vanish, so this follows by cancellation of factorials and it also holds at $N=-1$.

For $J$ on the indicated residue class each summand is continuous. Here $q=(dJ+e-1)/D$ and $r$ are odd, and the coefficient of $Q_h^{r+2k}$ is an integer-valued continuous function by binomial expansion. The valuation of a term is at least
$$
                 k+v(k!)+\sum_{i\ge2}(2^i-1-i)\ell_i .
$$
Indeed $v((J)_{\underline{a+k}})\ge v((a+k)!)$ by integer-valued binomials. Use multinomial integrality to bound the latter below by $v(k!)+\sum_{i\ge2}v((2^{i-1}\ell_i)!)$. Each denominator factor gives a gain of one, the higher binomials cost $i\ell_i+v(\ell_i!)$, and $v((2^{i-1}l)!)=(2^{i-1}-1)l+v(l!)$. This proves uniform convergence to a continuous integral function.

Finally $\binom{q/2}J^2=2^{-2J}(J!)^{-2}\prod_{i=0}^{J-1}(q-2i)^2$. The odd unit product extends continuously in nonnegative integer $J$ and odd $q$. Indeed modulo $2^l$ the factors are periodic with period $2^l$, and repeating a full period $2^l$ times gives product one by the order of the finite unit group. Thus the product depends at most on $J\bmod 2^{2l}$ and $q\bmod2^l$ at this precision. Multiply this unit by the square of (3) to get $B_{h,e}$. This proves (2) without a nonvanishing claim for the interpolation.

## 2. Summing a whole valuation class

Write
$$
        S_h(x)=\sum_{\substack{1\le N\le x\\v(N)=h}}N b_N^2
                        -\mathbf 1_{h=0},\qquad x\in\mathbb N .
$$
Thus $T_x-1=\sum_{h\ge0}S_h(x)$. In particular $S_0(x)<0$ since $T_x\le1-|M|/\pi<1$. For each $h\ge1$, $S_h(x)>0$ for all sufficiently large $x$. Indeed at $N=D(2D-3)$ formula (5) of the reciprocal calculation gives $-N b_N=p_{D-1}>0$. By (2),
$$
                 v(S_h(x))\ge -4(x+1)/d-h .                          \tag{4}
$$

Fix an integer $x_0\ge0$ and increase $x=x_0+dM$ with $M$ a nonnegative multiple of $2D$. Then
$$
          S_h(x_0+dM)=\frac{2^{-2M}}{M!^2}\,L_{h,x_0}(M)               \tag{5}
$$
where $L_{h,x_0}$ is continuous on a neighborhood of zero in $2D\mathbb Z_2$, with $L_{h,x_0}(0)=S_h(x_0)$.

To verify this formula, for each $e$ write $J=M+i$, where
$$
              i\equiv e-1-D\pmod {2D},\qquad di+e-1\le x_0.
$$
These index sets are fixed, bounded above and unbounded below. Keep in the sum $J\ge0$. Then $N=dJ+e-1$ is either positive with $v(N)=h$ or the single added case $h=0,N=-1$. After removing the prefactor in (5) each term is
$$
 2^{-2i}\frac{B_{h,e}(M+i)}{d(M+i)+e-1}
 \begin{cases}
    ((M)_{\underline{-i}})^2 & i\le0,\\
    ((M+1)_{\overline i})^{-2} & i>0 .
 \end{cases}                                                        \tag{6}
$$
Terms with $J<0$ can now be included since the falling product vanishes there at every such sample. The denominator $d(M+i)+e-1$ has fixed valuation $h$. The series for $i\le0$ converges uniformly on $2D\mathbb Z_2$ by the factor $2^{-2i}$. There are only finitely many terms with $i>0$, continuous near zero since their additional denominators are nonzero there. This proves (5).

## 3. Sorting by rational weights

Suppose (1) holds for all sufficiently large $n$ in some arithmetic progression. After replacing each variable by that variable plus one, we have a nonzero polynomial in the sums $\sum_h S_h(a_i n)$ with coefficients in $\mathbb Q[n]$. Let $B$ be its maximum total degree in these variables. Expand each monomial by assigning a height $h$ to each occurrence of a factor. Use the weights
$$
       w_{i,h}=\frac{a_i}{d_h},\qquad d_h=2^{h+1}-1,\qquad
       \lambda=\sum_{\text{occurrences}} w_{i,h}.
$$
Each value of $\lambda$ has finitely many assignments. Every nonempty subset of the possible weights has a largest element. In fact in any sequence of assignments we can pass to a subsequence with fixed monomial, with each height either fixed or increasing strictly to infinity. If any height increases the resulting weights strictly decrease. This excludes infinitely many distinct assignments with equal weight and infinite strictly increasing sequences.

There is at least one group of equal weight whose sum is not identically zero on the tail of the progression. Here it is useful that there is no bound on the heights we can choose. Given any fixed $i$, for all sufficiently large $h$ the number $w_{i,h}$ has only one representation as a single weight. Indeed equality with another $w_{j,k}$ implies that $2^{\min(h,k)+1}$ divides $a_i-a_j$, and $k$ must grow with $h$. Given a monomial of degree $B$, we may choose heights successively such that the sum of the first $b$ weights is unique up to permutation among representations of length at most $b$ for every $0\le b\le B$. For the induction step append a weight with its required $i$ and let $h\to\infty$. If there were competing representations infinitely often, take a subsequence as above. At least one height must diverge since the new sums are distinct. The fixed terms represent the previous sum, hence use exactly $b$ terms by induction, and the remaining single weight must then be the appended term. This contradicts competition.

For this unique representation the polynomial coefficient, a positive integer multiplicity and factors $S_h(a_i n)$ are all nonzero for sufficiently large $n$. Consequently there is a largest weight $\lambda$ with group sum $W_\lambda(n)$ not identically zero **on the prescribed set of integers where (1) is assumed**, taking an arbitrary fixed lower cutoff there. This is a statement about exact functions on that set. All larger groups vanish there, without any need for a uniform starting point across eventual identities. If there is no smaller weight, the relation is already impossible. Otherwise there is a largest smaller weight $\lambda'<\lambda$. Equations (1) and (4) now imply
$$
        v(W_\lambda(n))\ge -4\lambda' n-O(\log(n+2)).                  \tag{7}
$$
For each fixed $n$ only finitely many heights are active, with $h\le\log_2(\max_i a_i n)$ for any nonzero term. Polynomial coefficients have valuation bounded below and the degree is bounded, so the ultrametric inequality applied to all lower weight groups gives (7).

## 4. A digit lemma

For distinct odd positive integers $k$ in any finite set, the functions $z\mapsto\nu(kz)$ on positive integers are linearly independent over the rationals. Here $\nu$ is binary digit sum. Otherwise take the largest $k$ with nonzero coefficient. First differences have the form
$$
        \nu(k(z+1))-\nu(kz)=k-\sum_{j=1}^k v(kz+j).
$$
Choose positive $z$ tending to $-1/k$ in $\mathbb Z_2$. Among all terms only $v(kz+1)$ tends to infinity. Every other affine factor is nonzero at this point by maximality of $k$, giving a contradiction.

Moreover for any finite collection of distinct integer vectors $\mathbf b$ on these indices, the numbers $\sum_k b_k\nu(kz)$ can be made pairwise separated by any prescribed distance at **one** positive $z$.
 For each pair take a witness to unequal values, giving a finite list $z_1,\ldots,z_l$. Take a positive integral combination of their digit vectors off all the finitely many hyperplanes of equality. For example use multiplicities $1,R,\ldots,R^{l-1}$ for large enough $R$. Repeat this combination as often as needed. It is realized by one number $z$ by concatenating the requested numbers in binary blocks of a common width $L$ with $2^L>\max_{i,k} kz_i$. There are no carries between blocks for any of the products. Multiplying $z$ by an arbitrary power of two preserves all the separations.

## 5. No exponential cancellation in the leading group

Choose $n_0$ in the prescribed set with $W_\lambda(n_0)\ne0$. Take $H$ a positive multiple of the progression modulus and of all $d_h$ in this finite group. Write $n=n_0+H u$ for nonnegative integers $u$ sufficiently close to zero two-adically. In each factor set
$$
       a_i n=a_i n_0+d_h M,\qquad M=a_i H u/d_h=2^b k u
$$
with $k$ odd and $b\ge0$ depending on the factor. Equation (5) applies for $u$ sufficiently divisible by two. By successively separating even and odd integers in a factorial,
$$
 \frac{2^{-2M}}{M!^2}
  = 2^{-4M}\,U_b(k u)\,
          \frac{2^{2k u}}{((k u)!)^2},
 \qquad U_b(y)=
   \prod_{j=1}^b\left(\prod_{i=1}^{2^{j-1}y}(2i-1)\right)^{-2}.         \tag{8}
$$
The odd units are continuous at zero with value one by the same period argument as for (2). The final factorial term has exact valuation $2\nu(k u)$.

Group the assignments at weight $\lambda$ by their count vector $\mathbf b=(b_k)$, where $b_k$ counts occurrences of the odd multiplier $k$ in (8). We have
$$
  2^{4\lambda H u} W_\lambda(n_0+Hu)=
     \sum_{\mathbf b} C_{\mathbf b}(u)
        \prod_k\left(\frac{2^{2k u}}{((k u)!)^2}\right)^{b_k}.          \tag{9}
$$
The coefficients $C_{\mathbf b}$ are continuous at zero by (5), (8) and the polynomial coefficients. At least one is nonzero at zero, since their sum there is $W_\lambda(n_0)$. Use the digit lemma to choose $z$ for which all the finite values
$$
       v(C_{\mathbf b}(0))+2\sum_k b_k\nu(k z)
$$
are distinct. Now let $u=2^p z$ with $p\to\infty$. The nonzero coefficients at zero have their original valuations eventually, and all others have valuations tending to infinity. The factorial terms have unchanged valuations. Hence (9) has a unique term of least valuation for all sufficiently large $p$, and the left side has bounded valuation. This contradicts (7), proving the theorem.

## 6. Consequence and limitation

For a fixed rational update $Y(2n)=R(n,Y(n))$ of $d$ coordinates with rational readout $T_n$ and denominators defined on a tail, the $d+1$ outputs through $T_{2^d n}$ are rational in $n,Y(n)$. They are algebraically dependent over $\mathbb C(n)$ by elimination in $d$ formal state variables. The same argument works for any single integer dilation greater than one. The theorem rules this out even if complex constants are built into the update. It does not forbid arbitrary transformations using special functions, or telescoping in some other ordering. Nor does a relation among the limits imply any identity of the partial sums.

## 7. Even after adjoining individual coefficients

A stronger conclusion rules out certain algebraic telescoping mechanisms directly. For each fixed integer $m$ write $A_{N,m}=[c^m]\Phi(c)^N$ as in the reciprocal calculation. Include any finite collection of the sequences
$$
              A_{a n+b,m},\quad a\in\mathbb Z_{>0},\quad b,m\in\mathbb Z.
$$
This includes individual shifted and dilated Laurent coefficients $b_{a n+b}$ by rational scaling in $n$. On any arithmetic progression, in an eventual polynomial identity among the $T_{a_i n}$ **with coefficients polynomial in these extra sequences and $n$**, each coefficient must itself vanish eventually on the progression. Again complex coefficients are allowed. Rational functions are permitted after clearing denominators defined on the tail.

We give the proof with the quantifiers because the ring of eventual sequences can have zero divisors. A nontrivial relation would give a rational one by expanding the finitely many complex constants in a basis over $\mathbb Q$ and retaining a component with at least one coefficient not eventually zero. Translate as before to $T_{a_i n}-1$. Discard coefficient functions eventually zero and let $B$ be the largest remaining total degree in those variables. Select $n_0$ in the tail with a nonzero coefficient of this degree and all the affine indices positive and larger than the corresponding $m$.

Restrict to a further progression through $n_0$ fixing each valuation $h=v(a n+b)$ and each residue $e$ of $a n+b-m\bmod d_h$. For a single extra sequence on this progression put $J=(a n+b-m-e)/d_h$. Just as in (2)–(3),
$$
           A_{a n+b,m}=\frac{2^{-J}}{J!}\,B_{h,e,m}(J),                       \tag{10}
$$
with $B_{h,e,m}$ integral and continuous on the class $J\equiv e+m-D\bmod 2D$.
 In (3) change $q$ to $(d_hJ+e+m)/D$ and keep the same $r=q-2J$, $L=e+d_h k-b'$ where $b'$ is the summation shift denoted by $b$ in (3). Use the odd product without the square. The same proof applies verbatim to its continuity.

Give this extra factor weight $a/(2d_h)$ and count its odd multiplier with multiplicity one, while a full sum factor $S_h(a_i n)$ has weight $a_i/d_h$ and now counts its odd multiplier twice. With these conventions (7) and the leading-group contradiction remain valid whenever at least one group is nonzero. Indeed for $n=n_1+Hu$ at any base point $n_1$ of the refined progression choose $H$ divisible also by the fixed $d_h$ of the extra factors. In (10) write $J=J(n_1)+M$ with $M=aHu/d_h$. Besides the common factor $2^{-M}/M!$ the remaining function is continuous at zero by division by the fixed finite product $(M+1)_{\overline{J(n_1)}}$. Splitting this single factorial as in (8) gives a unit continuous at zero times
$$
                 2^{-2M}\frac{2^{k u}}{(k u)!},\qquad M=2^b k u,
$$
and the last fraction has valuation $\nu(k u)$. Hence the same digit separation applies. The uniform valuation estimate for each extra factor also follows from (10).

It remains to ensure a nonzero group after including the full sums. Take the chosen degree-$B$ coefficient, separate its finitely many monomials in the extra factors by their total weight, and choose a weight $\lambda_0$ with nonzero combined value at $n_0$. The combined function for this coefficient and weight is nonzero at arbitrarily large integers on the refined progression. Indeed (9) and the digit lemma at $n_0$ give nonzero values with valuation equal to $-4\lambda_0 Hu+O(1)$ along a suitable sequence, without needing (7).

All base weights supplied by the extra factors of the original polynomial form a finite set $\Lambda$. Append one weight $a_i/d_h$ at a time for the occurrences of the chosen full-sum monomial. Starting from $\lambda_0$, the uniqueness induction of §3 applies to representations consisting of **one** base weight from $\Lambda$ and at most the given number of appended terms. In the subsequence argument pass also to a fixed competing base weight. The conclusion forces the same base weight and the identical list of appended terms up to permutation. In particular at the end the resulting group is exactly a positive integral multiplicity times the chosen combined coefficient times the specified $B$ factors $S_h(a_i n)$. Those factors are eventually nonzero. This is the required nonzero group, so (7)–(9) give the contradiction.

For example an antidifference $U(n)-U(n-1)=n b_n^2$ valid for all large indices cannot have $U(n)$ determined by any polynomial equation over those finitely many single coefficients, with coefficients not all eventually zero. Otherwise $U(n)=T_n+\text{constant}$ gives a forbidden identity. This includes a fixed algebraic certificate in the index and a bounded window of the Laurent coefficients, even allowing arbitrary shifted integer dilations. Partial sums at $a_i n+b_i$ with distinct positive slopes are covered as well, since the finitely many endpoint terms can be absorbed into the coefficient ring.

## 8. Several weighted sums at once

For a rational $0<z\le1$, $v(z)\ne4$, and integer $k$ define
$$
          T_{x,z,k}=\sum_{1\le N\le x} N^{k+1} z^N b_N^2.
$$
When $z=1$ require $k\le0$. The conclusion of §7 holds for **any finite list of distinct triples $(a,z,k)$** giving the variables $T_{a n,z,k}$. The slopes $a$ are positive integers and may repeat freely in distinct triples. In particular the ordinary partial sum, its successive inverse-index sums and the partial sums of every derivative at $1/2$ are algebraically independent in the sense of (1). For ordinary derivatives use the invertible triangular change between falling factorials and powers. We include all these weights to allow cancellation between different candidate auxiliary sums. The excluded valuation is a resonance of the method at height zero.

Use $d=d_h$ and write $\rho=v(z)$. There is no equality $\rho=4/d$ since $d$ is odd and $\rho\ne4$. Define
$$
 S_{h,z,k}(x)=
 \begin{cases}
 \displaystyle\sum_{\substack{1\le N\le x\\v(N)=h}}N^{k+1} z^N b_N^2
      -\mathbf1_{h=0}(-1)^k z^{-1}, & \rho<4/d,\\[4pt]
 \displaystyle-\sum_{\substack{N>x\\v(N)=h}}N^{k+1} z^N b_N^2, &\rho>4/d .
 \end{cases}                                                         \tag{11}
$$
The latter sum is two-adic. It converges by (2), which gives a valuation bound $(\rho-4/d)N-4/d+(k-1)h$ on a single term. In the second case the exponent $\rho-4/d$ is bounded below by a positive constant for our finite list, uniformly over those heights, so the sum over heights of these tails also converges.

Thus $\sum_h S_{h,z,k}(x)$ differs from $T_{x,z,k}$ by a two-adic constant independent of $x$. First descend any proposed relation to a rational relation as in §7, then make these translations over $\mathbb Q_2$. Its highest total degree part is unaffected by translation. Give a full factor at slope $a$ the weight
$$
                         a/d_h-a\rho/4.                                \tag{12}
$$
A single additional coefficient has the weight of §7. There are again just finitely many base weights, now incorporating the constant shifts $-a\rho/4$. All group values have finitely many assignments by the argument of §3, and every nonempty collection of weights has a largest. For $x=a n$,
$$
           v(S_{h,z,k}(x))\ge -4(a/d_h-a\rho/4)n-O(\log(n+2))           \tag{13}
$$
uniformly in $h$. In the first case of (11) only $h\le\log_2 x$ or $h=0$ contribute. In the second case use $h\le\log_2 N$ and absorb the excess logarithm by the positive linear growth in $N-x$. Thus (7) follows as before once there is a nonzero group, even for negative weights. The summation over assignments at a fixed $n$ is unconditionally convergent in $\mathbb Q_2$, since there are finitely many factors and each height sequence tends to zero.

### Leading groups with a negative weight

In place of (5) we need only the following statement at nonnegative integers $M=2^p Z$ with $Z$ any fixed positive integer and $p\to\infty$:
$$
          \frac{S_{h,z,k}(x_0+dM)}
                    {\,2^{-2M}z^{dM}/M!^2\,}\ \longrightarrow\
                  S_{h,z,k}(x_0)\qquad\text{in }\mathbb Q_2.           \tag{14}
$$
Indeed the terms in (6) acquire the factors $(d(M+i)+e-1)^k z^{di+e-1}$. In the first case they still run through $di+e-1\le x_0$. In the second case take the negative of the terms on $di+e-1>x_0$ instead. In this second range $i\ge0$. For fixed $i$ the convergence at $M=0$ follows as before. For nonzero terms the factorial ratio contributes
$$
     v\!\left(2^{-2i}\frac{M!^2}{(M+i)!^2}\right)
         = -4i+2\nu(M+i)-2\nu(M)\ge-4i-2\nu(Z).
$$
Thus the valuations are bounded below by $(d\rho-4)i-O_{h,Z,z,k}(1)$, tending to infinity in the respective infinite directions. This proves (14).

The odd unit of $z^{dM}$ tends to one as $p\to\infty$, and its valuation $\rho d M$ is included in (12). Consequently (9) holds with exactly the same digit factors, with coefficients converging to their values at zero along $u=2^p Z$ for each fixed $Z$. These values at zero do not depend on $Z$. This is sufficient to choose $Z$ using the digit lemma and obtain the same contradiction with (7).

### Independence of the weight directions

For any fixed slope $a$ consider vectors with coordinates indexed by the $(z,k)$ occurring at this slope. At all sufficiently large heights the coordinates of (11) fall into two families, according as $\rho\le0$ or $\rho>0$.

For the first family let $x\to\infty$ in the usual real sense. Its vectors at all heights above any fixed cutoff span the corresponding real coordinate space. Indeed a nonzero real combination of the functions $N^k z^N$ has strict constant sign for all sufficiently large $N$, by first taking the largest $z$ and then the largest $k$ there. The supports of the sums eventually lie beyond that point, and every large height contains a nonzero $b_N$. The sums converge by the assumptions on $k,z$ and the area theorem. Consequently for finitely many suitable heights a maximal minor of the first family is nonzero at all sufficiently large $x$. At such finite $x$ this is a nonzero rational determinant and hence also nonzero over $\mathbb Q_2$.

For the second family take the full two-adic tails with $x=0$ in (11). Above any fixed height these vectors span the corresponding space over $\mathbb Q_2$. In fact their first nonzero index at large height is
$$
       N_h=D(2D-3),\qquad N_h b_{N_h}^2=p_{D-1}^2/N_h .
$$
The valuation of this last factor is $-4(D-1)+2\nu(D-1)-h=-4N_h/d_h+O(h)$. All later indices are at least $N_h+2D$, so (2) bounds the valuation of their sum with weight $(z,k)$ below by
$$
        (\rho-4/d_h)N_h+D-O_{z,k}(h)
$$
for large $h$. For a nonzero linear combination of the first terms with coefficients $\lambda_{z,k}\in\mathbb Q_2$, take the smallest active $\rho>0$. At this $\rho$ the remaining factor
$$
             \sum_{v(z)=\rho}\lambda_{z,k}\,N_h^k
                                      (2^{-\rho}z)^{N_h}
$$
has valuation $O(h)$ for large $h$, with the sum taken over all active pairs at this valuation. Indeed for even exponents $x=N_h$ tending to zero two-adically this is the value of a nonzero meromorphic germ at zero. For an odd rational unit $u>0$, $u^x=\exp((x/2)\log(u^2))$ there, using $u^2\in1+8\mathbb Z_2$. The logarithms for distinct positive units are distinct by inversion with the exponential. After clearing negative powers the distinct exponentials are independent over polynomials, for example by applying powers of the operators $\partial_x-\log(u^2)/2$ to annihilate all but one exponential. The order of the germ gives the stated valuation since $v(N_h)=h$.
 Thus the first terms for the least active $\rho$ cannot be canceled by any later terms or higher valuations. This proves spanning.

### Existence of a nonzero group with repeated slopes

As in §7 choose a top-degree coefficient nonzero at some $n_0$ on the refined progression, and one initial weight at which it is nonzero. In assigning base weights now include the offsets $-a\rho/4$ for the top-degree monomial as well as the extra factors. Thus we fix its base weight $\lambda_0$ and its **multiset of slopes**, without fixing the weight directions $(z,k)$. The polynomial made of all terms of this degree with the same base weight and slope multiset has a nonzero coefficient at arbitrarily large $n$ on the refined progression. This follows by applying the last paragraph of §7 to just the chosen coefficient, since the offset from its full-sum variables is fixed. At any such $n$ this polynomial defines a nonzero multilinear form on one coordinate space per occurrence of a slope, symmetric in the slots of each given slope. Use ordinary polarization over $\mathbb Q_2$ or distribute each monomial equally over the permutations of its equal-slope slots.

Choose for each slot a finite collection of heights as in the first spanning argument. Choose all heights in succession large enough that any selection of distinct heights from them with their prescribed slopes, at most $B$ in total, has the uniqueness property of §7 after adding $\lambda_0$. This is possible by the same induction for finitely many previous selections and because spanning is available beyond every cutoff. To be explicit, within a slot choose rows one at a time to increase the rank in the limiting first family. Use separate heights even for slots with equal slopes.

Now take $n$ so large that the chosen coefficient is nonzero and all the first-family finite minors are nonzero at $x=a n$. For each slot append further distinct heights larger still, maintaining uniqueness, with $2^h>\max_i a_i n$. At these heights the first-family coordinates vanish, and the second-family coordinates are exactly their full two-adic tails. Select enough to span the second family by the second spanning argument. Thus in every slot the actual vectors of values $(S_{h,z,k}(a n))_{z,k}$ span the entire space over $\mathbb Q_2$ by a block triangular minor. Empty families need no rows.

Some selection of one vector per slot therefore gives a nonzero value of the multilinear form. By uniqueness, the corresponding group sum uses exactly these heights with their prescribed slopes and this base weight. It is the nonzero evaluation times the product of the factorials of the slot counts at each slope, by expansion of the polynomial. Hence a nonzero group exists. Equations (7) and (14) finish the proof of the extension.

The result includes finitely many ordinary integrals with weight $dx/x$ on Taylor polynomials, and finitely many differentiated dilates inside the disk at the specified positive rationals. It is a statement at finite truncations. It does not justify substituting their limits into this obstruction.

## 9. Adding factorials and classical auxiliary sums

The conclusion of §8 also allows the following extra factors in the polynomial coefficients, together with the extra coefficients in §7. Finite rational operations are allowed by clearing denominators defined on the tail.

* Rational-valued functions of $n$ continuous in the two-adic topology on the sufficiently large positive integers, or continuous there separately on each class modulo a fixed integer.
* Integer powers, positive or negative, of $(a n+b)!$ with $a>0$ and $b$ integers, and $z^n$ for any nonzero rational $z$.
* Generalized harmonic sums $H_{a n+b}^{(r)}=\sum_{j=1}^{a n+b}j^{-r}$ for integers $a,r>0$ and $b\in\mathbb Z$.

Thus an algebraic telescoping certificate is excluded even when supplied with factorial ratios, binomial coefficients and the partial sums for finitely many ordinary zeta values at positive integer arguments greater than one. These sequences can have identities among themselves. Our conclusion is still only that each coefficient of a proposed polynomial in the weighted area sums must itself vanish eventually. Nothing here assumes arithmetic independence of actual zeta or Gamma values.

For the first class, refine the progression for continuity. In (7) it suffices to bound its factors below in valuation along the final sequence approaching a chosen integer $n_0$. This follows by continuity, even if their valuations have no global lower bound. For $z^n$ assign weight $-v(z)/4$ with no digit count. The odd unit part is continuous two-adically by periodicity. For $(a n+b)!$ assign weight $-a/4$ and count $-1$ at the odd part of $a H$ on the progression $n=n_0+H u$. Negate both for its reciprocal. Indeed $v(l!)=l-\nu(l)=l+O(\log(l+2))$, so (7) holds with this convention.
 Splitting off $(a H u)!$ leaves the finite product of $a n_0+b$ successive factors, with nonzero value at zero. Iterating the even-odd split on the factorial or its reciprocal gives (9) with a possibly negative digit count. Signed counts were already permitted in the digit lemma. Similarly a Gamma factor $\Gamma(a n+\alpha)$ at positive integral slope with rational $\alpha$ of even denominator uses only the allowed factors. Shift $\alpha$ to a positive argument, use the rising product, and remove the fixed denominator at each step. The remaining odd product is continuous by the argument below (3). Integral intercepts use factorials.

The harmonic terms require one more separation argument. Shifting the endpoint by a fixed integer only costs rational functions. Even slopes reduce to odd slopes plus continuous functions by
$$
     H_{2l}^{(r)}=2^{-r}H_l^{(r)}+\sum_{j=1}^l(2j-1)^{-r}.
$$
The odd sum is continuous on nonnegative integers by periodicity modulo $2^k$ and summing $2^k$ full periods. Give each remaining $H_{a n}^{(r)}$ with odd $a$ weight zero and digit count zero. Its valuation is bounded below by $-O(\log(n+2))$ as required for (7).

### Scaling of the harmonic sums

For positive integers $v_0$ define
$$
   L_r(v_0)=\lim_{p\to\infty} 2^{pr} H_{2^p v_0}^{(r)}
       = H_{v_0}^{(r)}
          +\sum_{j\ge1}2^{jr}
                \sum_{\substack{l\le2^j v_0\\l\ {\rm odd}}} l^{-r}
                   \qquad\text{in }\mathbb Q_2 .                     \tag{15}
$$
The second series converges uniformly in $v_0$, and $L_r(2v_0)=2^{-r}L_r(v_0)$. A fixed nonnegative additive shift in the upper limit in the defining limit is harmless since each added denominator tends to a nonzero integer two-adically. From (15), for fixed positive integers $x,y$,
$$
        L_r(x+2^p y)-2^{-pr}L_r(y)\ \longrightarrow\ L_r(x).
                                                                         \tag{16}
$$
Indeed subtract $L_r(2^p y)$ term by term. The first difference tends to $H_x^{(r)}$ and each odd-sum difference has the indicated limit by continuity and uniform convergence.

**Lemma.** The functions $x\mapsto L_r(a x)$ for finitely many distinct pairs $(a,r)$ with $a$ odd positive and $r>0$ integral are algebraically independent over $\mathbb Q_2$ as functions on the positive integers. The same holds with a common positive integer multiplier $H$ in all arguments.

For a fixed $r$ first prove linear independence. The first difference of $L_r(a x)$ is the sum $\sum_{i=1}^a (a x+i)^{-r}$ plus a bounded two-adic function by (15). Approach $-1/a$ two-adically for the largest active $a$ as in the digit lemma. Only its first summand has a pole there.

Assign variable $(a,r)$ degree $r$. Any relation splits into weighted homogeneous ones by testing $2^p x$ for all $p$ and using scaling. Choose a nonzero weighted homogeneous relation $P$ of minimal degree, and let $r_0$ be the smallest variable degree appearing. Write $L(x)=(L_r(a x))_{a,r}$. Evaluate $P$ at $L(x+2^p y)$ and rescale the entries by $2^{pr}$ individually, which preserves vanishing. Subtract $P(L(y))$, divide by $2^{p r_0}$ and let $p\to\infty$. By (16) this gives
$$
     \sum_a \partial_{a,r_0}P(L(y))\, L_{r_0}(a x)=0
                            \qquad(x,y>0\text{ integers}).
$$
Linear independence forces all displayed derivatives to vanish on $L(y)$. At least one is a nonzero polynomial of smaller degree, a contradiction. A common multiplier $H$ only changes all $a$ by the same odd factor and scales the variables by nonzero constants, proving the lemma.

### Simultaneous separation

Take any finite group of weight $\lambda$ that is not identically zero on the prescribed set. Choose $H$ as in §5 and group contributions further by signed digit count vector and the monomial in the odd-slope harmonic variables, without evaluating that monomial. Discard any such combined coefficient that vanishes identically on the set. Take the largest remaining weighted degree $R$ in the harmonic variables, using degree $r$ as in the lemma. Choose a base point $n_0$ at which some degree-$R$ combined coefficient is nonzero. This is possible since the original group was nonzero somewhere.

Along $n=n_0+H2^p Z$, in addition to $2^{4\lambda H 2^p Z}$ multiply the group by $2^{pR}$. The same factorial separation as in (9) now gives
$$
      \sum_{\mathbf b} C_{\mathbf b,p}(Z)
             \prod_k\left(\frac{2^{k2^p Z}}{(k2^p Z)!}\right)^{b_k}.
$$
As $p\to\infty$ the coefficients tend to $P_{\mathbf b}(L(H Z))$, where $P_{\mathbf b}$ is the weighted degree-$R$ polynomial for this count vector with combined coefficients taken at $n_0$. This follows from (14), the factorial normalizations, continuity at the chosen point and (15) with the fixed endpoint shifts $a n_0$. At least one $P_{\mathbf b}$ is nonzero.

Use the lemma on the product of all the nonzero $P_{\mathbf b}$ to get a positive integer $Z_0$ where they all have nonzero evaluations at $L(H Z_0)$. For positive integers $Z=V+2^b Z_0$ with $V$ fixed, (16) gives
$$
      2^{bR} P_{\mathbf b}(L(HZ))
                  \longrightarrow P_{\mathbf b}(L(H Z_0))
                   \qquad(b\to\infty).
$$
Meanwhile $\nu(k Z)=\nu(k V)+\nu(k Z_0)$ eventually for all the finitely many $k$. By the digit lemma choose $V$ first to separate the finite numbers
$$
      v(P_{\mathbf b}(L(H Z_0)))+\sum_k b_k(\nu(k V)+\nu(k Z_0)).
$$
Then fix $b$ sufficiently large. This gives a single $Z$ for which the limiting nonzero terms have distinct valuations, up to the common shift $-bR$. As in §5 there is a unique surviving term of least valuation for large $p$. Hence on this sequence
$$
           v(W_\lambda(n))=-4\lambda H 2^p Z-pR+O(1).
$$
This suffices both for the nonvanishing on arbitrarily large indices used for the base coefficient in §§7–8, and for the contradiction with (7) for the largest active full group. This proves §9.

The connection to classical constants is restricted to these finite identities. For example a putative identity replacing $T_n$ by an algebraic expression in harmonic sums with a finite Laurent boundary correction is excluded. An asymptotic formula with an error merely tending to zero would require a different test.
