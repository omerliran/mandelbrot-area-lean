# Two-adic interpolation, finite zeros and dyadic independence

Informal mathematics, December 27, 2026, extending [the high coefficient calculation](HighRows.md). I obtain the following statements for the actual quadratic coefficients. Use the notation there,
$$
 A_{N,m}=[c^m]\Phi(c)^N,\quad N\ge1,\quad m\in\mathbb Z,\quad v=v_2,\quad v(0)=+\infty .
$$
For $m>0$ this equals $(N/m)a_{N,m}$, and $A_{N,-1}=-N b_N$ for the exterior Laurent coefficients. All results below allow every fixed integer $m$.

* For each fixed $h\ge0$, **only finitely many** $N$ with $v(N)=h$ have $A_{N,m}=0$. In particular the zero set for each power, including the actual $b_N$, has natural density zero. This does not decide whether the initial combinatorial zeros in (2) exhaust the zero set.
* On $v(N)=h$, writing $D=2^h$ and $J=\lfloor(N-m)/(2D-1)\rfloor$, the exact valuation equals $-J-v(J!)$ plus a nonnegative correction. The correction is controlled on finitely many arithmetic progressions by nonzero restricted analytic functions on $\mathbb Z_2$. Its upper tail in density is exponentially small. In particular $-v(A_{N,m})/N\to2/(2D-1)$ in relative natural density on this stratum.
* Every dyadic arithmetic progression, meaning any class modulo a power of two, has infinitely many positive and infinitely many negative coefficients. This includes all exact valuation strata.
* For any positive integer dilations $d_i$ with pairwise distinct $v(d_i)$ and any fixed integers $m_i$, the sequences $A_{d_i n,m_i}$ are **algebraically independent over $\overline{\mathbb Q}(n)$ as eventual sequences**. In particular there is no fixed algebraic recursion among finitely many dyadic dilates of the individual area summands $n b_n^2$. This obstruction leaves the isolated sum open.

For comparison see [Shimauchi, Taylor Coefficients of the Conformal Map for the Exterior of the Reciprocal of the Multibrot Set, Corollary 1.2](https://www.jstage.jst.go.jp/article/iis/25/1/25_2019.A.03/_pdf/-char/en#page=2). For $m=1$ that result includes the exact valuation at odd $N$ and bounds at even indices. No priority claim is intended. A separate [partial sum argument](DilatedSums.md) treats the actual sums after arbitrary positive integer dilation.

## 1. The restricted analytic function

Fix $h$, set $D=2^h$, $d=2D-1$, and fix $0\le e<d$. On the progression
$$
 N=Dq=dJ+e+m,\qquad q\text{ odd},\qquad
 J=J_0+2D n,\qquad 0\le J_0<2D,\quad J_0\equiv e+m-D\pmod{2D},
$$
take $n\ge0$ with $N\ge\max(1,m)$. Both $q=q_0+2dn$ and $r=q-2J=(e+m-J)/D=r_0-2n$ are odd. I claim that
$$
                A_{N,m}=\binom{q/2}{J}\,\mathcal B_e(n),\qquad
                0\ne\mathcal B_e\in\mathbb Q_2\langle n\rangle,         \tag{1}
$$
where the last ring consists of the power series whose coefficients tend to zero 2-adically. Nonidentity is proved in §§2–3.

Use (3) of [HighRows](HighRows.md), valid also for arbitrary fixed integer $m\le N$. Keep the indices $\ell_i$ for $i\ge2$ and put
$$
 a=\sum_{i\ge2}2^{i-1}\ell_i,\qquad
 b=\sum_{i\ge2}(2^{i-1}-1)\ell_i,\qquad
 \ell_1=J-a-k,\qquad l=e+dk-b.
$$
Here $l$ is the needed degree from $Q_h^{r+2k}$, so $k\ge0$ and $l\ge0$. Write $(x)_{\underline j}$ and $(x)_{\overline j}$ for falling and rising factorials. Dividing the first binomial by $\binom{q/2}{J}$ gives the following expression for $\mathcal B_e$:
$$
 \sum_{\substack{k\ge0,\,(\ell_i)_{i\ge2}\\l\ge0}}
 \frac{(J)_{\underline{a+k}}}
      {(q/2)_{\underline a}(r/2+1)_{\overline k}}\,
 [t^l] Q_h(t)^{r+2k}
 \prod_{i\ge2}\binom{2^{-i}(q-\sum_{j>i}2^j\ell_j)}{\ell_i}.          \tag{2}
$$
The tuples have finite support. At any sampled $n$, the terms with $a+k>J$ vanish by the numerator, so the formula is exact, with no analytic continuation of the binomial prefactor needed.

Here is a global convergence check on the closed 2-adic unit disk. Let $v_G$ be the minimum valuation of coefficients in $n$. For series in $t$ also use the weighted valuation adding $\gamma$ per $t$-degree, where
$$
             \gamma=\frac1D+\frac{1}{4Dd}.
$$
The $Q_j(t)$ and their inverses have weighted valuation zero. The identity
$$
 \log Q_h=\sum_{j=1}^h 2^{h-j}
       \log(1+t^{2^j-1}/Q_{j-1}^2)
$$
shows that $\log Q_h$ has strictly positive weighted valuation. Indeed the term of order $u\ge1$ in the indicated logarithm has bound $h-j-v(u)+\gamma(2^j-1)u$. This is positive if $v(u)\le h-j$. Otherwise write $v(u)=h-j+b'$ with $b'\ge1$. The bound is at least $-b'+\gamma(D/2)2^{b'}>0$ since $\gamma D>1$. Thus $Q_h^{r+2k}=Q_h^{r_0+2k}\exp(-2n\log Q_h)$ converges in the weighted ring with Gauss valuation at least zero. For $h=0$ use $Q_0=1$. In particular the coefficient at $t^l$ costs at most $\gamma l$.

Each half-integer denominator factor in (2) has inverse of Gauss valuation 1, since after doubling the constant is odd and the nonconstant coefficient is even. Each higher binomial has Gauss valuation $-i\ell_i-v(\ell_i!)\ge-(i+1)\ell_i$. Finally
$$
 v_G((J)_{\underline A})=\sum_{u=0}^{A-1}\min(v(J_0-u),h+1)
    \ge\sum_{b'=1}^{h+1}\lfloor A/2^{b'}\rfloor
    \ge (1-1/(2D))A-h-1 .
$$
Hence the summand in (2) has Gauss valuation at least
$$
 -h-1-\gamma e+\frac{k}{4D}
 +\sum_{i\ge2}
 \left((2-\tfrac1{2D})2^{i-1}-(i+1)+\gamma(2^{i-1}-1)\right)\ell_i.
$$
Every displayed weight of $\ell_i$ is strictly positive and they tend to infinity. This proves restricted analytic convergence. A merely continuous interpolation would not suffice.

At integer inputs one has the stronger bound
$$
 v(\text{summand})\ge k+v(k!)+\sum_{i\ge2}(2^i-1-i)\ell_i .             \tag{3}
$$
Indeed $v((J)_{\underline{a+k}})\ge v((a+k)!)$, and by multinomial integrality the latter is at least $v(k!)+\sum_{i\ge2}v((2^{i-1}\ell_i)!)$. Use $v((2^{i-1}\ell_i)!)=(2^{i-1}-1)\ell_i+v(\ell_i!)$. The remaining coefficient from $Q_h^{r+2k}$ is integral, including for negative exponent. In particular $\mathcal B_e$ is integer-valued and
$$
 \mathcal B_e(n)\equiv[t^e] Q_h(t)^r\pmod2.                          \tag{4}
$$
If $e<D$, the right side is odd precisely for $e=0$ or $e=D-2^j$ with $0\le j<h$. If $D\le e<2D-1$, it is odd precisely for $e=D$ and $r\equiv3\bmod4$. Indeed $Q_h\bmod2=\sum_{j=0}^h t^{D-2^j}$, $Q_h^2\equiv1+t^D Q_h$ modulo $(2,t^{2D-1})$, and $Q_h^4\equiv1$ there. These are exact nonvanishing subprogressions valid from the start.

## 2. Why no progression is identically zero

Here is the needed complex-dynamical lemma. Put
$$
 f_m(s)=
 \begin{cases}
 \Psi(1/s)^{-m} & m\ne0,\\
 \log C(s) & m=0,
 \end{cases}\qquad C(s)=s\Psi(1/s),\quad \log C(0)=0.
$$
For every positive modulus $H$ and residue $R$, the filtered Laurent series
$$
            \frac1H\sum_{\omega^H=1}\omega^{-R} f_m(s\omega)            \tag{5}
$$
is singular at infinitely many points of the unit circle, in fact at a dense set. In particular it is never a Laurent polynomial. For $N>0$ its surviving coefficients differ from $A_{N,m}$ by the nonzero factors $m/N$ for $m\ne0$ and $-1/N$ for $m=0$.

Use [Schleicher's rational ray theorem](https://www.numdam.org/item/AST_2000__261__405_0.pdf#page=4) for strictly preperiodic angles. In particular these rays land at Misiurewicz parameters, and the corresponding dynamical rays land at the critical value. The preperiod of the value equals that of the angle, since rays landing on the repelling cycle are periodic. The ray of angle zero lands on the fixed point with just this one access. Indeed the finite cyclically ordered landing set there is permuted in cyclic order with one fixed ray and doubling has just one fixed angle. Its pullbacks along the noncritical forward orbit of a strictly preperiodic critical value are also unique.

Choose $p\ge1$ with the odd part of $H$ dividing $2^p-1$. Take $k\ge2$ a multiple of $p$ with $k>v(H)$, and $\xi$ any primitive $2^k$th root. Then every $\theta_\omega=(\xi\omega)^{-1}$ has exact preperiod $k$ and eventual period dividing $p$. Write $c_\omega=\Psi(\theta_\omega)$ for its radial limit. Put $a_j(c)=f_c^j(0)$, $f_c(z)=z^2+c$, so $a_{k+1}=P_k$. At $c_\omega$ the point $a_{k+1}$ is periodic and $a_{k+p}=-a_k\ne0$ by minimal preperiod. Let $\lambda_\omega$ be the multiplier of the $p$-th iterate there. In particular $|\lambda_\omega|>1$.

### Three arithmetic facts about these parameters

Choose one extension of $v_2$ to the algebraic data, and set $E=2^k-1$.

1. Every $c_\omega$ is a simple root of $a_{k+p}+a_k$, and $v(a_p(c_\omega))=1/E$. Indeed these parameters are algebraic integers by the monic equation. Since $p\mid k$, both summands are multiples of $a_p$, and for $j\ge1$ we have $a_{jp}=a_p+O(a_p^2)$ as a polynomial congruence, because $f_c^p(z)=a_p+O(z^2)$. Also modulo 2,
$$
                 a_{k+p}+a_k\equiv a_p^{2^k}.
$$
The quotient by $a_p$ is therefore of the form
$$
            B(c)=2+a_p(c)^E+2a_p(c)T(c),\qquad T\in\mathbb Z[c].
$$
For the mixed divisibility use that $a_p$ is monic and nonzero modulo 2. At the given parameter $a_p\ne0$, since the critical point is strictly preperiodic. The root equation for $B$ first gives $v(a_p)>0$, then $v(a_p)=1/E$. As $a_p'\equiv1\bmod2$ and $E$ is odd, the leading term of $B'$ has valuation $(E-1)/E<1$ while the other terms have valuation at least 1. This proves simplicity. Thus $P_{k+p}-P_k=(a_{k+p}+a_k)(a_{k+p}-a_k)$ has a simple zero too.

2. Let $r$ be the exact period of the reduced critical point modulo the chosen valuation. It divides $p$, and $v(a_r)=v(a_p)=1/E$ by the same congruence for multiples of $r$. In the periodic segment $a_{k+1},\ldots,a_{k+p}$ exactly $p/r$ entries reduce to zero, all of valuation $1/E$. The others have valuation zero. Hence
$$
                  v(\lambda_\omega)=p+\frac{p}{rE}\in(p,2p).
$$
For $\omega=1$ the periodic point is fixed since the eventual angle is zero, so $r=1$. Conversely $r=1$ implies the point is fixed. Indeed $c_\omega$ reduces to zero, and $f_{c_\omega}$ is strictly contracting on the finite set of cycle points, all of which also reduce to zero.

3. The distinguished $\lambda_1$ cannot equal any $\lambda_\omega$ for $\omega\ne1$. Equality forces $r=1$, so write $z$ for the eventual fixed point and $c=z-z^2$. The critical orbit in the coordinate $u=(x-z)/z$ starts at $-1$ and obeys
$$
                 u_{j+1}=z u_j(2+u_j),\qquad u_k=-2.
$$
The polynomial $R_k(z)=2+u_k(z)$ has degree $E$, constant 2, and reduction $z^E$ modulo 2. It is Eisenstein, and its roots have valuation $1/E$. Equal $p$-step multipliers would give two roots differing by a factor $\eta$ with $\eta^p=1$. Over $\mathbb Q_2(\eta)$ the ramification index is a power of two, since adjoining roots of odd order is unramified and the remaining extension has power-of-two degree. The valuation denominator $E$ is odd, so a root still forces extension degree at least $E$. Hence $R_k$ remains irreducible. The two polynomials $R_k(\eta z)$ and $R_k(z)$ therefore agree, since they have a common root, the same degree and the same constant. But their coefficients at both $z^k$ and $z^{k+1}$ are nonzero for $k\ge2$. Indeed in $u_k$ they are $-2^{k-1}$ and $2^{k-2}$ by the recurrence. Thus $\eta=1$, giving the same parameter. The distinguished parameter has a unique ray by the fixed-point and pullback observation above, a contradiction.

In particular $\lambda_1$ differs from $2^{pj}$ and from every $\lambda_\omega^j$ for $j\ge2$ by valuation. This excludes higher-order resonances even if some other multiplier has smaller complex modulus.

## 3. Turning these facts into a boundary singularity

For clarity, the local expansion needed here is justified as follows. Fix one $\omega$, let $c_*=c_\omega$, and analytically continue the periodic point $z(c)$ with $z(c_*)=P_k(c_*)$. The function $P_k(c)-z(c)$ has a simple zero there by §2.1 and $\lambda_\omega\ne1$. Let $\chi_c$ be a holomorphic Koenigs coordinate for $f_c^p$ near $z(c)$, vanishing there with derivative one. Its dependence on $c$ is holomorphic by applying the convergent linearization to the uniformly contracting local inverse. Denote the multiplier by $\lambda(c)$.

Choose a common sufficiently small $t_0>0$ for the finitely many rays. Write
$$
 c_n=\Psi(\theta_\omega\exp(t_0\,2^{-k-pn})),\qquad
 \Theta=\theta_\omega^{2^k}.
$$
Then for all large $n$,
$$
 \chi_{c_n}(P_k(c_n))=\lambda(c_n)^{-n}
             \chi_{c_n}\!\left(\psi_{c_n}(\Theta e^{t_0})\right),       \tag{6}
$$
where $\psi_c$ is the dynamical exterior inverse. Indeed at $c_*$ the ray at $\Theta$ lands at the selected cycle point. The compact segment from potential $t_0/2^p$ to $t_0$ lies in a linearization neighborhood and persists there for nearby parameters. Its endpoints are connected by the local inverse of $f_c^p$ by continuity and uniqueness of that inverse. Iterating this inverse continues the ray to smaller potentials. For $c_n$ the entire desired segment lies above critical escape height, since the lowest potential is $2^k\log|\Phi(c_n)|$ and the dynamical critical point height is $\log|\Phi(c_n)|/2$. Hence the lifted ray is the actual dynamical ray, by uniqueness of lifting on this exterior. Its last point is $P_k(c_n)$ by the parameter-coordinate identity. The rightmost Koenigs value in (6) is nonzero and holomorphic near $c_*$.

Write $\delta_n=c_n-c_*$ and $\lambda_*=\lambda(c_*)$. Equation (6) has the form
$$
          \delta_n=\lambda_*^{-n}D(\delta_n)e^{nH(\delta_n)},
               \qquad D(0)\ne0,\quad H(0)=0
$$
with analytic functions $D,H$. First $\delta_n$ decays exponentially by (6) and simplicity. Rescale $X=n\delta_n$, $Y=n\lambda_*^{-n}$ and $T=1/n$. The equation $X=Y D(TX)\exp(H(TX)/T)$ is analytic at the origin, with a unique analytic solution there. Equivalently by Lagrange inversion, for any local analytic $F$ and any fixed $l$,
$$
 F(c_n)-F(c_*)=\sum_{j=1}^l p_j(n)\lambda_*^{-jn}
            +O_l(n^l|\lambda_*|^{-(l+1)n}),
$$
where $p_j$ is polynomial of degree at most $j-1$ and $p_1=F'(c_*)D(0)$. The analytic rescaling gives the uniform remainder. For $F(c)=c^{-m}$ when $m\ne0$, or $F(c)=\log c$ when $m=0$, the first coefficient is nonzero. In the logarithmic case $\log C$ differs from this local function by a locally analytic term in $s$.

Suppose (5) continued holomorphically near $\xi$. Its values on $s_n=\xi\exp(-t_0\,2^{-k-pn})$ then have ordinary Taylor expansions in $2^{-pn}$. Subtract the constants and expand both sides to errors $o(|\lambda_1|^{-n})$. This would give a finite exponential-polynomial identity to that precision, with a nonzero term at $\lambda_1^{-n}$ that no other term matches by §2. Such an identity is impossible. Group equal complex bases, divide first by the greatest modulus to power $n$ and the greatest polynomial degree there, and take the Cesàro mean square of the resulting finite sum of unit phases. Its nonzero coefficients cannot tend to zero. Remove successive larger groups until reaching the distinguished modulus. This proves the singularity. The allowed $\xi$ are dense, so each filter has a natural boundary.

For $m>0$ alone there is a shorter proof of the nonidentity needed for (1). At $s=1$ in (5) for an even modulus the summand at $\omega=-1$ has valuation $-m$ because $\Psi(-1)=-2$. All other summands before division by $H$ have strictly greater valuation. A parabolic parameter has valuation $-2$ since its neutral cycle has multiplier a unit, and if $v(c)<0$ all cycle points have valuation $v(c)/2$ by escape in the nonarchimedean norm. For a strictly preperiodic parameter with $v(c)\ge1$, every $a_j$, $j\ge1$, has valuation $v(c)$, and the finite eventual cycle is fixed by contraction. The only possibility is $c=-2$. Indeed $a_2-a_1=c^2$, and at every later index the differences have valuation $>1+v(c)$ by factoring the difference of squares. A final equality $a_{j+1}=-a_j$ before reaching the fixed point requires difference valuation $1+v(c)$, hence $j=1$ and $c=-2$. Its parameter ray is unique. Thus (5) cannot vanish identically. For positive $m$ there are no nonpositive Laurent powers to discard.

## 4. Consequences of the interpolation

The progression in (1) has modulus $2Dd$. If its analytic correction vanished identically, (5) on this progression would be Laurent polynomial, contrary to §§2–3. By Strassmann's theorem a nonzero restricted analytic function on $\mathbb Z_2$ has only finitely many zeros. Equivalently factor out a linear term at each zero by convergent power-series division, reducing the largest index of a coefficient of maximal 2-adic norm each time. As there are only $d$ choices of $e$, this proves the finite-zero assertion for each $h$. The total zero set has density zero by discarding all $h\ge H$ at upper density cost $2^{-H}$.

More precisely on each progression,
$$
 v(A_{N,m})=-J-v(J!)+v(\mathcal B_e(n)).
$$
Indeed the binomial numerator has exactly $J$ halves with odd numerators. On small disjoint disks around the finitely many roots $\alpha_i\in\mathbb Z_2$ the last valuation is $c_i+b_i v(n-\alpha_i)$, with $b_i$ the positive root multiplicity. Elsewhere it is bounded by compactness and continuity. Thus the density of correction at least $L$ for large integer $L$ is exactly $\sum_i2^{-\lceil(L-c_i)/b_i\rceil}$, with the empty sum allowed. This gives the exponential tail, including a description of the exceptional congruence classes. The correction is nonnegative by (3). As $v(J!)=J-\nu(J)$, where $\nu$ denotes binary digit sum, we obtain
$$
        \frac{-v(A_{N,m})}{N}\longrightarrow\frac{2}{2D-1}
          \quad\text{in relative density on }v(N)=h.                   \tag{7}
$$
Infinite valuations at zeros can be omitted. The same conclusion holds after restriction to any fixed positive-density arithmetic subprogression inside the stratum. For all $N$ together, the limiting distribution of $-v(A_{N,m})/N$ is the discrete mixture of these values with weights $2^{-h-1}$. The conclusions hold for $a_{N,m}$, $m>0$, and $b_N$ by the displayed factors in the definitions.

The result gives finitely many candidates for 2-adic zeros at each fixed $h,m$, but deciding whether a nonrationally specified 2-adic root is a nonnegative integer is a separate issue. I did not prove that the initial zeros from [HighRows](HighRows.md) are the only zeros.

## 5. Sign changes in every dyadic progression

Take (5) with $H$ a power of two and any $R$. Denote its real coefficients by $g_n$. At the positive radius all terms except $\omega=1$ land at strictly preperiodic angles. They approach their endpoints with positive power speed in the external potential $t\downarrow0$, by the elementary repelling-ray lift used in (6) with the initial potential in a compact fundamental interval. This estimate only needs finite order of vanishing of the analytic critical relation. For the positive real ray,
$$
                   \Psi(e^t)-1/4=O((\log(1/t))^{-2}).
$$
For instance in the real recurrence $x_{j+1}=x_j+x_j^2+b$ with $b=c-1/4>0$, $x_j=P_j(c)-1/2$, the number of steps to escape is $O(1/\sqrt b)$ by summing residence times on dyadic bands around $\sqrt b$. The potential is comparable to $2^{-j}$ at a fixed escape threshold. Hence the filtered function $G$ has
$$
            |G(1)-G(e^{-t})|=O_H((\log(1/t))^{-2}).
$$
Now take $\xi=e^{2\pi i/3}$. The $\omega=1$ term lands at $-3/4$ and every other term is strictly preperiodic again. Near $-3/4$ the exterior Green function satisfies $g(c)\le C\exp(-c_0/|c+3/4|)$ by the following short orbit argument. Set $c=-3/4+\epsilon$, let $\alpha(c)$ be the fixed point near $-1/2$, and put $\lambda=2\alpha(c)=-1+O(\epsilon)$. In the coordinate $w=z-\alpha(c)$ the second iterate is
$
        T(w)=\lambda^2w+\lambda(1+\lambda)w^2+2\lambda w^3+w^4.
$
At $\epsilon=0$ the starting value $c-\alpha(c)=-1/4$ tends monotonically to zero under $T$, staying negative. In $Y=1/w^2$ the recurrence for $|Y|$ large has the form
$
        Y_{\rm next}=Y+4+O(|\epsilon|\,|Y|+|Y|^{-1/2})
$
by expansion of the reciprocal square. After a fixed number of initial steps $\Re Y$ is arbitrarily large at the central parameter, and remains so with bounded $|Y|$ for sufficiently small $\epsilon$. Choose this initial real part large, then choose $\delta>0$ small. As long as $|\epsilon|\,|Y|\le\delta$ the error is less than one, so $\Re Y$ increases and $|Y|$ grows by at most five per step. This keeps the orbit bounded for at least a constant times $1/|\epsilon|$ steps. Applying the Green functional equation to the bounded terminal value proves the estimate.

This bound alone gives
$$
            |G(\xi)-G(\xi e^{-t})|\gtrsim_{H,m}(\log(1/t))^{-1}.
$$
Here the local analytic function of the landing point has nonzero derivative, also for $\log C$ up to its analytic summand. These two estimates are incompatible with eventual constant sign. Indeed then the radial limit at one forces absolute summability by monotone convergence after a finite correction. The modulus of every angular difference is at most $\sum_{n>0}|g_n|(1-e^{-nt})+O(t)$, which is bounded by the first radial difference plus $O(t)$.

More quantitatively each of the positive and negative tails separately has absolute sum at least a constant times $1/\log N$ beyond $N$. If absolute summability fails then both tails have infinite mass by the finite radial Abel limit at one. Otherwise take $t=N^{-3}$. The signed weighted difference is $O((\log N)^{-2})$ while the absolute weighted difference is at least a constant times $1/\log N$. Terms $n\le N$ contribute only $O(N^2t)$ by boundedness of the coefficients. For $m\ne0$ this applies directly to the Laurent coefficients of the corresponding power. For $m=0$ it applies to the coefficients of $\log C$, with signs reversed and the factor $n$ restored for $A_{n,0}$. In every case both signs occur infinitely often.

## 6. No algebraic closure across dyadic dilations

Take finitely many $d_i>0$ with pairwise distinct $h_i=v(d_i)$ and arbitrary fixed integers $m_i$. Suppose a nonzero polynomial relation over $\overline{\mathbb Q}(n)$ holds among $A_{d_i n,m_i}$ for all large integers $n$. Clear denominators. Restrict to $n=2^r u$ with odd $u$ and fixed $r$. By (7), on a common relative density-one subset of these $u$,
$$
       -\frac{v(A_{d_i2^r u,m_i})}{u}
             \longrightarrow \frac{2d_i\,2^r}{2^{h_i+1}2^r-1}.
$$
The finite set of functions $2d_i X/(2^{h_i+1}X-1)$ is linearly independent over the rationals, by their distinct simple poles. Hence for all sufficiently large fixed $r$, all distinct monomials of the proposed relation have distinct limiting slopes. The nonzero polynomial coefficients in $n$ contribute only $O(\log n)$ to valuations under a fixed extension of $v$, by clearing a constant denominator and taking the algebraic norm to $\mathbb Q$. Thus a unique term has least valuation for a relative density-one set of $u$. This contradicts the proposed equality.

In particular no nonzero algebraic relation over $\overline{\mathbb Q}(n)$ holds eventually among the finitely many entries $b_n,b_{2n},\dots,b_{2^r n}$, or among their individual weighted squares. More generally this excludes a finite rational dyadic state over algebraic constants producing those values. Indeed if $Y(2n)$ is rational in $n,Y(n)$ and $n b_n^2$ is rational in $n,Y(n)$ with all required denominators nonzero on a tail, then more than $\dim Y$ successive outputs are algebraically dependent by elimination in the formal state variables. This contradicts the preceding conclusion, regardless of the initial state. For fixed arbitrary complex constants one can also descend an eventual polynomial relation to rational coefficients by linear algebra on its finite set of monomials evaluated on these rational sequences.

This obstructs direct finite-dimensional recursions of the stated type. It leaves open recursions with uncontrolled offsets or growing state, cancellations after summing blocks, and the value of $\sum n b_n^2$ as an isolated scalar. In particular no inference about membership of the isolated constant in the allowed grammar is justified.

The obstruction also covers a full binary recurrence for the **partial sums** $T_n=\sum_{k\le n} k b_k^2$. Suppose $Y(2n)$ and $Y(2n+1)$ were rational in $n,Y(n)$ and $T_n$ a rational readout. Then $(Y(n),Y(n-1))$ closes under doubling, since $2n-1=2(n-1)+1$, and $T_n-T_{n-1}$ is a rational readout of this augmented state. This is excluded. The same reasoning allows finitely many bounded offsets $Y(n+j)$ as inputs to both transitions and the readout. If $|j|\le B$, augment by $Y(n+l)$ for $|l|\le2B+2$. The transition for $Y(2n+l)$ uses only indices $n+\lfloor l/2\rfloor+j$ inside this augmented interval. For fixed algebraic transition equations with leading coefficients nonzero on the actual branch, one may alternatively use a nonprincipal ultraproduct. For any proposed finite list of dyadic outputs, choose a subsequence avoiding each of the countably many nonzero polynomial relations over $\overline{\mathbb Q}(n)$ eventually. This is possible by applying the preceding nonidentity result to successive finite products. Their ultraproduct values are algebraically independent over $\overline{\mathbb Q}(n)$, whereas algebraic transition equations with nonzero leading coefficients make each output algebraic over the field generated by $n$, the augmented initial state and finitely many constants. Taking the list longer than this finite bound on transcendence degree is impossible. The argument requires a genuine algebraic readout and a bounded collection of equations. It does not treat arbitrary special-function transitions.
