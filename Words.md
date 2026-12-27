# Counting every component at the parabolic degenerations

Informal proof, with counts independent of any exceptional-area theorem. We use [Root motion](RootMotion.md) to label the bidisk sheets, and the return maps and derivatives of [Fourth-order rescaling](Blowup.md). A label of period $p\ge2$ means a polynomial attracting component of that period continued at fixed multiplier $w$ in the slice where the other attracting cycle is fixed with multiplier $\lambda$. Its center means $w=0$.

The degeneration can send entire sheets to one point in the first rescaling. This note counts the lost sheets exactly by allowing repeated visits near the limiting critical point. It also distinguishes repeated visits from repetition of an identical finite word. These are different even at prime periods.

Fix $\omega$ of exact order $q\ge2$ and approach with $\lambda=\omega(1-h)$ for real positive $h$ tending to zero. Write
$$
             x=z^q,\qquad R=z+\cdots+z^{q-1}.
$$
Count centers of periods **dividing** $n$, excluding period one, with weight $z^n$. An exact period $p$ center therefore contributes $z^p/(1-z^p)$. We prove the following list is exhaustive for labels assigned to this particular $\omega$ by Root motion.

* Regular centers, given by attracting centers of $G_T(Y)=Y+1/Y+T$, contribute $x/(1-2x)$.
* Fix a parameter $T_0$ for which $G_{T_0}^k(-1)=0$ for the first time at $k$. There are exactly $2^{k-1}$ such parameters. A finite route from near $-1$ to the next visit near $-1$ through one or more jumps has counting series
$$
                   W_k=\frac{x^k R}{1-2x-R+2Rx^k}.                    \tag{1}
$$
  A specified ordered tuple of $r$ such routes at this same parameter yields **$2^{r-1}$** centers counted at its total length. Thus this $T_0$ contributes $W_k/(1-2W_k)$.

The sum per root is
$$
 \boxed{\displaystyle
      \frac{x}{1-2x}+\sum_{k\ge1}2^{k-1}\frac{W_k}{1-2W_k}
         =\frac{x}{1-2x-R}
         =\frac{1-z}{1-2z}\frac{z^q}{1-z^q}.}                         \tag{2}
$$
This recovers the ordinary limb count by local dynamics. Formula (1) and the individual multiplicities give a finer decomposition. The counts do not determine the areas.

## 1. Simplicity at the limiting parameters

Write $G_T^i(-1)=P_i(T)/Q_i(T)$ with $P_1=T-2,\ Q_1=1$. The recurrence is
$$
          P_{i+1}=P_i^2+T P_iQ_i+Q_i^2,\qquad Q_{i+1}=P_iQ_i .
$$
The polynomials stay coprime and have degrees $2^{i-1},2^{i-1}-1$ with positive leading coefficients by induction. A root of $P_i$ is a first hit on zero, since zero then maps to infinity. A root of $P_i+Q_i$ means that $-1$ is periodic with period dividing $i$. In both cases $\Re T>0$ by the strict real-part decrease in the left half-plane for $\Re T\le0$.

The first hits on zero are simple by [Blowup, §1](Blowup.md). The same proof gives simplicity at a first return to $-1$. Indeed if $G_T^s(-1)=-1$ for the first time at positive $s$, the orbit $x_1,\ldots,x_s$ is distinct, avoids zero and $+1$, and $x_s=-1$ is the only critical point on the list. The inverse-derivative recursion stops at $x_s$ and requires division only at the earlier points. A simple pole of a quadratic differential at a simple critical point still contributes at most a simple pole at the critical value under pushforward. In local square coordinates the odd power with exponent $-3$ in the inverse square root cancels between the two branches. The only possible uncanceled finite poles are again at the two critical values, and the argument at infinity is unchanged. Thus $\partial_T G_T^s(-1)\ne0$. For a multiple of $s$ the derivative is the same, since the return map has zero dynamical derivative there. This proves the counts $2^{i-1}$ in each case.

There is no duplication by the sign of $T$ since these points lie in the right half-plane. In the coordinates of Blowup let $\tau=-qh/T$, $C=-1/(1+\tau)$ and $f$ be the map in $Y=(X-1)/\tau$, with $X$ the marked dynamical coordinate. Put $\mathcal R=f^q$. Each regular center $G_T^s(-1)=-1$ of exact period $s$ gives a simple center solving $\mathcal R^s(C)=C$ by analytic continuation at $h=0$. Its exact period for the original map is $qs$. Intermediate regular phases have $X$ limiting to a nontrivial root of unity. This gives the first series in (2).

At every parameter in this construction, regular or otherwise, $\Sigma=\sigma$ tends to infinity with $h^2\Sigma$ tending to a nonzero finite value. More precisely, by (1) of Blowup and (5) of Root motion,
$$
                  h^2\Sigma\longrightarrow
                        \frac{\bar\omega|1-\omega|^2 T^2}{q^2}.       \tag{3}
$$
The convergence is analytic in $T$ near each of the indicated targets and the limiting derivative is nonzero. Thus $T$ is a valid local coordinate on the slice for small nonzero $h$. The converse at the end of Root motion §2 assigns the resulting label to exactly this $\omega$.

## 2. The routes through a first landing

Now fix a first hit $G_{T_0}^k(-1)=0$ and write $g=G_{T_0}$. A route starts with $k$ regular returns $\mathcal R$, using $kq$ steps. Then it consists of a nonempty chain of the following pairs.

1. Jump for $j$ steps, $1\le j<q$. Its inverse from a bounded target in $Y$ to the jump input is a holomorphic germ
$$
              P^{\rm jump}_j(Y)=\tau((1-\omega^j)^{-1}+O(h)),
       \qquad \partial_Y P^{\rm jump}_j(Y)
            =\frac{\tau^2}{|1-\omega^j|^2}(1+O(h)).
$$
   This is the same inverse as in Blowup §2 with the target $Y$ allowed to vary. At the limit it gives the constant zero. Each intermediate $X$ position during the jump is away from 1.
2. Follow the jump with $s\ge0$ regular returns. If there will be another jump use an inverse branch of $g^s$ landing, in forward time, at 0. If this is the last jump use a branch landing at $-1$. Only regular branches are allowed, so no intermediate encounter with a critical point occurs. The zero-length choice is allowed in both cases. No zero or infinity can occur before the target along the limiting forward orbit, since zero maps to infinity and infinity is fixed. The selected inverse of $\mathcal R^s$ is therefore holomorphic near that target, jointly in $h,T$.

There are $2^s$ choices for the final regular branch, since neither critical orbit of $g$ hits $-1$ at positive time. For the intervening branch the number is
$$
               2^s-\mathbf 1_{s\ge k}\,2^{s-k+1}.
$$
Indeed a critical hit in the inverse tree of zero is possible only at $-1$, exactly $k$ steps from the target. For $s\ge k$ there are $2^{s-k}$ preimages of $-1$ at the required depth, each contributing multiplicity two to the excluded part.

Consequently the final pair counts as $R/(1-2x)$ and each intervening pair counts as $R(1-2x^k)/(1-2x)$. Summing the geometric series,
$$
        W_k=x^k\frac{R}{1-2x}
              \left(1-\frac{R(1-2x^k)}{1-2x}\right)^{-1}.
$$
For each route $a$, let $P_a$ be the inverse of the entire chain after the initial $k$ returns, defined near $-1$ and taking its values near zero. Write $m_a\ge1$ for the number of jumps. The inverse is analytic including at $h=0$, where it is identically zero as a function of the target and $T$. For small nonzero $h$ its derivative at the moving critical point has the form
$$
             P_a'(C)=h^{2m_a}(\rho_a+O(h)+O(T-T_0)),\qquad \rho_a\ne0 .
$$
Here $\rho_a$ is the product of the factors $q^2/(T_0^2|1-\omega^j|^2)$ and the derivatives of the chosen regular inverse branches. All inverse stages are locally univalent for $h\ne0$.

## 3. The multiplicity of repeated visits

Take $r$ ordered routes $a_1,\ldots,a_r$ of total length $n$. Start the exact orbit at $C$ and prescribe visits at $C+u_i$ after the successive routes. Set $u_0=u_r=0$. In the $r$ unknowns $T,u_1,\ldots,u_{r-1}$ solve
$$
          \mathcal R^k(C+u_{i-1})=P_{a_i}(C+u_i)
                        \qquad (1\le i\le r).                        \tag{4}
$$
All functions in this system use the same $h,T$. At $h=0$ the right sides vanish. The first equation in $T$ alone has a simple root $T_0$. After setting $T=T_0$, the other $r-1$ equations each have a double root in a different variable at zero. Indeed $(g^k)''(-1)/2=-D\ne0$ in the notation of Blowup. Thus the isolated root has local complex multiplicity $2^{r-1}$.

To spell out conservation of the count, take a small product of disks about this isolated zero. At $h=0$ its boundary has no zero. Change the $T$ input of all but the first equation linearly to $T_0$. This keeps the boundary free of zeros since the first equation already forces $T=T_0$. The Brouwer degree is therefore the product of the one-variable winding numbers. It persists at small $h$, by compactness of the boundary. All solutions in the product tend to the original zero as $h\to0$, by the same compactness.

**Every such solution is simple for small nonzero $h$.** The first $r-1$ equations eliminate $u_1,\ldots,u_{r-1}$ locally in that order by the nonzero derivatives of the inverse branches. The last equation is equivalent up to a unit to
$$
                           f^n(C)-C=0 .                               \tag{5}
$$
The resulting cycle is superattracting, of exact period $p\mid n$ and $p>1$ since the first image limits to $X=\omega$ while the initial point has $X\to1$. The other critical point is needed by the marked attractor, so this cycle has only one critical point.

For fixed $h$, let $Y(T)$ be the point of the continued $p$-cycle equal to $C$ at the solution. The difference in (5) is a nonvanishing analytic factor times $C-Y(T)$, since the derivative of $f^n(Y)-Y$ in $Y$ at the solution is $-1$. The multiplier of the continued $p$-cycle is likewise a nonvanishing analytic factor times $Y(T)-C$, by the simple critical point and the other nonzero derivative factors. But the multiplier is a local parameter by the bidisk theorem and (3). This proves simplicity, including when $p<n$. All zeros therefore have positive local degree one. Since the critical orbit determines the $u_i$ uniquely, the $2^{r-1}$ solutions give distinct $T$ values. They give distinct centers since (3) gives univalence on a fixed small $T$ disk for small $h$. For instance shrink that disk so the derivative of $h^2\Sigma$ relative to its limiting derivative at the center has positive real part throughout.

**Different tuples are disjoint at fixed $n$.** Suppose there is a coincidence along a sequence $h\to0$. For fixed $n$ all lists under discussion are finite. We may take the two tuples, the root orders, the limiting parameters and the polynomial label fixed on a subsequence. The converse in Root motion forces the same $\omega$ for this label. Equation (3) and $\Re T_0>0$ identify the limiting parameter, and univalence identifies $T$. A regular center and a first hit on zero cannot coincide. For a first hit, read the limiting itinerary starting at the actual critical point. At a bounded nonzero limiting $Y$ the next regular block has length $q$ and all intermediate $X$ limits are different from 1. At a zero limiting $Y$ the next jump has length given by the first positive time at which $X$ limits to 1. Its intermediate phases and endpoint thus determine its length and target. The regular inverse choices are determined by the limiting positions at the start of their regular legs. In particular consecutive jumps with no regular step between them cause no ambiguity. The visits with limiting $Y=-1$ are exactly the cuts separating the routes, by the regular-branch condition in §2. This recovers the two tuples identically, a contradiction. Counting begins at the critical point with a specified terminal time $n$, so no division by cyclic rotations occurs.

## 4. Exhaustion and a repeated-visit example

The sum over tuples at the chosen $T_0$ is
$$
      \sum_{r\ge1} 2^{r-1}W_k^r
             =\frac{W_k}{1-2W_k}=\frac{x^k R}{1-2x-R}.
$$
Summing first in $k$ and including the regular centers gives (2). All power series operations are formal with finite sums at each coefficient. Summing over all primitive roots of orders at least two gives
$$
 \frac{1-z}{1-2z}\sum_{q\ge2}\frac{\varphi(q)z^q}{1-z^q}
      =\frac{z^2}{(1-z)(1-2z)}
      =\sum_{n\ge1}(2^{n-1}-1)z^n
$$
by $\sum_{q\mid n}\varphi(q)=n$. These are exactly the available numbers of labels. Indeed the polynomial $f_c^n(0)$ in $c$ is monic of degree $2^{n-1}$ with derivative $1$ modulo 2. Its roots are simple, and the root of period one is excluded. Each remaining center gives one bidisk label and conversely. The lower counts already exhaust the list, so no classification assumption about other possible degenerations is needed.

At $n=7$ there are six regular labels from $q=7$. The one-route terms contribute 53 more labels by (1). Two routes are possible only at $q=2,\ k=1$, using the lengths $3+4$ and $4+3$. Each tuple gives two centers. This accounts for all 63 and explains the shortfall from counting only one route at a time.
