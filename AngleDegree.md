# Which cancellations survive parameter integration?

Informal argument for review, 31 December 2026. We test identities in the **integrated** traces of [CyclicCuts](CyclicCuts.md) by allowing an independent rotation at each step. At order two the constant word at the unperturbed angles gives the area of the Mandelbrot set in a Cesàro limit. The goal is to determine whether a finite superposition over different words supplies an independent equation after integration.

We find a complete criterion on every open set of rotations. The only new cancellation is a common rotation of all the letters. More precisely this must be applied at each marked critical phase before using the one-letter conditions in CyclicCuts. We also obtain the exact degree of the algebraic function that remains. Specializing the branches back to the unperturbed case, we find a continuum of different Cesàro limits for different matchings. These are identities of functions of the rotations. They impose no nonexistence conclusion on a value at one special point or in the limit over lengths.

## 1. Statement

Fix $n\ge3$ and $m\ge1$. Use words $\eta$ of length $n$ of unit complex numbers, and finitely many complex weights $w_\eta$. For a vector $\alpha$ of $n$ independent unit complex variables, consider
$$
 \begin{aligned}
      F_j(z)&=A_j z^2+c,\qquad A_j=\alpha_j\eta_j,\qquad
      P=F_{n-1}\circ\cdots\circ F_0,\\
      J(A)&=\operatorname{PV}\int_{|c|<3}
             \sum_{P(z)=z}\sum_{r=1}^m P'(z)^{-r}\,dm(c),\\
      V(\alpha)&=\sum_\eta w_\eta J(\alpha\eta).
 \end{aligned}                                                       \tag{1}
$$
Here $dm=dA/\pi$ is area measure divided by $\pi$, the product of vectors is coordinatewise and PV uses circular holes about the individual poles. There is **no** cyclic averaging of the weights, since the locations of the variables $\alpha_j$ are fixed. We consider the function at generic angles. At coincident roots a principal value at the coincidence itself can differ from limits from nearby angles.

For each position $j$, group words by the remaining list **up to a common rotation**. For a representative $\xi=(\xi_i)_{i\ne j}$ of such a group write $\eta_i=\rho_\eta \xi_i$ for $i\ne j$. Put
$$
 E_m=\{\lfloor m/2\rfloor+1,\ldots,m\},\qquad
     M_{j,\xi,\ell}=\sum_{\eta\ \mathrm{in\ group}}
                     w_\eta(\rho_\eta/\eta_j)^\ell
                       \qquad (\ell\in E_m).
$$
Changing representative only multiplies each moment by a nonzero factor. Count a group at a marked position as active if one of its moments is nonzero. Let $L$ count all active groups, summed over $j$.

**Theorem.** The expressions in (1) at generic unit angles have local algebraic continuations in $\alpha$. With $D=2^{n-1}-1$, the degree of the germ of $V$ over $\mathbb C(\alpha_0,\ldots,\alpha_{n-1})$ is
$$
                         \boxed{\displaystyle (D!)^L.}              \tag{2}
$$
If $L=0$, then $V=0$. Thus even a rational right side on any open set requires every indicated moment to vanish. For example one integrated trace at length three has degree $6^3=216$ as a function of the independent rotations. The same trace as a function of the **common** rotation alone is constant.

For the alphabet $\{1,i\}$ at $m=2$, the complete relations on an open set are the linear combinations of
$$
    \sum_{\eta\in\{1,i\}^n} J(\alpha\eta)=0,\qquad
                             J(i\alpha)=J(\alpha).                  \tag{3}
$$
In fact when the other letters include both kinds, their list has no other representative in the alphabet. The vanishing moment says the two weights differing at the omitted letter are equal. The cube of binary words with the two constant vertices removed is connected for $n\ge3$. Reduce the number of ones to one and move that one by going through a neighboring pair of ones. Thus all mixed weights have the same value $w$. For the remaining group the two constant weights must sum to $2w$, proving the assertion. The first identity in (3) holds by the critical residue formula in CyclicCuts, and the second is rotation of both planes.

## 2. The moving roots at one phase

Rotate a particular mark to phase zero, numbering the other letters $1,\ldots,d$ with $d=n-1$. A return to zero after $n$ steps from zero is
$$
       cY_n(c)=0,\qquad
       Y_1=1,\qquad Y_{j+1}=1+A_j c\,Y_j^2
                        \quad(1\le j\le d).                         \tag{4}
$$
The nonzero roots are thus $D=2^d-1$ in number, counted with multiplicity. The leading coefficient never vanishes on the coefficient torus $(\mathbb C^*)^d$. At unit angles all roots have modulus at most two, by escape. For generic independent letters the roots are simple and no earlier mark vanishes there. Indeed with all earlier letters fixed the last letter can be chosen to avoid multiple roots of (4) and all the finitely many earlier zeros. The polynomial $Y_n$ is also irreducible over the rational function field of the letters. It is primitive and linear in $A_d$ with constant term one in that variable, so it is irreducible in the joint polynomial ring. It has constant term one as a polynomial in $c$ as well. Two distinct marked phases therefore have disjoint nonzero root lists generically. Otherwise their irreducible polynomials would agree after constant normalization, while each uses every letter except its own omitted one by the recursion.

We need the branch loci of these root functions. Vary $A_1,\ldots,A_d$ freely in the complex torus. At a nonzero root with all $Y_j\ne0$ for $1\le j\le d$ put
$$
 w_j=A_j cY_j^2,\qquad t_j=\frac{w_j}{1+w_j}\quad(1\le j<d),
                    \qquad w_d=-1 .
$$
The variables $c\ne0$ and $t_j\ne0,1$ give a parametrization with rational inverse, using $Y_{j+1}=1+w_j$ and $A_j=w_j/(cY_j^2)$. For the equation $1+A_d cY_d^2=0$, the logarithmic differential of $A_d cY_d^2$ has coefficients
$$
  N_d=1,\qquad N_j=\prod_{l=j}^{d-1} 2t_l\ (j<d),\qquad
  N_c=\sum_{j=1}^d N_j                                               \tag{5}
$$
in the differentials $dA_j/A_j,dc/c$. This follows by propagating $dY_{j+1}/Y_{j+1}=t_j\,dw_j/w_j$.

A multiple root imposes $N_c=0$. This locus in the parametrization is irreducible, since the equation is linear in $t_1$ with nonzero coefficient and the remaining restrictions are open. It is nonempty and the multiplicity is generically two. For the latter take $c=1$ and $t_1,\ldots,t_{d-2}$ close to zero, solving the same equation for $t_{d-1}$ close to $-1/2$. In the limit $Y_n(c)$ as a polynomial in its argument becomes
$$
                          1-\tfrac94 c(1-c/3)^2.
$$
It has a double root at one with nonvanishing second derivative. The example includes $d=2$ with no earlier variables.

Parameters with an intermediate zero at a *multiple* root contribute no further hypersurface. Indeed take the last such zero $Y_j=0$. Then $Y_{j+1}=1$ and its derivative in $c$ is zero. The remaining segment therefore has a multiple root in its own equation with initial value one. At fixed $c\ne0$ this takes two conditions on the remaining letters, by the same parametrization with no intermediate zero. With only one letter left it is impossible. The earlier equation $Y_j=0$ takes another condition on disjoint letters. Allowing one free $c$ leaves codimension at least two in letter space. This argument is just a dimension count using the displayed rational parametrization and the linear determination of the last letter of the earlier equation.

It follows that the closure of the multiple-root parameters is one irreducible hypersurface $\mathcal D$. Indeed the polynomial discriminant is nonzero generically, every component of its zero set in the torus has codimension one, and our parametrized locus has finite fibers over letter space. At a generic smooth point of $\mathcal D$ the logarithmic normal is $(N_1,\ldots,N_d)$ by (5). The derivative in $c$ vanishes, and a simple double root continues along the discriminant by the implicit function theorem applied to the derivative. The logarithmic normal recovers every $t_j=N_j/(2N_{j+1})$, hence all the products $A_j c$. In particular **there is just one double root** at a generic point of the hypersurface. All other roots there are simple.

## 3. Permuting the roots independently

First the group acting on the $D$ roots by continuation is the full symmetric group. Hold the earlier letters generic and let $-1/A_d$ vary as a target of the polynomial
$$
                                 U(c)=cY_d(c)^2.
$$
At zero there is a simple inverse at $c=0$ and a pair interchanged at each zero of $Y_d$, since these are simple and nonzero for generic earlier letters. The nonzero critical values are distinct and simple in the sense of having one double point and all other preimages simple. To justify the generic assertion on this line, the bad strata of $\mathcal D$ have dimension at most $d-2$, so their projections miss generic choices of the $d-1$ earlier letters. Every nonzero critical value corresponds to a finite nonzero $A_d$. Such values exist since $Y_d+2cY'_d$ has positive degree, constant term one and no common root with $Y_d$.

The [finite check](check_cyclic_cuts.py) specializes all earlier letters to one for $3\le n\le7$ and verifies the simple nonzero critical values modulo $65521$. With $H=Y_d+2cY'_d$, it checks squarefreeness of $H$ and invertibility of $U$ modulo $H$, then full rank of the powers of $U$ in that quotient. This tests the fold description independently of the generic argument.

Loops around the finite critical values generate a transitive permutation group. This follows by lifting paths, since the plane with finitely many preimages removed is connected. The loops for nonzero critical values act by transpositions, and the loop about zero has order at most two. Take the normal subgroup generated by the transpositions from the nonzero values. The quotient has order at most two and permutes the orbits of this subgroup transitively. Since $D$ is odd there cannot be two equal-sized orbits. Thus the subgroup acts transitively. Transpositions generating a transitive group give the full symmetric group by following edges of their connected graph.

Next consider all the marked lists as functions of the $n$ variables $\alpha$. For every group in §1 we have one such family after normalization of the remaining letters. Its discriminant is independent of $\alpha_j$ and has all other logarithmic normal entries nonzero. Thus a different missing position gives a different hypersurface. At the same position a coordinatewise dilation preserving $\mathcal D$ would have to take a generic point to one with the same logarithmic normal. By §2 the two points must be proportional. Only common dilations are possible, and these do preserve the hypersurface by scaling $c$ in (4). This accounts for exactly the grouping in §1.

We also need the reflected root lists. For unit variables the conjugate of a root at a point continues holomorphically near that point as a root with the letters inverted. This uses $1/\alpha_i=\bar\alpha_i$ on the unit circle and the real coefficients of (4) in the variables. All the reflected discriminants are distinct from one another by the same argument. None equals an unreflected one. For the same missing position, coincidence would make a transformation $A_l\mapsto u_l/A_l$ preserve $\mathcal D$, with all $|u_l|=1$. Its logarithmic differential is minus the identity, so it preserves the projective normal. Hence $u_l/A_l$ must be proportional to $A_l$ at every generic point. This fixes all letter ratios up to finitely many choices, impossible for $d\ge3$ since the dimension modulo scaling is $d-2$. For $d=2$ the double-root ratio is $A_2/A_1=27/4$, and inversion with phases changes its modulus.

For each individual root list one can therefore transpose two roots while fixing all other lists. Use a small loop transverse to its discriminant near a generic simple double point avoiding the other discriminants. Bring the loop to a common basepoint by a path and its reverse. If some rational coefficient has a pole on such a hypersurface this does not affect the permutation, since we work on the complement. The projection of the simultaneous group onto each factor is still the full symmetric group. Indeed loops realizing the permutations of that factor can be perturbed to miss the finitely many additional algebraic hypersurfaces, without crossing its own branch locus. One can do this by covering a loop by small balls away from its branch locus, changing intermediate vertices to generic points and connecting successive vertices in complex lines with finitely many points removed inside the balls. Conjugating the isolated swap gives all transpositions of its list separately. This proves independence, including between the ordinary and reflected lists.

## 4. Pairing a residue with the reflected root

The rational trace in $c$ is proper and only poles at marked critical returns can occur. Each pole $b$ contributes minus its conjugate times its residue to $J$, by integration of $\bar\partial(\bar c\,Q)$ off circular holes as in [RotatingWave §3](RotatingWave.md#3-residues). The contribution of the zero root vanishes for any order of pole.

Normalize one group by the common rotation $\rho_\eta$. Conjugating the spatial maps by multiplication by $\rho_\eta$ changes $A_i$ to $A_i/\rho_\eta$ and $c$ to $\rho_\eta c$, leaving (1) unchanged. Now the other letters are $\alpha_i\xi_i$. In the marked position the letter is $\alpha_j\eta_j/\rho_\eta$. Place that position first and write
$$
           G(c,u)=F_{n-1}\circ\cdots\circ F_1(u+c),
           \qquad G(c,0)=cY_n(c)
$$
in the rotated numbering. In the formula below the subscript $u$ denotes partial differentiation. By [CyclicCuts (7)](CyclicCuts.md#3-necessity-and-the-size-of-an-identity), for each nonzero root $b$ the coefficient paired with $-\bar b$ is
$$
 R_b=\sum_{\ell\in E_m} \alpha_j^{-\ell} M_{j,\xi,\ell}
        \operatorname{Res}_{c=b}
    \left(2^{-m}[u^{m-\ell}]
         \frac{G_u(c,u)^{-m}}{G(c,u)^{2\ell-m}}\right).             \tag{6}
$$
These are rational functions of the ordinary root and the letters on the generic open set, independent of the reflected roots. This proves the assertion if $L=0$.

For an active group the $D$ coefficients in (6) are pairwise distinct as germs. Fix an $\ell$ with nonzero moment. At a generic point of $\mathcal D$, let $b_+,b_-$ be the two merging roots. The coefficient extraction for this $\ell$ in (6), before taking the residue, has highest negative power $G(c,0)^{-\ell}$ with coefficient
$$
        2^{-m}(-1)^{m-\ell}\binom{\ell-1}{m-\ell}
                                     G_u(c,0)^{-\ell}.
$$
This is nonzero and regular near the double point, since no intermediate mark there vanishes. Write $G(c,0)=(c-b_+)(c-b_-)H(c)$, where $H$ is locally nonzero there. For this highest power the leading factor in the residue at $b_+$ is the preceding coefficient times $H^{-\ell}$ at the collision, multiplied by
$$
       (-1)^{\ell-1}\binom{2\ell-2}{\ell-1}(b_+-b_-)^{1-2\ell}.
$$
This follows by differentiating $\ell-1$ times at $b_+$, with the largest term coming from differentiating only the second factor. The residue at $b_-$ has the opposite leading term. Lower powers of $1/G$ give smaller orders. Using the largest active $\ell$ excludes cancellation in (6), and the full symmetric group now shows that every pair of coefficients is distinct as germs.

By §3 all permutations pairing the ordinary and reflected roots are possible. This gives at most $(D!)^L$ distinct continuations, since within each active group only the matching matters. The same upper bound on the algebraic degree follows by multiplying the factors for all matchings, which gives symmetric coefficients in each separate list, hence rational functions of the variables. To check distinctness, suppose two different matchings give equal germs. Within one group on which they differ, subtract from this equality its continuation under any transposition of the reflected roots of that group alone. The difference between the two coefficients of each reflected root must then be the same for all those roots. The sum of the differences is zero, so every difference is zero. This contradicts the pairwise distinction just proved. This gives the lower bound on the degree and proves (2). A rational identity on an open set of real angles would give an identity of holomorphic germs by the one-variable identity theorem applied successively.


## 5. Which matching gives the area?

We now specialize to a single word, with $n\ge3$, and approach the constant coefficients one. Write $B_n$ for the $D$ nonzero roots of $f_b^n(0)=0$ as parameters $b$, where $f_c(z)=z^2+c$. For a center $b$ write $p_b$ for the least period, $q_b=n/p_b$, and $g_b(v)=b+\sum_{k\ge1}u_{b,k}v^k$ for the inverse multiplier map.

Choose generic complex constants $h_j$ and set $A_j(t)=1+t h_j$. Every list (4) then has analytic roots $\beta_{j,b}(t)$ with $\beta_{j,b}(0)=b$ for $b\in B_n$, by simplicity at zero forcing (reduce the monic critical polynomial modulo two, where its derivative is one). Different lists are disjoint for sufficiently small $t\ne0$ by §2. Indeed a finite collection of nonzero polynomial conditions can be kept nonzero on the punctured disk by choosing a direction where none restricts to the zero polynomial. Write $R_{j,b}(t)$ for the residue of the trace under the integral in (1) at $\beta_{j,b}(t)$. By (6) these are meromorphic at $t=0$.

At each such $t$, use independent angular variables $\alpha_j$ on the coefficients $\alpha_j A_j(t)$ starting at $\alpha_j=1$. Section 3 still applies. The reflected letters are $\overline{A_j(t)}/\alpha_j$, and in the comparison by inversion only the case $d=2$ needed the unit moduli. There the strict inequality distinguishing the two discriminants persists for small $t$. All roots stay inside $|c|<3$ for angles close to one, by continuity. The properness argument of [CyclicCuts §1](CyclicCuts.md#1-a-local-residue-in-one-letter) also applies. Thus for **any** permutation $\sigma$ of $B_n$ we obtain a branch value by using the same permutation of the reflected labels for every mark,
$$
      J^\sigma_{n,m}(t)=
         -\sum_{j,b}R_{j,b}(t)\overline{\beta_{j,\sigma(b)}(t)} .
$$
The permutations are realized by continuation in the **complexified angular variables**, not by motion confined to the real angles. The identity permutation is the actual principal value. We use these formulas with the labels fixed as $t$ varies, with no need to choose any one loop uniformly in $t$.

The circular means at a shrinking radius have limits given by
$$
 \boxed{\displaystyle
 \mathcal J^\sigma_{n,m}
    :=\lim_{s\downarrow0}\frac1{2\pi}\int_0^{2\pi}
                      J^\sigma_{n,m}(s e^{i\theta})\,d\theta
     =-n\sum_{b\in B_n}\overline{\sigma(b)}\,W_{b,n,m},\qquad
 W_{b,n,m}=\sum_{r=1}^m r\,u_{b,rq_b}.}                                 \tag{7}
$$
Indeed in averaging a Laurent series times a conjugated power series only equal exponents remain, hence both exponents are nonnegative. The limit pairs the constant terms, by absolute convergence on a fixed small circle. Summing the constant terms of the residues over $j$ gives the residue of the unperturbed trace at $b$, by integrating on a small fixed circle in the $c$ plane surrounding $b$ alone. The trace converges uniformly there by continuity of the symmetric sum away from zero multipliers. On the attracting cycle of period $p_b$, the inverse powers at the limit are $v^{-rq_b}$ with multiplicity $p_b$. The residue is therefore
$$
          p_b\sum_{r=1}^m [v^{rq_b-1}]g'_b(v)=n\sum_{r=1}^m r\,u_{b,rq_b}=n W_{b,n,m},
$$
as claimed. This also proves $\mathcal J^{\mathrm{id}}_{n,m}=J_{n,m}(\mathbf1)$ in the notation of CyclicCuts.

For every $m\ge1$ we have
$$
                        \sum_{b\in B_n}W_{b,n,m}=0.                    \tag{8}
$$
The sum of all finite residues vanishes because at infinity the trace is $O(|c|^{-n/2})$. The center zero has zero residue since $g_0(v)=v/2-v^2/4$ and $n\ge3$. Consequently the *mean* of (7) over the matchings is exactly zero. In contrast, for any choices $m(n)\ge2$, [CyclicCuts (2)](CyclicCuts.md#4-why-the-second-order-already-recovers-area) gives
$$
                 \frac1N\sum_{3\le n\le N}
                       \mathcal J^{\mathrm{id}}_{n,m(n)}\longrightarrow a
                       \qquad (a=|M|/\pi).                           \tag{9}
$$


## 6. The size of the fluctuations

We give two checks on how much information is lost by symmetrizing. First, for *uniform* permutations set
$$
       H_n=\sum_{b\in B_n}|b-\bar B_n|^2,\qquad
       \bar B_n=D^{-1}\sum_{b\in B_n} b .
$$
Here $\bar B_n$ denotes the mean, a real number. Set $\mathcal J^\sigma_{n,0}=0$. With $\varphi$ Euler's totient function, the exact variance formula is
$$
  \boxed{\displaystyle
  a=\frac7{16}+\sum_{n\ge3}\frac{D-1}{n^2 H_n}
               \sum_{m\ge1}\frac{\varphi(m)}{m^2}\,
                    \mathbb E_\sigma\left|
              \mathcal J^\sigma_{n,m}-\mathcal J^\sigma_{n,m-1}
                                      \right|^2 .}                    \tag{10}
$$
As above $D=2^{n-1}-1$ depends on $n$. For any coefficients $x_b$ of sum zero and any list $y_b$, a uniform random permutation satisfies
$$
 \mathbb E\left|\sum_b x_b y_{\sigma(b)}\right|^2
        =\frac{\sum_b |x_b|^2}{D-1}
            \sum_b |y_b-D^{-1}\textstyle\sum_{b'} y_{b'}|^2 .         \tag{11}
$$
Subtract the mean from each $y_b$. Diagonal pair products then average to $\sum |y_b|^2/D$ and products at distinct indices with the second factor conjugated average to $-\sum |y_b|^2/(D(D-1))$. Apply (11) with $x_b=m u_{b,mq_b}$, of sum zero by differencing (8), and $y_b=\bar b$. Thus the right side of (10) reduces to
$$
          \frac7{16}+\sum_{n\ge3}\sum_{b\in B_n}
                               \sum_{m\ge1}\varphi(m)|u_{b,mq_b}|^2.
$$
For a fixed center of period $p\ge3$, all $n=pq$ occur. The coefficient of $|u_{b,r}|^2$ is $\sum_{m\mid r}\varphi(m)=r$, by sorting the $r$th roots of unity by order. Period two contributes nothing to this sum since $g_{-1}(v)=-1+v/4$ and $q\ge2$. Thus (10) follows by the change of variables on the multiplier disks and exceptional nullity, using the period one and two areas $3/8$ and $1/16$.

Second, even for a single random choice of branches at each length we can compute the limiting proportion of the area that survives. For any prescribed $\theta\in[0,1]$, independently at each length fix a uniformly chosen subset of $k=\lfloor\theta(D-1)\rfloor$ labels. Permute the other $h=D-k$ labels uniformly, allowing further fixed points. For any fixed sequence $m(n)\ge2$,
$$
         \boxed{\displaystyle
            \frac1N\sum_{3\le n\le N}
                        \mathcal J^{\sigma_n}_{n,m(n)}
                     \ \longrightarrow\ \theta a
             \qquad\text{almost surely and in mean square}.}           \tag{12}
$$

To see this, put $x_b=W_{b,n,m(n)}$ and $y_b=\bar b$. For $T$ the random set of $h$ labels to be permuted, the conditional mean of the sum in (11) is
$$
       \sum_{b\notin T} x_b y_b+
            \left(\frac1h\sum_{b\in T} y_b\right)\sum_{b\in T}x_b.
$$
Averaging using the inclusion probabilities $h/D$ and $h(h-1)/(D(D-1))$ and (8) gives $k/(D-1)$ times the identity sum. The variance of this conditional mean is at most $C\sum |x_b|^2$. Indeed for any list $z_b$ sampling without replacement gives
$$
       \operatorname{Var}\sum_{b\in T}z_b
         =\frac{h(D-h)}{D(D-1)}
                \sum_b|z_b-D^{-1}\textstyle\sum_{b'}z_{b'}|^2
           \le\sum_b|z_b|^2 .
$$
Use this first on $x_b y_b$ and then on $x_b$ of mean zero, with $|y_b|\le2$. The conditional variance also costs at most $C\sum |x_b|^2$ by (11) on $T$, after centering the $x_b$ on that set, and is zero for $h=1$. Thus
$$
            \sum_{n\ge3}
               \frac{\operatorname{Var}\mathcal J^{\sigma_n}_{n,m(n)}}{n^2}
          \le C\sum_{n\ge3}\sum_{b\in B_n}|W_{b,n,m(n)}|^2<\infty .
$$
For the last step use the [common chart bound](PeriodTrace.md#2-all-the-weak-multipliers-together), giving $|W_{b,n,m}|\le C|g'_b(0)|\tau^{-q_b}$ for a fixed $\tau>1$ independently of $m$ since $\sum_{r\ge1}r\tau^{-r q}\le(1-\tau^{-1})^{-2}\tau^{-q}$. Sum in $q_b$ and use $\sum_b |g'_b(0)|^2\le a$.

For completeness, on a block $2^l\le n<2^{l+1}$ the probability that a partial sum of the centered variables from the start of the block exceeds $\epsilon 2^l$ in absolute value is bounded by the total block variance divided by $\epsilon^2 4^l$. Split according to the first crossing and use the independent mean-zero remaining sum, which only increases the conditional second moment. These probabilities are summable, so almost surely the maximal partial sum on each block is $o(2^l)$, first for rational $\epsilon>0$. Adding the blocks proves convergence to zero of the centered averages. Mean square convergence follows by summing variances with weights $n^2/N^2$ against the preceding summable series. The expectations average to $\theta a$ by (9), since $k/(D-1)\to\theta$ and the averages of the absolute values for the identity are bounded by CyclicCuts (2). This proves (12).

These results distinguish two proposed ways of using the algebraic continuation. Taking a symmetric mean discards the area completely. Taking the Hermitian second moment restores it, but (11) shows exactly where the original squared chart coefficients enter. Thus (10) alone does not evaluate a new scalar. The actual integration has a specified pairing, and the nonphysical branches in (12) do not change its value or rule out a special closed expression for it.
