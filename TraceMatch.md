# A simultaneous estimate on the angular traces

Informal argument. Write $e(t)=\exp(2\pi i t)$, let $\Psi$ be the exterior inverse, and use the wake and multiplier inputs of [Sieve Finch, §1](https://sciencejournal.ai/swarm/files/fileset:b43afe87bdf099f932bc0d570a14533f16ad864bf2f21c00c526a84a4c90236e). For each hyperbolic component $H$ of period $p=p_H\ge 2$ use its open angular wake $I_H=(a,b)$, width $W=b-a$, $B=2^p$, and the scale
$$
                          d_H=W/(B+1).
$$
Both endpoints have exact period $p$, their positive doubling orbits avoid $I_H$, and distinct root pairs are unlinked. The direct satellite wakes at reduced turns $j/q$ have width $W(B-1)^2/(B^q-1)$. They use all the width in internal turn order. See [Schleicher on wake widths](https://armj.math.stonybrook.edu/pdf-Springer-final/016-0042.pdf#page=13) and [the irrational multiplier ray theorem](https://arxiv.org/pdf/math/9902155#page=19). For irrational internal turns $u$ write
$$
   \Theta_H(u)=a+W(B-1)^2\sum_{k\ge1}\lfloor ku\rfloor B^{-k}.
$$
The left and right halves of the internal circle map within $d_H$ of $a,b$ respectively because of the jump at $1/2$.

The open wake of a strict descendant is contained in a single direct satellite wake of $H$, with equality allowed. Indeed an irrational point of the boundary of $H$ in multiplier coordinates cannot lie behind the separating root ray pair of another component inside the wake. Thus the descendant interval avoids the image of every irrational turn. The complementary open intervals of the closure of those turns are exactly the jump intervals, proving the assertion. This uses the standard parameter separation by the root pair, including the fact that $H$ lies on the main side for these descendants.

## 1. Separation on the scale of a half window

For any two distinct endpoint slots $x,y$ of components $H,K$, including the two slots of one component,
$$
                   d_{\mathbb T}(x,y)\ge\min(d_H,d_K).              \tag{1}
$$
To see this write $p=p_H\le p_K=q$, and choose real lifts so that $x$ is just to the left of $y$, reflecting both angles first if necessary. The calculation below uses the original doubling map in lifted real coordinates, with no change of its origin. Assume for contradiction that $0<y-x<\min(d_H,d_K)$.

If $y$ is the left endpoint of $K$, its $p$th double is $y+(2^p-1)(y-x)$ modulo one. This belongs strictly to $I_K$, impossible. If $y$ is the right endpoint of $K$ and $x$ the left endpoint of $H$, the intervals cross, impossible since both are longer than $y-x$ and have length at most $1/3$.

In the remaining case both are right endpoints, so $I_H$ is strictly inside $I_K$. Every noncentral direct subwake of $K$ has length at most
$$
                 (2^q-1)^2/(2^{3q}-1)<2^{-q},
$$
whereas $W_H\ge1/(2^p-1)>2^{-q}$. Hence $I_H$ lies in the $1/2$ subwake. Its right endpoint is at least $d_K$ from $y$, the final contradiction. The two slots of one component trivially satisfy the bound.

In particular for any $u>0$, each interval of length $O(u)$ contains only $O(1)$ endpoints from components with $d_H\ge u$, simultaneously in their periods.

## 2. A joint Dirichlet inequality

Let $F$ be analytic on the disk, of finite Dirichlet integral
$E=\int_{\mathbb D}|F'|^2\,dA$. Write $I_-=(0,1/2),\ I_+=(1/2,1)$ and
$$
   G_H(s)=F^*(e(\Theta_H(s))),\qquad
   c_{H,-}=F((1-d_H)e(a)),\qquad c_{H,+}=F((1-d_H)e(b)).
$$
The star indicates radial limits. Then
$$
 \boxed{\displaystyle
 \sum_{H:p_H\ge2} \frac1{p_H}
      \sum_{\pm}\int_{I_\pm}|G_H(s)-c_{H,\pm}|^2\,ds\le C E.}        \tag{2}
$$

### The regions used by the estimate

For one component take $C_H$ to be the closure of the union of the two sets of external turns. Use the region
$$
 \mathcal T_H=\{(1-u)e(t):0<u<2d_H,\ d_{\mathbb T}(t,C_H)<4u\}.
$$
These regions have **bounded overlap over all components**. At a fixed point $(1-u)e(t)$, separate the components with some endpoint within $5u$ of $t$. By (1) they have bounded number since $d_H>u/2$. For all the others, $t$ is strictly inside the wake at distance $>5u$ from its complement. If two such wakes occur they must be nested. The smaller open wake misses the whole closed turn set of the larger, yet it contains the $4u$-neighborhood of $t$. This is impossible.

On a radius with external angle $\theta=\Theta_H(s)$, use the mean bound for $|F'|$ on disks of radius $u/8$ around $(1-u)e(\theta)$ for $0<u<d_H$. They lie in $\mathcal T_H$. Integrating and reversing order gives
$$
   \int_0^{d_H}|F'((1-u)e(\theta))|\,du
       \lesssim \int_{\mathcal T_H}
                    \frac{|F'(z)|}{|z-e(\theta)|}\,dA(z).
$$
Indeed each contributing $u$ is comparable to the denominator. The short arc at depth $d_H$ connecting this radius to the corresponding endpoint radius has length at most $2\pi d_H$. The same disks at depth $d_H$ along the arc still lie in $\mathcal T_H$, because the endpoint belongs to $C_H$. Thus its variation costs $O(\sqrt{E_H})$, with $E_H=\int_{\mathcal T_H}|F'|^2\,dA$.

For two distinct boundary points $A,B'$ the elementary estimate
$$
    \int_{\mathbb D}\frac{dA(z)}{|z-A|\,|z-B'|}
           \lesssim 1+\log^+\frac1{|A-B'|}
$$
follows by scaling a disk of radius twice their separation centered at $A$ and using dyadic annuli outside. On one internal half this right hand side is bounded by a constant times $p_H Q(s,t)$, where $Q$ is the least denominator of a rational strictly between the two irrational turns. Indeed the corresponding jump is at least $2^{-p_H Q}$. We give the requisite operator estimate next.

### The internal kernel

For $h\in L^2(0,1)$,
$$
          \iint Q(s,t)|h(s)h(t)|\,ds\,dt\lesssim \|h\|_2^2.        \tag{3}
$$
On the tree of Farey intervals starting at $(0,1)$ and subdividing at mediants, let $b_J,d_J$ be the endpoint denominators of $J$. Then
$$
 Q(s,t)=1+\sum_J\min(b_J,d_J)\mathbf1_J(s)\mathbf1_J(t)
$$
off the diagonal and rational turns. At each subdivision the larger denominator increases by the old minimum, including the final subdivision separating $s,t$.

The weights $w_J=\min(b_J,d_J)|J|^2$ satisfy
$\sum_{J\subseteq I}w_J\lesssim |I|$ on this tree. To see it, write $b\le d$ for the sorted denominators of $I$. Charge each weight to the endpoint with smaller denominator $u$, resolving ties arbitrarily. The other denominators $v\ge u$ on each side are restricted to one residue class modulo $u$ by the determinant-one rule. Thus the total charge at a given rational is bounded by $C/u^3$ from summing $1/(uv^2)$. For the interior of $I$, sum over $u\ge b+d$ using at most $1+u|I|$ points at each denominator. This costs $O(|I|)$, as does the endpoint of denominator $d$. For the other endpoint sum with $v\ge d$ to get $O(1/(bd^2)+1/(b^2d))$.

By summing first over maximal intervals on which the average of $|h|$ exceeds a level and then integrating in the level, the sum of weights times squared averages is bounded by a constant times the squared $L^2$ norm of the tree maximal function. The ordinary Hardy–Littlewood maximal inequality on the line bounds this by $C\|h\|_2^2$, proving (3).

By duality on each half, (3), Cauchy–Schwarz in $z$ and the preceding two-point estimate bound the $L^2$ norm of the radial variation by $C\sqrt{p_HE_H}$. This proves existence of radial limits almost everywhere for each internal measure as well. Adding the arc cost and using bounded overlap proves (2). The main component can be added separately by the same kernel estimate on the halves, using any fixed inner radius and period one.

## 3. Only one internal mode needs separate control

Use $\widehat G_H(n)=\int_0^1G_H(u)e(-nu)\,du$ and put $\delta_H=c_{H,-}-c_{H,+}$. Since
$$
       \int_0^{1/2}e(-nu)\,du
                  =b_n:=\frac{1-(-1)^n}{2\pi i n}\quad (n\ne0),
$$
Parseval applied to the two constants in (2) gives
$$
   \sum_H\frac1{p_H}\sum_{n\ne0}
                |\widehat G_H(n)-b_n\delta_H|^2\lesssim E .          \tag{4}
$$
In particular the entire family of corrected functionals
$$
       \widehat G_H(n)-\frac{1-(-1)^n}{2n}\widehat G_H(1),
                  \qquad n\ne0 ,
$$
has squared sum with weights $1/p_H$ at most $CE$. The correction uses exactly one positive internal mode per component and works for **both signs** of the other modes. For every $F$ the following three sums are finite together, with each bounded by a constant times $E$ plus a constant times either of the other two.
$$
  \sum_H\frac{|\delta_H|^2}{p_H},\qquad
  \sum_H\frac{|\widehat G_H(1)|^2}{p_H},\qquad
  \sum_H\frac1{p_H}\int_0^1 |G_H(u)-\widehat G_H(0)|^2\,du.         \tag{5}
$$
This uses only $b_1\ne0$ and $\sum_{n\ne0}|b_n|^2<\infty$. The first sum can also be taken with $\delta_H$ replaced by the difference of the two half means, by (2).

One reason to study these estimates is the question of totality of the rows
$$
       P_{H,n,j}=\sqrt{n/j}\int_0^1 e(j\Theta_H(u)-nu)\,du,\qquad n,j\ge1.
$$
If $F(z)=\sum_{j\ge1}x_j z^j/\sqrt j$ and $Px=0$ in the sense of the individual rows, every $G_H$ has zero positive modes. In particular all of (5) are bounded by $C\|x\|_2^2$. Only the first row on each component is needed for this conclusion.

## 4. A closed subspace and a gap in the growth of the rows

Here is a characterization of when the sums in (5) are finite. It uses **one** probability law on the real slice and its tuned copies. Write $A_H$ for tuning of angles by the two words of length $p_H$ defining $a,b$, with $A_H$ the identity for the main component. Use the parameter and angle correspondence of [Zakeri, §2](https://arxiv.org/pdf/math/0210382#page=6).

Construct a random turn $t$ by its binary expansion. Start with $011110$, then concatenate independent words, each $01$ or $10$ with probability $1/2$. Let $\nu$ be its law. Define the matching subspace
$$
  \mathcal Y=\{ F:\ F^*(e(A_H(t)))=F^*(e(A_H(1-t)))
       \text{ for }\nu\text{-almost every }t,\text{ for every }H\}.       \tag{6}
$$
We include the main component and work modulo additive constants. Under local connectivity these pairs land together. The proof of the estimates uses only their periodic approximants. We will check that both radial traces are defined and their difference is a bounded map to $L^2(\nu)$ for each $H$.

**Theorem.** The space $\mathcal Y$ is closed in Dirichlet norm. It is exactly the domain of finiteness of any of the sums in (5), and on it all those sums are at most $CE$ for an absolute constant. In particular the full trace with its constant coefficients removed is a bounded operator on this subspace with target norm squared
$$
       \sum_H p_H^{-1}\sum_{n\ne0}|\widehat G_H(n)|^2 .
$$
Off this subspace one has the following stronger divergence. For some fixed positive integer $p$ and $m=pr$, all sufficiently large integers $r$ satisfy
$$
          \sum_{K:p_K=m}|\widehat G_K(1)|^2 \ge c_F 2^{r/2} .          \tag{7}
$$
Thus even a subexponential bound along the factorials on just this one mode forces the full weighted estimate in both directions of the internal Fourier index.

### Periodic approximants and their angular laws

Let $t_l$ repeat periodically the first $r=6+2l$ digits of $t$. For $l\ge1$ the cyclic word has one run of four ones, and every other run of ones or zeros has length at most two. Hence it has exact period $r$. No positive shift of this word or its complement lies strictly between the word and its complement in binary order. Indeed a turn starting with zero can be at least $t_l$ only if it begins $01111$, unique among these rotations and reflected rotations. The analogous assertion for turns starting with one follows by reflection. By [Zakeri, Theorem 3.7](https://arxiv.org/pdf/math/0210382#page=11) and the rational ray theorem, $t_l,1-t_l$ are the two characteristic angles at a real root of period $r$. With a continuous landing map the limiting pair therefore lands together on the real slice.

The two tuned periodic angles $A_H(t_l),A_H(1-t_l)$ are therefore the root angles of a component $K_l$ of period $p_H r$. The $2^l$ different choices give distinct components. For $p=p_H\ge2$ the formula
$$
     A_H(t)=a+W(B-1)\sum_{j\ge1}t_j B^{-j}
$$
shows that the two limits are within $W/B$ of the two endpoints, respectively. The same holds for the periodic approximants. Thus $W_{K_l}\ge W/2$. For the main tuning the starting digits already give separation at least $1/32$. In all cases
$$
 |A_H(t)-A_H(t_l)|+|A_H(1-t)-A_H(1-t_l)|
                  \lesssim d_{K_l}                                 \tag{8}
$$
by the common prefix and the lower bound for $W_{K_l}$.

Each tuned law $\nu_H^\pm$, the distribution of $A_H(t)$ or of $A_H(1-t)$, obeys
$$
    \sup_x \nu_H^\pm\{u:d_{\mathbb T}(u,x)<2^{-k}\}
                           \le C 2^{-k/(2p)}.                       \tag{9}
$$
Indeed an interval of this length meets a bounded number of binary cells of depth $k$, each fixing at least $\lfloor k/p\rfloor$ full input digits, hence at least $k/(2p)-4$ independent choices. Boundary atoms do not occur.

### A second overlap estimate

Let $S_H$ be the union of the two tuned supports. The distinction from the two staircase supports of §2 is important. Here nested wakes can use the same region. However if
$$
                I_K\subsetneq I_H,\qquad I_K\cap S_H\ne\varnothing ,
             \quad\text{then}\quad p_K\ge 2p_H .                   \tag{10}
$$
For $H$ the main component this is immediate. Otherwise approximate a point of $S_H$ strictly in $I_K$ by the corresponding periodic tuned endpoints of $K_l$ from above. Such a sequence exists at every point of the support by compactness and continuity of the block coding. Eventually the endpoint belongs to $I_K$, hence so does its companion by noncrossing. Thus the pair of $K$ separates the center of $K_l$ from the center of $H$. Both belong to the tuned copy $\iota_H(M)$. Every periodic pair separating two points of this copy comes from a tuned component, as in [Schleicher, proof of Proposition 4.7](https://armj.math.stonybrook.edu/pdf-Springer-final/016-0042.pdf#page=20). Its period is the original period multiplied by $p_H$. Tuning the main component would give $K=H$, so the original period is at least two.

For the two tuned angular laws use the regions
$$
 \mathcal U_H=\{(1-u)e(t):0<u<2d_H,\ d_{\mathbb T}(t,S_H)<4u\}
                      \qquad(p_H\ge2).
$$
For any fixed constant $c>0$, at points of depth $u\asymp 2^{-k}$ with $k\ge1$,
$$
           \sum_{H:z\in\mathcal U_H}2^{-c k/p_H}\lesssim_c1 .        \tag{11}
$$
As in §2 only boundedly many have some endpoint within $5u$. The remaining wakes form a chain containing the $4u$-neighborhood of $t$, so the periods at least double at each step by (10). They are at most $k+O(1)$ since $u<2d_H$. Summing from the largest period back gives (11).

### Comparing the paired limits to the anchors

Use the minus superscript for the turn $A_H(t)$ and the plus superscript for $A_H(1-t)$. We claim
$$
   \sum_{H:p_H\ge2}\frac1{p_H}\sum_\pm
       \int |F^*(e(\theta))-c_{H,\pm}|^2\,d\nu_H^\pm(\theta)
                              \le C E.                              \tag{12}
$$
For the short arcs at depth $d_H$ the argument of §2 applies, since the length in turns is at most $W/B\le (5/4)d_H$. The arc and its averaging disks are within $\mathcal U_H$, and their angles are within $2d_H$ of the corresponding endpoint. At depths comparable to $d_H$ these parts alone have bounded overlap by (1).

Split each radius below depth $d_H$ into ranges $2^{-k-1}<u\le2^{-k}$, truncating the top range. Write $E_{H,k}$ for the integral of $|F'|^2$ on the part of $\mathcal U_H$ with $2^{-k-2}<u<2^{1-k}$. At a fixed turn $\theta$, squared variation on this radial step is at most a constant times the corresponding integral restricted to angles within $C2^{-k}$ of $\theta$. This follows from the mean bound on disks of radius $u/8$ as before. By Fubini and (9) the $L^2(\nu_H^\pm)$ norm of the variation is at most
$C2^{-k/(4p_H)}\sqrt{E_{H,k}}$.
Summing the norms and applying Cauchy–Schwarz gives a bound on squared total variation in $L^2$ of
$$
                          C p_H\sum_k 2^{-k/(4p_H)}E_{H,k}.
$$
This also proves almost everywhere radial convergence. Dividing by $p_H$ and summing by (11) proves (12). At a fixed component, including the main one, the same proof from depth $1/2$ with ordinary full-disk energy gives boundedness to $L^2$ after subtraction of $F(0)$.

For each fixed law the convergence is also nontangential almost everywhere. Indeed the bound on the variation on one radial step applies as well to the maximum difference on an arc of length $C_0 2^{-k}$ at any radius of that step, using the energy in a fixed wider angular box and dropping the restriction to $\mathcal U_H$. The norms still sum in $k$ for each fixed $H,C_0$. This proves the assertion for all integer aperture constants simultaneously.

### Proof of the theorem

Boundedness for each fixed $H$ makes $\mathcal Y$ closed. For $F\in\mathcal Y$, the two paired values in (12) agree under the coupling by $t$. Subtract and use the squared triangle inequality to bound the first sum of (5), hence all three by (4).

Conversely suppose the paired limits differ on a set of positive probability for one $H$. For its periodic approximants, (8) and nontangential convergence give
$$
        \delta_{K_l}\longrightarrow
                 F^*(e(A_H(t)))-F^*(e(A_H(1-t)))
$$
almost surely. Therefore $|\delta_{K_l}|$ exceeds a fixed positive constant on at least a fixed positive fraction of the $2^l$ choices, for every sufficiently large $l$. The sum of squares of these differences at period $m=p_H(6+2l)$ is at least $c2^l$. By (4) the total squared error on this whole level in replacing $\widehat G_K(1)$ by $b_1\delta_K$ is at most $C m E$. The reverse triangle inequality gives (7) for these even multiples.

For arbitrary large $r$ use the first $r-2$ digits and append $01$ before periodic repetition. This creates no further run of four equal digits, even at the cyclic join. The same real-root test works. Losing two common digits changes the comparison in (8) by a factor bounded for the fixed tuning, so the approach is still nontangential. Each component now has probability at most $C2^{-r/2}$ from the number of complete independent blocks. A fixed positive probability therefore still gives at least $c 2^{r/2}$ distinct components. This proves (7).

The space in (6) is proper. For instance $F(z)=z$ fails already for the main component. Thus the correction in §3 cannot be dropped on the full Dirichlet space. In contrast, on the kernel of the individual first rows the entire weighted trace is controlled. This result leaves open whether the full collection of positive rows has trivial kernel. In particular, boundedness with the weight $1/p_H$ does not prove unweighted summability of internal Dirichlet energies or evaluate the area.


## 5. Which sets of periods suffice?

Write $A_m(F)=\sum_{p_K=m}|\widehat G_K(1)|^2$. For an infinite set of positive integers $S$, consider the test
$$
      \limsup_{\substack{m\to\infty\\m\in S}}
                     (1+A_m(F))^{1/m}=1.                           \tag{13}
$$
It characterizes $\mathcal Y$ if $S$ contains arbitrarily large multiples of every positive integer. Indeed (5) on $\mathcal Y$ implies $A_m(F)=O(m)$, while (7) precludes (13) off $\mathcal Y$. Thus factorial periods suffice.

Here we show the converse for $M$, using local connectivity, exhaustion of the interior by hyperbolic components and the analytic extension of each inverse multiplier chart $g_K$ to a neighborhood of the closed disk. These are separate geometric inputs. See [the analytic collar](MandelbrotArea/AnalyticCollar.lean), [the joint exceptional set argument](swarm/exceptional/ZeroExceptional.lean) and [the local connectivity proof](https://zenodo.org/records/25542974). The null exceptional set also suffices for exhaustion here since a nonhyperbolic component of the interior would be open.

Fix $p\ge2$ and a real component $H$ of period $p$. For example the periodic binary word $0\,1^{p-1}$ and its reflection give such a root by the same rotation test. The tuned real interval $J=\iota_H([-2,1/4])$ is a nondegenerate real interval. Indeed the two coding words are complementary, so reflected angles remain reflected. For a real boundary point use a landing angle and its reflection, and for a real interior point use the preserved multiplier on the corresponding real component. The conjugate rays at each real root tune to conjugate rays, hence its tuned component is real as well.

Take a real smooth function $h$ supported on $J$ and strictly positive in its open interior. Put
$$
       R(u)=\int_J \frac{h(t)}{t-u}\,dt,\qquad
       F(z)=\overline{R(\Psi(1/\bar z))},\qquad F(0)=0.
$$
The Cauchy integral and its derivative are bounded off $J$ and $R'(u)=O(|u|^{-2})$ at infinity. Indeed integrating by parts gives the same Cauchy transform of $h'$ for the derivative. On bounded sets subtract the value of the density at the real projection on a symmetric integration interval large enough to include the support. The difference costs a bounded integral by smoothness, and the constant term is bounded by integrating explicitly. The side limits differ by $2\pi i h$ from the Poisson kernel. Thus $F$ is a bounded analytic Dirichlet function by conformal change of variables.

If $K$ misses $J$, $R$ is bounded and holomorphic on $K$, and $G_K$ agrees almost everywhere with the conjugate boundary values of $R\circ g_K$. The possible exceptional internal turns map to the real line. There are only finitely many, since $\Im g_K(e(u))$ is real analytic and cannot vanish identically. All positive modes vanish. If $K$ meets $J$, a preimage under tuning of any intersection point must lie in the interior of $M$, since a landing angle of a boundary preimage would tune to an external ray landing inside $K$. Hence $K$ is a tuned component and $p$ divides $p_K$. We have proved
$$
       A_m(F)=0\ (p\nmid m),\qquad A_{pr}(F)\lesssim_h 2^r ,          \tag{14}
$$
where the second estimate counts components of period $r$ before tuning.

On the other hand the two tuned angles in (6) land together in the open interior of $J$ almost surely. In the original real interval the endpoints have angles $1/2$ and $0$, excluded by the marker. Equivalently use injectivity and reflection of the exterior map, which carries the upper exterior half-plane to the upper one and similarly below. The tuned angles are reflected and approach the real interval from opposite sides. The nonzero jump of $R$ gives $F\notin\mathcal Y$. This proves necessity in (13), including failure for the primes.

In fact $\lim_{r\to\infty}r^{-1}\log_2 A_{pr}(F)=1$ for this example. For any fixed integer $L\ge3$ replace the marker by $0\,1^{L+2}\,0$ and follow it by independent uniform words $0v1$ of length $L$, where $v$ has $L-2$ free bits. The unique longest run still identifies the marked rotation when the first $r-2$ digits are completed by $01$. The separation of the two original angles is bounded below in terms of $L$. Counting complete blocks gives (9) with exponent $(L-2)/(Lp)$, so the fixed-law nontangential argument applies. Every particular length-$r$ approximation has probability at most $C_L2^{-r(L-2)/L}$. As above the paired limits have a nonzero difference almost surely. The proof of (7) now gives $A_{pr}(F)\gtrsim_{F,L}2^{r(L-2)/L}$. Let $L$ tend to infinity and use (14). In particular no fixed positive allowance for exponential growth forces membership in $\mathcal Y$.

## 6. A lower bound for the exterior energy of rational principal parts

Write $\Omega=\mathbb C\setminus M$ and $dm=dA/\pi$. Let $R$ be a proper rational function with poles in hyperbolic components. For $F(z)=\overline{R(\Psi(1/\bar z))}$, the two traces in (6) agree. This follows under local connectivity by landing. It follows also without it by (5), since on components free of poles the sum of squared nonconstant Fourier coefficients is bounded by $\int_H|R'|^2dm$ and the remaining finitely many components contribute finite sums. Applying the theorem gives
$$
   \sum_H\frac1{p_H}\sum_{n\ne0}
        \left|[w^n]R(g_H(w))\right|^2
               \ \lesssim\ \int_\Omega |R'(u)|^2\,dm(u).            \tag{15}
$$
The coefficients at a component containing poles use its Laurent expansion near the unit circle.

For an explicit matrix form let $F_m$ be the monic Faber polynomials for $M$. Set, for $i=(H,n)$ with $n\ge1$,
$$
     R_i(u)=-\sqrt n\,[z^n]\log(u-g_H(z)),\qquad
     U_{i,m}=\sqrt{n/m}\,[z^n] F_m(g_H(z)).
$$
The $R_i$ have a single pole at the center of $H$. Expanding the logarithm near infinity yields
$$
   R_i(\Psi(w))=\sum_{m\ge1}U_{i,m}w^{-m}/\sqrt m,
$$
by the generating function $-\log((\Psi(w)-u)/w)=\sum_{m\ge1} F_m(u)w^{-m}/m$. The only negative mode of $R_i(g_H(w))$ is $w^{-n}/\sqrt n$, by separating $\log(w-z)$ from the logarithm of the divided difference. On other components there are none. Apply (15) to $R=\sum_i a_i R_i$ for an arbitrary finite family. Keeping only the negative modes gives
$$
     \boxed{\displaystyle
         \sum_{H,n}\frac{|a_{H,n}|^2}{p_H n}
                \lesssim \sum_{m\ge1}\left|\sum_i a_i U_{i,m}\right|^2 .}       \tag{16}
$$
For comparison the right side is at most $\sum_i|a_i|^2$. Integrate $|R'|^2dm$ outside small multiplier disks $|w|\le \epsilon$ about the poles by Green's formula. The result is the sum of $|a_{H,n}|^2\epsilon^{-2n}$ less the positive-frequency energies on the small circles. The punctured pole components already contribute at least $\sum |a_{H,n}|^2(\epsilon^{-2n}-1)$ by orthogonality. Subtracting gives the upper bound. Thus $UU^*$ is bounded below as a quadratic form by a constant times the diagonal matrix with entries $1/(p_H n)$.

At a residual boundary point $\xi$ outside all component closures, suppose $\int_\Omega|u-\xi|^{-4}dm(u)$ is finite. Under local connectivity the same argument for $R(u)=1/(u-\xi)$ still gives (15), since the paired limits agree wherever finite and the trace theorem already gives finiteness almost surely for the two laws at each component. In particular
$$
     \sum_H\frac{|g_H'(0)|^2}{p_H\,|g_H(0)-\xi|^4}
               \lesssim \int_\Omega |u-\xi|^{-4}\,dm(u).
$$
These estimates have a period cost. Neither the vanishing of the common kernel of the positive rows nor a finite evaluation of $|M|$ follows here.
