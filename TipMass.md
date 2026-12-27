# Area seen at the negative tip

Informal mathematics, December 27, 2026. Let $P_j(c)=f_c^j(c)$, $f_c(z)=z^2+c$, $dm=dA/\pi$, $a=m(M)$, and put $T=3\pi^2/8$. The rescaled area measures have the following vague limit on the whole complex plane.
$$
  \boxed{\quad
   4^{4n}m\{c\in M:4^n(c+2)\in\cdot\}
       \ \longrightarrow\
       a\sum_{\substack{j\in\mathbb Z\\ l\ge0}}
              t_{jl}^2\,16^{-j}\delta_{t_{jl}},
       \qquad t_{jl}=T(2l+1)^2\,4^{-j} .\quad}                     \tag{1}
$$
The support of the limit is the nonnegative real ray. Its mass is concentrated on a countable dense subset there. In particular
$$
     \lim_{\epsilon\downarrow0}\frac1{\log(1/\epsilon)}
             \int_{M\cap\{\epsilon<|c+2|<1\}}
                       \frac{dm(c)}{|c+2|^4}
          =\frac{2a}{27\log4}.                                     \tag{2}
$$
Thus the normalized area after inversion at $-2$ has an exact logarithmic growth coefficient. The same proof gives $m(M\cap B(-2,r))\asymp r^4$. The upper estimate uses elementary orbit comparisons. For the mass at an individual point of (1), we use the [joint proof of full attracting area](swarm/exceptional/ZeroExceptional.lean). The proof controls parameters which leave the rescaled copy but might still stay in $M$.

Finally we give a moving-point expansion for the potential $X(c)=\int_M |z-c|^{-2}dm(z)$. Its application to relative coefficient asymptotics is in [Relative](Relative.md). The constant $a$ remains unevaluated.

## 1. The orbit is forced to visit a very small disk

Fix a compact parameter annulus
$$
       0<A_0\le |4^n(c+2)|\le A_1<\infty,\qquad \epsilon_n=2^{-n}.
$$
All constants below can depend on this annulus. Write $\xi=\epsilon_n$. For $c\in M$ every point $u$ on a bounded orbit has $|u|\le2$ and $|\Im u|\le C\xi$ by the following comparison. Write $R(z)=\operatorname{arccosh}((|z-2|+|z+2|)/4)$. This is the Green function at $-2$ in the dynamical plane. Indeed $z=2\cosh(R(z)+i\theta)$ for some real $\theta$, so $R(f_{-2}(z))=2R(z)$. The change from $f_{-2}$ to $f_c$ costs at most $C\xi$ in this equality, by the square-root modulus of continuity of the inverse hyperbolic cosine on $[1,\infty)$. Iterating along a bounded orbit gives $R(u)\le C\xi$ and $|\Im u|\le 2\sinh R(u)$. Write $\beta$ for the fixed point near 2, and $\Delta(u)=|u^2-\beta^2|^{1/2}$. The exact identity
$$
     |f_c'(u)|\frac{\Delta(u)}{\Delta(f_c(u))}
              =\frac{2|u|}{|u^2+c+\beta|^{1/2}}                  \tag{3}
$$
follows from $f_c(u)-\beta=u^2-\beta^2$. Discard the countable set of parameters for which a critical orbit entry equals $\pm\beta$, since each satisfies a nonzero polynomial equation $P_{i+2}=P_{i+1}$. Thus the identity can be used at every step.

Choose $B$ large and call a visit small if $|u|\le B\xi$. The right side of (3) is at least $\lambda_0>1.9$ elsewhere, since $|c+\beta|\le C\xi^2$. Starting at the critical value, or immediately after a small visit, the orbit starts within $C_B\xi^2$ of $-2$. Hence its first $m_0=n-C_B'$ entries stay within $1/10$ of $-2,2,2,\ldots$ in that order, with fixed integer $C_B'$ sufficiently large. This uses error propagation by at most 4 per step on the disk of radius 2. On these entries the right side of (3) is at least $2(1-O_B(\xi^2))$.

Consider the ordinary entries $u_0,\ldots,u_{m-1}$ up to but excluding the next small visit $u_m$. Then $m=m_0+j$ for $j\ge0$, $\Delta(u_0)\le C_B\xi$, and $\Delta(u_m)\gtrsim1$. Multiplying (3) gives
$$
              \prod_{i<m}|2u_i|\ge c_B\xi^{-2}\lambda_0^j.         \tag{4}
$$
Every partial product of length $k\le m$ is at least $c_B'\lambda_0^k$. Indeed if $|u_k|\le 3/2$ the metric estimate gives the stronger $c_B'\xi^{-1}\lambda_0^k$. Otherwise apply that bound up to the last such index, use $|2u_i|>2B\xi$ there, and all subsequent factors are at least 3. With no such index the bound is immediate.

Call a visit deep when $|u|\le D\xi^2$ for a sufficiently large fixed $D$. We prove below that almost every parameter of $M$ in this annulus has a deep visit. This uses expansion along finite orbit segments only.

## 2. A summable estimate over all itineraries

First consider orbits that reach $|u|\le D\xi^2$ and stop them at the first such visit. Suppose there are $s$ small visits through this one. The successive blocks of ordinary entries have lengths $m_0+j_1,\ldots,m_0+j_s$, starting with the critical value. Partition according to these lengths, the signs of the real parts at each of the extra $j_i$ entries, and the sectors of width $\pi/2$ at all nonterminal small visits. The initial $m_0$ signs in each block are forced. The number of cells at fixed lengths is at most
$$
                          4^{s-1}2^{\sum_i j_i}.
$$
For two parameters in the same cell, apply the following estimate to corresponding ordinary entries.
$$
     |u+v|\ge \cos(\theta)\sqrt{|2u||2v|}
$$
when both arguments lie within $\theta$ of the same real half-axis. We may take $\theta=O_B(\xi)$ during the initial $m_0$ steps, and $\theta\le\arcsin(C/B)$ for the extra entries. Thus for a fixed $\lambda>\sqrt2$, by taking $B$ sufficiently large at the outset, the full and partial bounds in (4) hold also for the product of the sums along the two orbits, with $\lambda$ in place of $\lambda_0$ and changed constants. At a nonterminal small visit the factor is at least $D\xi^2$ by sector matching.

For clarity, if $u_i,v_i$ are the corresponding critical value orbits for $c,d$ and $A_j=\prod_{i<j}(u_i+v_i)$, their difference at a stopping time $k$ is exactly
$$
             u_k-v_k=(c-d) A_k
                    \left(1+\sum_{j=1}^k A_j^{-1}\right).           \tag{5}
$$
This follows from $u_{i+1}-v_{i+1}=(u_i+v_i)(u_i-v_i)+c-d$ and applies whenever the products are nonzero. The reciprocal-product bracket remains bounded away from zero uniformly in the entire itinerary. On the first block it tends to $2/3$ by the partial bounds and termwise convergence. After each nonterminal small visit the cumulative product is at least $(c_B D)^i$ through the $i$-th such visit, and subsequent partial products through the ordinary block add at most $C_B(c_B D)^{-i}$ to the absolute sum of reciprocals. Fix $D$ large enough that these total less than $1/6$.

Since $c_B$ is fixed before choosing $D$, we may increase $D$ further below. The two terminal entries have difference at most $2D\xi^2$. Hence the diameter of each cell is at most
$$
              C_B D\xi^4(c_B D)^{1-s}\lambda^{-\sum_i j_i}.
$$
Square and multiply by the count. Since $2/\lambda^2<1$, increasing the fixed $D$ if needed makes the resulting sum over all lengths and $s$ bounded by $C_D\xi^8$. The part with $j_1>J$ is bounded by $C_D\xi^8(2/\lambda^2)^J$. Also, if the first small visit is of modulus larger than $L\xi^2$ for $L>D$, there are at least two visits and the first small factor improves by $L/D$. The area of this part is at most $C_D\xi^8(D/L)^2$. In particular up to a uniformly small error after multiplication by $4^{4n}=\xi^{-8}$, the first small entry is of order $O_L(\xi^2)$ and its index is $n+j$ with $j$ in a fixed finite set.

The remaining orbits have area zero, for each sufficiently large **fixed** $n$. If there are infinitely many small visits with none deep, stop at the $s$-th small visit. The same diameter proof changes only the bound for the terminal difference, now $2B\xi$. The summed area at fixed $s$ is bounded by $C_{B,D}\xi^6\rho^{s-1}$ for a fixed $\rho<1$, hence tends to zero. If there are finitely many small visits with none deep, fix their indices and the initial cell choices. The infinite ordinary tail can be stopped after any $k\ge m_0$ of its entries. Its product is bounded below by $c_B'\lambda^k$ by the partial product argument. The reciprocal bracket still stays bounded away from zero. This includes the case of no small visit, by the same limit on the first block uniformly for $k\ge m_0$. The terminal difference is at most 4. Thus for each of at most $2^k$ further sign patterns the diameter is $O(\lambda^{-k})$. Letting $k\to\infty$ and taking the countable union of initial choices proves the assertion.

## 3. The centers that carry the mass

Uniformly on compact complex $t$-sets, for each fixed integer $j$,
$$
       P_{n+j}(-2+4^{-n}t)\longrightarrow
              Y_j(t)=2\cos(2^j\sqrt{2t/3}).
$$
For a direct proof let $F_n(t)=P_n(-2+4^{-n}t)$. On a fixed small disk these functions are bounded uniformly for $n\ge1$ by the same quadratic error estimate as in [Extremum §3](Extremum.md#3-a-parabolic-envelope-for-nearby-competitors), with central orbit $-2,2,2,\ldots$. The recurrence is $F_{n+1}(t)=F_n(t/4)^2-2+4^{-n-1}t$. The derivative at 0 tends to $-2/3$ by the derivative form of (5), and each next Taylor coefficient converges by contraction with factor $4^{1-k}$ at degree $k\ge2$. The limit is identified by the cosine doubling identity, and the recurrence extends convergence to all compact sets. Replace $n$ by $n+j$ and $t$ by $4^jt$.

The simple zeros of $Y_j$ are exactly $t_{jl}$ in (1). They are distinct over all $j,l$ by oddness of $2l+1$. For fixed $j$ and large $n$, the condition $|P_{n+j}|\le L\xi^2$ in the parameter annulus therefore restricts $c$ to disks of radius $O_{j,L}(\xi^4)$ around the actual centers $b_{n,j,l}=-2+4^{-n}(t_{jl}+o(1))$. This follows by uniform local invertibility around the finitely many limiting zeros in a slightly enlarged compact annulus. The actual zeros are real and simple by local convergence and symmetry. They have exact period $n+j+1$ since a proper divisor would give a return by half that time, impossible during the initial block near the orbit of $-2$.

For each of these fixed $j,l$ put $p=n+j+1$, $r=P_{p-1}'(b_{n,j,l})$, $J=(f_{b_{n,j,l}}^{p-1})'(b_{n,j,l})$. Then
$$
        r\sim4^n Y_j'(t_{jl}),\qquad r/J\to 2/3,
       \qquad \frac1{rJ}\sim t_{jl}4^{-j}4^{-2n}.                 \tag{6}
$$
The first estimate is derivative convergence. For the second, all but a fixed terminal segment follow the fixed point near 2 after the first step. In the terminal segment the limiting entries before the return are nonzero, since no earlier $Y_{j'}$ vanishes at $t_{jl}$. Thus the bracket in the derivative formula tends to $2/3$ by the same uniform geometric estimate as before. Finally $Y_j'(t_{jl})^2=(2/3)4^j/t_{jl}$.

## 4. A local area limit with a restart after escape

For this section fix $j,l$, use $b=b_{n,j,l}$ and $\Delta_n=1/(rJ)$. We prove
$$
                \mathbf1_M(b+\Delta_n w)\longrightarrow\mathbf1_M(w)
                              \quad\text{in } L^1_{\rm loc}(dm).       \tag{7}
$$
In bounded sets of $(w,X)$ there is local uniform convergence
$$
    T_{n,w}(X):=J f_{b+\Delta_n w}^p(X/J)
                           =X^2+w+O(4^{-n}).
$$
Indeed the first step changes the input $b$ by $\Delta_n w+X^2/J^2$ and each further step changes the parameter by $\Delta_n w$. The linear terms in the final result before multiplying by $J$ are $J X^2/J^2+r\Delta_n w$. At step $i$ the orbit discrepancy is bounded by $C4^i 4^{-2n}$ through $p$ steps. This follows by induction from the bound four on the derivative at each central orbit entry, summing the quadratic errors with a larger constant. The nonlinear remainder before scaling is at most $C\sum_{i<p}4^{p-i}(4^i4^{-2n})^2=O(4^{-2n})$.

If $w$ has an attracting cycle for $f_w$, its critical orbit is attracted to that cycle. Choose a small trapping disk for the corresponding iterate which is reached by a finite critical prefix. These strict inclusions persist for $T_{n,w}$, so $b+\Delta_n w\in M$ for all large $n$. Indeed boundedness at multiples of $p$ implies boundedness for the full orbit at this fixed $n$. The [exceptional set theorem](swarm/exceptional/ZeroExceptional.lean) makes this the required almost everywhere lower assertion on $M$.

### Escaping in the model

Fix a compact set $E\subset\mathbb C\setminus M$. Choose a large integer $k$ independent of $n$, and write $d=2^{k-1}$. On $E$ we may cover the input $w$ by $O_E(d^2)$ disks of radius $c_E/d$ such that
$$
       Z(w)=T_{n,w}^k(0),\qquad
       |Z(w)|\ge \exp(\eta d),\qquad
       |Z(w)-Z(w')|\ge \exp(\eta d)|w-w'|                           \tag{8}
$$
on each disk, with the values of $Z$ on that disk in a sector of width $\pi/2$. Here $\eta>0$ is fixed, $k$ is sufficiently large, and then $n$ is sufficiently large depending on $k$.

For verification, $f_w^k(0)$ equals $\Phi(w)^d(1+o(1))$ uniformly on a fixed compact neighborhood of $E$. Indeed once the orbit is large, the identity for the external coordinate follows by the converging product of factors $(1+w/P_i(w)^2)^{1/2^{i+1}}$, or by the dynamical Böttcher coordinate at infinity. The relative error tends to zero uniformly also with its first derivative on a slightly smaller neighborhood by Cauchy's estimate. The minimum of $|\Phi|$ there is greater than one and $\Phi'/\Phi$ is bounded above and away from zero. Hence the value and derivative of $f_w^k(0)$ on each disk differ by small relative errors from their values at its center for a sufficiently small $c_E$. This gives the sector and the lower difference estimate by integration along segments. Local uniform convergence of the rescaled family with first derivatives now proves (8) for each fixed $k$.

### Excluding a late return

Take $c=b+\Delta_n w$ with $w$ on one such disk and $c\in M$. Its critical orbit has an entry $u=Z(w)/J$ at step $kp$. By (6) and (8), $D\xi^2<|u|\le B\xi$ when $k$ is large enough and then $n$ sufficiently large. The upper bound uses only boundedness of $Z$ at fixed $k$. Thus $u$ is a small visit. For two distinct parameters $c,c'$ on this chart, with corresponding entries $u,u'$, the ratio after the next step satisfies
$$
  \left|\frac{f_c(u)-f_{c'}(u')}{c-c'}\right|
   =\left|1+\frac{Z(w)+Z(w')}{J^2\Delta_n}
                     \frac{Z(w)-Z(w')}{w-w'}\right|
                        \ \gtrsim_E\ \exp(2\eta d) .
$$
Indeed $J^2\Delta_n=J/r\to3/2$, and the sector condition prevents cancellation.

Start the cells of §2 at the two entries $f_c(u),f_{c'}(u')$. They begin ordinary blocks with exactly the same uniform estimates, since $|u|,|u'|\le B\xi$. The initial $1$ in the bracket of (5) is now replaced by the last displayed complex ratio. The sum of absolute reciprocals in that bracket is bounded by a constant independent of $k,n$ by (4) and sector matching at all later nonterminal small visits. This applies also to truncated tails. Consequently all the diameter bounds in §2 gain a factor $O_E(\exp(-2\eta d))$ and the no-deep-visit exception still has area zero.

All these parameters lie in a single fixed annulus of §1 for large $n$, by the limit for $b$ in §3. For each disk the area in the $c$ plane is therefore $O_E(\xi^8\exp(-4\eta d))$. Dividing by $\Delta_n^2\asymp\xi^8$ gives
$$
    \limsup_{n\to\infty}m\{w\in E:b+\Delta_n w\in M\}
                            \ \lesssim_E\ d^2\exp(-4\eta d).
$$
Send $k\to\infty$. Exhaustion of the exterior in each bounded disk by compact sets and dominated convergence on $M$ finish (7).

## 5. The limit at the tip

For every fixed pair $j,l$ and every fixed $R>2$, (6) and (7) give
$$
              m(M\cap B(b_{n,j,l},R\Delta_n))
                   =(a\,t_{jl}^2\,16^{-j}+o(1))\xi^8 .
$$
For a nonnegative continuous test supported in a compact annulus the upper bound now follows from the finite list of disks and the two uniform errors of §2, sending $J,L$ to infinity. For the lower bound take any finite list of atoms and the corresponding disjoint scaled disks. The proposed atomic measure is locally finite since on a fixed disk $j$ is bounded below and at most $O(2^j)$ indices $l$ occur for each positive $j$. The estimate $O(\xi^8)$ on the fixed annulus $1/4\le |4^n(c+2)|\le1$ sums geometrically to the same bound on the enclosed disk, giving uniform tightness at zero. This proves (1).

### Inversion

On the annulus $1\le|t|<4$, whose boundary contains no atoms, use the weight $|t|^{-4}$. This cancels the measure renormalization in (1). For each $l$ there is exactly one $j$ in this shell. Its weighted contribution is $a\,64/(9\pi^4(2l+1)^4)$. Thus the limiting area per shell is
$$
                   \frac{64a}{9\pi^4}(1-2^{-4})\zeta(4)=\frac{2a}{27}.
$$
Summing by Cesàro and bounding the two incomplete shells uniformly gives (2). In particular $m(M\cap D(-2,r))\asymp r^4$ as $r\downarrow0$, with a nonconstant dependence on the logarithmic position of the radius within a factor of 4, as the atoms of (1) show.
## 6. Uniform angular expansion, including tangential approaches

There is a useful deterministic strengthening of the cosine scaling. For $Z=h+i\theta$, $h>0$, $-\pi\le\theta\le\pi$, as $Z\to0$ in the full right half-plane,
$$
 \boxed{\quad\Psi(-e^Z)=-2-\tfrac32 Z^2+O(|Z|^3).\quad}             \tag{9}
$$
In particular, with $c=\Psi(-e^Z)$ and $-t=\Psi(-e^h)$,
$$
                t+\Re c=(3/2+O(|Z|))\theta^2.                    \tag{10}
$$
No landing continuity or selection of typical angles is required for these exterior estimates.

### A uniform dynamical comparison

Let $\delta=c+2$, $d=|\delta|$, and first assume $d$ small. Write $g_c$ for the dynamical Green function and $\psi_c$ for the inverse dynamical Böttcher coordinate on $|w|>\exp g_c(0)$. Define elliptic coordinates on the entire plane by
$$
 R(z)=\operatorname{arccosh}\!\frac{|z+2|+|z-2|}{4},\qquad
 A(z)=\arccos\!\frac{|z+2|-|z-2|}{4}\in[0,\pi].
$$
Then $z=2\cosh(R(z)\pm iA(z))$ with the sign chosen according to the half-plane. Under $f_{-2}$ these coordinates transform by
$$
                       R\mapsto2R,\qquad A\mapsto T(A),\qquad
                   T(a)=\arccos(\cos 2a).
$$
By the global $1/2$-Hölder bounds for the two inverse functions on their respective ranges, replacing $f_{-2}$ by $f_c$ changes each equality by at most $\eta=C\sqrt d$ uniformly in $z$. Iteration in $R$ gives $|R(z)-g_c(z)|\le\eta$ since $R(z)-\log^+|z|$ is bounded.

For $v>g_c(0)$ and angle $\alpha$, take the tail of the external dynamical ray $z=\psi_c(e^{u+i\alpha})$, $v\le u<\infty$. At time $j$ its image is the whole tail with height $2^j v$ and angle $2^j\alpha$. Let $I_j$ be the closure of the $A$-image of that tail. It is an interval containing $\arccos(\cos(2^j\alpha))$ by the asymptotic at infinity, and $|I_j|\to0$. Since $T$ is 2-Lipschitz,
$$
  T(I_j)\subset I_{j+1}+[-\eta,\eta],\qquad
  T^2(I_j)\subset I_{j+2}+[-3\eta,3\eta].
$$
For every interval $I\subset[0,\pi]$ we have $|T^2(I)|\ge\min(2|I|,\pi/2)$. Indeed an interval of length at most $\pi/4$ meets at most two open affine pieces of slope magnitude four, and a longer interval contains one of length $\pi/4$. Hence $|I_j|\le6\eta$ by backward induction from infinity whenever $12\eta<\pi/2$. In particular
$$
 \big|A(\psi_c(e^{v+i\alpha}))-\arccos(\cos\alpha)\big|
                                  \le6\eta.                       \tag{11}
$$
Using connected ray tails removes the ambiguity of the two inverse branches at a fold. Neither this nor the $R$ estimate requires connected dynamical Julia sets.

### Returning to the parameter

For exterior $c$ write $\Phi(c)=-e^{h+i\theta}$, so $g_c(0)=h/2$ and $\psi_c(\Phi(c))=c$. Since $R(c)=O(\sqrt d)$ and $\pi-A(c)=O(\sqrt d)$, we get $h+|\theta|\lesssim\sqrt d$ at once. Choose $n$ so $4^n d\in[\epsilon/4,\epsilon]$ with fixed sufficiently small $\epsilon$ and assume $d$ small enough that $n\ge1$. Then $2^n|\theta|<\pi$ and applying (11) to $P_n(c)$ gives
$$
  P_n(c)=2\cosh\big(2^n(h\pm i\theta)\big)+O(\sqrt d).             \tag{12}
$$
The sign in (12) can depend on the orbit.

For completeness the needed quantitative version of [Extremum](Extremum.md) (9) is
$$
            P_n(c)=2\cos\sqrt{(2/3)4^n\delta}+O((n+1)d).           \tag{13}
$$
Start $Y_0=-c$, $Y_{j+1}=Y_j^2+c$, and let $B_j=2\cos\sqrt{(2/3)4^j\delta}$. We have $Y_j=P_j(c)$ for $j\ge1$, $B_{j+1}=B_j^2-2$, and $|Y_j-2|+|B_j-2|\lesssim 4^j d$ through $n$ by the small-scale induction of [Extremum](Extremum.md) §6. The corrected difference $E_j=Y_j-B_j+\delta/3$ has $E_0=O(d^2)$ and obeys
$$
          E_{j+1}=(Y_j+B_j)E_j+\delta(4-Y_j-B_j)/3 .
$$
The products of multipliers over any interval of $m$ steps are bounded by $4^m\exp(C4^n d)$. Thus $E_n=O((n+1)4^n d^2)$, proving (13).

The map $b\mapsto2\cos\sqrt{2b/3}$ is bi-Lipschitz in a small fixed disk about zero by its nonzero derivative there. Apply this to (12)–(13), choosing $\epsilon$ so both inputs lie in the disk. Since $4^{-n}=O(d)$, this gives
$$
                   \min_\pm|\delta+\tfrac32(h\pm i\theta)^2|
                                      \lesssim d^{3/2}.
$$
By real symmetry and injectivity $\Im c$ has the same sign as $\Im\Phi(c)$. Thus the nearest approximation always uses $h+i\theta$, since its imaginary part after multiplication by $-3/2$ has precisely this sign. Also $d\asymp|Z|^2$. So far this was proved when $d$ is small. Conversely, small $|Z|$ forces small $d$ by continuity along the equipotential arc from $-e^h$ to $-e^{h+i\theta}$. The radial point tends to $-2$, and a first crossing of a fixed small $d_0$ would give $d_0\lesssim |Z|^2$ by the bound just proved. This yields (9) throughout the indicated domain.

For $|\theta|\ge h$, subtraction of the two expansions gives (10) immediately. For $|\theta|\le h$, the analytic remainder in (9) has second derivative $O(h)$ throughout that segment by Cauchy estimates on disks of radius $h/2$. Its real part is even in $\theta$, giving the needed extra factor of $\theta^2$ by Taylor's theorem.

### Global angular deficit

The expansion and the disk bound of [Extremum](Extremum.md) imply, with an absolute constant $c_*>0$,
$$
                     t+\Re c\ge c_* e^h\theta^2
             \qquad (h>0,\ |\theta|\le\pi).                       \tag{14}
$$
Indeed $t+\Re c\ge |c+t|^2/(2t-1)$. As $h\to0$ with $|\theta|$ bounded below, (11) at the parameter shows $c$ stays away from $-2$. For $h$ in compact subintervals of $(0,\infty)$ the difference quotient $(c+t)/\theta$ has nonzero modulus, extending across zero by univalence. For large $h$ the Laurent expansion gives $|c+t|\gtrsim e^h|\theta|$ uniformly. This leaves only (10). Combining with the minimum theorem in [Extremum](Extremum.md) and $t-1\asymp e^h$ yields
$$
 X(\Psi(-e^{h+i\theta}))-X(\Psi(-e^h))
                        \ \gtrsim\ e^{-3h}\theta^2.               \tag{15}
$$
At boundary angles with landing values this holds by applying the minimum theorem in [Extremum](Extremum.md) and the limit of (14) directly, without needing continuity of $X$. Thus the angular maximum of $Q$ has a uniform quadratic deficit after its natural radial normalization. These comparisons do not give an allowed finite evaluation of the radial value or of the area.


## 7. The moving pole at first order

For fixed $A>0$ take $\theta$ uniform on $[-A h,A h]$ with $h\downarrow0$, using the radial values $c=\Psi(-e^{i\theta})$ almost everywhere. Write $s=|c+2|$. Set
$$
        X_0=X(-2),\qquad
        D_0=\int_M\frac{\Re(x+2)}{|x+2|^4}\,dm(x)>0.
$$
They are finite by the fourth-power disk bound. We will show
$$
           X(c)=X_0+2D_0\Re(c+2)+o_{\mathbb P}(h^2).                \tag{16}
$$
The subscript means convergence in probability after division of the error by $h^2$. We give the proof at first order since it only requires fixing signs on one block.

By (9), $s\lesssim_A h^2$, and $s\asymp h^2$ upon dropping an arbitrarily small fixed fraction of angles near zero. The Poisson density with pole $\Psi(-e^h)$ dominates a fixed positive multiple of the uniform window density. Therefore [HarmonicTip (2), (9)](HarmonicTip.md) give, outside an additional set of probability tending to zero, the uniform bounds
$$
          \sum_{i\ge0}|D_i(c)|^{-1}\le C,\qquad
          m(M\cap B(c,R))\le C R^{2+\delta_0}
$$
for some fixed $\delta_0>0$ and all sufficiently small $R$. Here $D_i(c)=(f_c^i)'(c)$, including $D_0(c)=1$, distinct from the scalar $D_0$ above. Fix an integer $K>2$ with $K\delta_0>2$.

Use $n=\lfloor\log_2(1/h)\rfloor$ and a fixed annulus as in §1, large enough to cover $B(c,s/2)$. Choose $B$ large enough that the paired expansion $\lambda$ of §2 satisfies $\log_2\lambda>1-1/(8K)$. The remaining constants can depend on all these choices.

### A fixed initial sequence of signs

Except on a further arbitrarily small fraction of the angular window, there is a fixed $q>0$ with
$$
          |P_{m_0+i}(c)|\ge q/(1+i)^2\qquad(0\le i\le4Kn).          \tag{17}
$$
Indeed, (11) applied to the dynamical ray at the corresponding iterate, followed by radial passage to the boundary, gives
$P_j(c)=2\cos(2^j\theta)+O_A(h)$ for $j\ge1$. Here $R(P_j(c))=O_A(h)$ by §1. For each $j\ge m_0$ the angular density of $2^j\theta$ modulo $2\pi$ is uniformly bounded since $2^{m_0}h$ is bounded below. Thus the failure probability is $O(q+n h)$ by summation. The countable fixed-point coincidences discarded in §1 have zero harmonic measure.

Throughout these steps the exact product (3) gives
$$
                     |D_i(c)|\lesssim 2^i/\sqrt s .
$$
Indeed $\Delta(c)\asymp\sqrt s$, the final $\Delta$ is bounded, and the relative multiplicative errors against two in (3) have total $O_q(s n^5)=o(1)$ by (17) and the initial block near $\pm 2$.

There is a sufficiently small fixed $q_0>0$ such that whenever $0\le J\le 4Kn$ and
$$
              |b-c|\le R_J:=q_0 s2^{-J}(1+J)^{-2},
$$
the first $m_0+J$ entries at $b$ are ordinary with exactly the same signs as those at $c$. Indeed for $e_i=P_i(b)-P_i(c)$,
$$
       e_l/D_l(c)=(b-c)\sum_{i=0}^l D_i(c)^{-1}
                                +\sum_{i<l} e_i^2/D_{i+1}(c).
$$

By (17) and the product bound,
$\sum_{i<m_0+J}|D_i(c)|/|P_i(c)|\lesssim_q 2^J(1+J)^2/s$.
Thus induction gives $|e_i|\le 2C|b-c||D_i(c)|$ through $m_0+J$ by taking $q_0$ sufficiently small, where $C$ bounds the reciprocal sum. The resulting errors are smaller than a fixed small fraction of $q(1+J)^{-2}$. Together with $|\Im P_i(c)|\lesssim h$ and the initial block estimate this proves the assertion for large $n$.

### The singular part

Take $s^K\le R\le s/2$. For $R\le R_0$ choose $J$ maximal with $R\le R_J$, so
$$
        R/s\asymp 2^{-J}(1+J)^{-2},\qquad
          J\le(K-1)\log_2(1/s)+O(1)<4Kn.
$$
For $b\in M\cap B(c,R)$ the prescribed signs give $j_1\ge J$ and remove a factor $2^J$ from the cell count in §2. Hence
$$
            m(M\cap B(c,R))
             \lesssim s^4\,2^{-J}\sum_{j\ge J}(2/\lambda^2)^j
             \lesssim s^4\lambda^{-2J}.
$$
For $R>R_0$ use the fourth-power bound with $J=0$. Dividing by $R^2$ gives at most
$$
          C s^2(1+J)^4 (2/\lambda)^{2J}
                \lesssim s^{7/4}(1+\log(1/s))^4 .
$$
Summing over dyadic annuli and using the $2+\delta_0$ bound below $s^K$ shows that
$\int_{M\cap B(c,s/2)}|x-c|^{-2}dm(x)=o(s)$ uniformly on the retained set. Its complement in the angular window can have arbitrarily small probability.

The part of $|x+2|\le 2s$ outside this last disk costs $O(s^2)$ by §5. In the region $|x+2|>2s$ expand to first order. The remainder is bounded by $C s^2|x+2|^{-4}$ and therefore integrates to $O(s^2\log(1/s))$. The omitted parts of the constant and linear integrals cost $O(s^2)$. Symmetry gives the linear term $2 D_0\Re(c+2)$, proving (16).

For comparison, approach the tip from the negative real exterior ray. Here the next term follows directly from (2). For $e>0$,
$$
   X(-2-e)=X_0-2D_0 e+\left(\frac{2a}{9\log4}+o(1)\right)
                                       e^2\log(1/e).                \tag{18}
$$
Indeed with $r=|x+2|$, $p=\Re(x+2)\ge0$, the disk $r\le 2e$ costs $O(e^2)$ for the kernel and its constant and linear approximants. Elsewhere the quadratic term is $e^2(4p^2/r^2-1)r^{-4}$ and the remainder $O(e^3r^{-5})$ integrates to $O(e^2)$. Since $p/r\to1$ uniformly near the tip by [Extremum (8)](Extremum.md#3-a-parabolic-envelope-for-nearby-competitors), the logarithmic coefficient is three times that in (2). The resulting recovery of $a$ uses an asymptotic coefficient of the potential itself.
