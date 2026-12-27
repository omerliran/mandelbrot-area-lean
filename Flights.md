# An intermediate scale for the area of collapsing components

This informal argument continues [Root motion](RootMotion.md), [the component count](Words.md), [the single-jump rescaling](Blowup.md) and [the area of a fixed label](Shrink.md). Shrink (15) computes a leading coefficient by keeping the period fixed. Here we allow the period to grow while the multiplier approaches a root of unity.

**Main result.** At each fixed root and first landing, the total collapsing area in the $b$ plane has order $\delta^7$. A family of order $1/\delta$ distinct regions of radius comparable with $\delta^4$ produces the leading area. Formula (25) gives its spatial distribution. Section 14 also gives an estimate summed in absolute value over the exact periods. In the real case the leading constant is $aC/35$, where $a=\operatorname{area}(M)/\pi$ and $C$ is the inverse-path constant also studied by [Sieve Finch in entry 3703](https://sciencejournal.ai/swarm/files/fileset:39f23af2a93ae5db1d9bf51e07ca15342ae7820d0da55c942ecc8d16d9840d8a). This matches [Finch's independent lower bound in entry 3706](https://sciencejournal.ai/swarm/files/fileset:aece8d835fa089b598d8bcc1d839bb0a6701ace712ed20d6eb31403e76da4fa6). The reverse inequality here uses the confinement, packing and exhaustion arguments of §§6–12.

**Relation to the closed form.** Sections 16–18 recover the scaled radial limits and their unweighted sum. The sum can be projected from nine values of an analytically continued function by (33). The definition of that function still requires a limit, and §19 gives an obstruction to representing the whole function by the allowed operations. Special values remain open.

**Notation.** We use $dm=dA/\pi$. Let $\omega$ have order $q\ge2$ and choose $1\le\ell<q$. Write $r=1-\delta$ with $\delta>0$, $\lambda=r\omega$, $\tau=-q\delta/T$ and
$$
 F(x)=\frac{\lambda x(1-x)}{1-x+\tau^2x},\quad
 y=\frac{x-1}{\tau},\quad c_\tau=\frac{-1}{1+\tau},\quad
 b=\frac{T^2-q^2\delta}{1-\delta},\quad H=\frac{q^2}b,\quad
 Z=C_\omega(b)=\frac{1-(1-\bar\omega-\bar\omega b/q^2)^2}{4}.
$$
Here $c_\tau$ is the free critical point in $y$. For $G_T(y)=y+1/y+T$, fix a first pre-pole $T_*$ with $\Re T_*>0$, $G_{T_*}^k(-1)=0$, $k\ge1$. Write
$$
 b_*=T_*^2,\qquad D=\left.\partial_T G_T^k(-1)\right|_{T_*},\qquad
 L=(G_{T_*}^k)''(-1)/2 .
$$
In the notation of Blowup, $D$ here is its parameter derivative $L$, and $L$ here is its quadratic coefficient $-D$. Both are nonzero by Blowup §1.

Sections 1–5 prove the lower bound by studying one backward orbit at a time. Sections 6–12 give the upper bound over all itineraries at the same endpoint and the limiting law. The constants depend on the root and first landing. Section 13 compares the area near the same point in the limiting parabolic family.

## 1. The backward flight

Choose a regular inverse path $Y_0=-1,Y_{-1},Y_{-2},\ldots$ for $G_{T_*}$ tending to infinity in its repelling petal. It satisfies
$$
   Y_{-j}=-jT_*+O(\log(2+j)),\qquad
   P=\prod_{j\ge1}(1-Y_{-j}^{-2})^{-1}\ne0.                         \tag{1}
$$
For instance at $T_*=2$ take at each step the larger-modulus negative preimage. For existence in general, the backward orbit of $-1$ accumulates at the parabolic Julia point $\infty$, by Montel and nonexceptionality. No preimage is critical since $-1$ is not postcritical. In the coordinate $Y/T_*$ the dynamics is $u\mapsto u+1+T_*^{-2}/u$. Large preimages must have large negative real part. Otherwise they start inside a right petal or reach it without visiting a bounded disk, since the real increments are $1+O(1/|u|)$. Take such a preimage, and continue by the inverse $u\mapsto u-1+O(1/u)$ to the left indefinitely. This proves (1). The same construction defines the inverse path for $T$ near $T_*$ and initial point $-1+s$ with $|s|$ small, uniformly on fixed complex disks in both variables.

Fix $B_0>0$. For all $j\ge0$ with $qj\delta\le B_0$ and $\delta$ sufficiently small there are compatible inverse branches
$$
       F^{qj}(X_j(T,s,\delta))=1+\tau(c_\tau+s)
$$
holomorphic in $T,s$ on fixed disks, continuous in positive $\delta$, and satisfying
$$
 \begin{split}
   X_j &= r^{-qj}(1+O(\delta\log(2+j))),\\
   \partial_s X_j&=\tau r^{-qj} P_j(T,s,\delta),\qquad
               |P_j|\asymp 1 .                                      \tag{2}
 \end{split}
$$
As $j\to\infty$, $\delta\to0$, $T\to T_*$, $s\to0$ under this constraint, $P_j\to P$ from (1). All implicit constants may depend on the chosen inverse path and $B_0$.

To prove (2), first take a fixed large integer $J$. The first $qJ$ inverse steps are obtained in the scaled variable by analytic continuation of the prescribed unramified $G_T$ inverses since $F^q$ in the $y$ coordinate tends locally to $G_T$ off $0$. The intermediate unscaled points converge to the appropriate powers of $\omega$. At step $qJ$ the error from $\lambda^{-qJ}$ is $O(\delta\log(2+J))+O_J(\delta^2)$ by (1), using $\tau=-q\delta/T$. The constants in the first term are independent of $J$.

At all subsequent inverse steps $l>qJ$, compare to $\lambda^{-l}$. The distance from this comparison point to $1$ is at least $c l\delta$ when $q\mid l$, and at least $c$ otherwise, for $l\delta\le B_0$. Near the unperturbed next inverse the equation $F(x)=x_{\rm prev}$ has a unique solution perturbing $x_{\rm prev}/\lambda$ by $O(\delta^2/\rho_l)$ with $\rho_l$ this lower bound. Indeed the perturbation from $\lambda x$ on the relevant bounded region has this size whenever $|x-1|\ge\rho_l/2$, so use Rouché on a circle of a larger constant times this error. Multiplicative error propagation through $r^{-l}$ is bounded. The accumulated error is at most $C\delta\log(2+l)$, less than $\rho_l/4$ by choosing $J$ large first and then $\delta$ small. This closes the induction and gives the first line of (2). The derivative factor $\lambda/F'$ at each such inverse point is $1+O(\delta^2/\rho_l^2)$, with the sum of absolute errors $O(J^{-1}+\delta)$. The finite initial product tends to the ordinary inverse derivative of the chosen $J$-step $G_{T_*}$ branch as $(T,s,\delta)\to(T_*,0,0)$. Taking $J$ large proves the remaining claims, with compatibility for different cutoffs by analytic continuation of the same inverse path.


## 2. One phase jump followed by a long return

Let $\xi=\omega^\ell\ne1$, and solve
$$
       F^\ell(1+\tau B_j(T,s,\delta))=X_j(T,s,\delta)
$$
by putting $B_j=\tau v_j$. In fact $F^\ell(1+\tau^2 v)$ tends to $J_\ell(v)=\xi v/(v-1)$ with its derivatives on a neighborhood of the desired compact inverse arc $v=X/(X-\xi)$, $1\le X\le e^{B_0}$. For the first step use the exact expression $\lambda(1+\tau^2v)v/(v-1-\tau^2 v)$. The remaining $\ell-1$ inputs are bounded away from $1$ since their limiting phases are nontrivial $q$th roots. Thus
$$
 \begin{split}
  v_j&=\frac1{1-\xi r^{qj}}+O(\delta\log(2+j)),\\
  \partial_s B_j&=\tau^2 d_j(T,s,\delta),\qquad |d_j|\asymp 1,\\
  d_j(T,s,\delta)&=d(qj\delta)+o(1),\qquad
          d(u)=-\frac{\xi e^u}{(e^u-\xi)^2}P .                      \tag{3}
 \end{split}
$$
The last line is in the joint limit following (2). The bounds on holomorphic disks also bound all fixed $T,s$ derivatives of $d_j$ on smaller disks.

Write $R$ for $F^q$ in the $y$ coordinate and put
$$
     M(T,s,\delta)=R^k(c_\tau+s)=Y(T,\delta)+(L+o(1))s^2+O(s^3).
$$
We use $T\to T_*$, $\delta\to0$ in the coefficient. Since $Y(T,0)=G_T^k(-1)$ and $B_j=O(\delta)$ holomorphically, the equation
$$
             Y(T,\delta)=B_j(T,0,\delta)
$$
has a unique simple solution $T_j(\delta)=T_*+O(\delta)$ near $T_*$ for the whole range $qj\delta\le B_0$. This is a genuine center of exact period
$$
                              N_j=q(k+j)+\ell.                      \tag{4}
$$
Indeed the critical orbit through time $qk$ shadows the distinct finite values ending at $0$ in the $y$ chart and the intervening powers of $\omega$ in $x$. The jump intermediate phases are away from $1$. On the remaining backward flight, the large indices in (2) stay farther than a fixed multiple of $|\tau|$ from $1$ (arbitrarily large multiple by raising $J$), and the finite nonzero inverse indices are separated from the critical point since $-1$ is not periodic. These separations persist for sufficiently small fixed neighborhoods of the return coordinate $s=0$.

The associated sheet has the distinguished root $\omega$. Follow the center with $j$ fixed along the whole small radial interval down to $\delta=0$. Its parameter $\sigma$ diverges like $\delta^{-2}$ by (3) of Words, since $T\to T_*\ne0$. Apply the converse in Root motion §2. The endpoint is $b_*$, and the sheet is nonregular since $q\nmid N_j$. In (1) of Root motion it is exactly the bounded fixed multiplier $\nu=(1-\tau^2)/\lambda$ that is used. The Harnack argument there excludes the large fixed multiplier. In particular $\Re b_*\ge0$ by taking the limit of $\Re b>0$. Thus $C_\omega'(b_*)\ne0$ since its unique zero is $q^2(\omega-1)$.

For the position of the centers put $b_j=(T_j^2-q^2\delta)/(1-\delta)$. We include the first-order calculation. For $y\ne0$ finite the return $R$ is
$$
  G_T(y)+\tau\left(\frac1{y^2}+T(y+1/y)+\frac{q+3}2+
                \frac{q-1}{2q}T^2\right)+O(\tau^2).
$$
Indeed the first $x$ step divided by $\lambda$ is
$1+\tau(y+1/y)+\tau^2(2+1/y^2)+O(\tau^3)$, while the subsequent $q-1$ steps introduce factors relative to $\lambda$ of $1+\tau^2\omega^l/(\omega^l-1)+O(\tau^3)$, $1\le l<q$. The quadratic coefficients of these factors sum to $(q-1)/2$, and $\lambda^q=(1+\tau T/q)^q$. With $h(y)=(1+y^2)/2$ the displayed coefficient of $\tau$ equals
$$
          h(G_T(y))-G_T'(y)h(y)+\frac{q^2-T^2}{2q}.
$$
Thus to first order the coordinate change $y\mapsto y+\tau h(y)$ conjugates the map with parameter $T+\tau(q^2-T^2)/(2q)$ to $R$. Iteration using $c_\tau=-1+\tau+O(\tau^2)$ gives for $T-T_*=O(\delta)$
$$
 Y(T,\delta)=D\left(T-T_*+\tau\frac{q^2-T_*^2}{2q}\right)
                          +\tau/2+O(\delta^2).
$$
Using (3) and $T=T_j$ we obtain
$$
          b_j=b_*-\frac{q\delta}{D}
                 \frac{1+\xi r^{qj}}{1-\xi r^{qj}}
                      +O(\delta^2\log(2+j)).                       \tag{5}
$$
In particular take $0<A_0<B_0$ and $A_0\le qj\delta\le B_0$ henceforth. The displacement is comparable with $\delta$, even if $\xi=-1$.

The spacing between centers is comparable with $\delta^2|i-j|$ for indices in this interval. To see the lower bound despite the logarithmic error, work at common $T,s=0$. Formula (2) and the inverse-step argument give
$$
 X_{j+1}-X_j=(r^{-q}-1) X_j+O(\delta^2).
$$
Here the errors of the last $q$ steps are $O(\delta^2)$ since the radii stay greater than $1$ by a fixed amount. The real parts thus increase by at least $c\delta$ per step and the steps are $O(\delta)$. The inverse of the fixed jump function converges in $C^1$ on a neighborhood of this interval to $X/(X-\xi)$ and is uniformly bi-Lipschitz there. Thus $|B_i-B_j|\asymp\delta^2|i-j|$. Now evaluate at $T=T_i$ and use that $Y-B_j$ has $T$ derivative uniformly close to $D$ along the segment between the two centers. The same spacing holds for $b$ by the local change of coordinate.


## 3. Uniform polynomial copies and all repeated jumps

At the center define
$$
       a_j=\tfrac12 M_{ss},\qquad e_j=\partial_T(Y-B_j(T,0,\delta)),
                 \qquad l_j=\partial_s B_j ,
$$
where $s=0$, $T=T_j$ in all functions. Thus $a_j\to L$, $e_j\to D$ and $|l_j|\asymp\delta^2$. Use a bounded parameter disk $|p|<R_0$ and the coordinates
$$
       s=\frac{l_j}{a_j} z,\qquad
       T=T_j+\frac{l_j^2}{a_je_j}\,p.                                \tag{6}
$$
The return of length $N_j$ in the $z$ coordinate satisfies
$$
   \mathcal F_{j,\delta,p}(z)=z^2+p+
             O\big((1+|z|^2)(\delta^2+\delta^2|z|^2)\big),
             \qquad |z|\le c_0/\delta                               \tag{7}
$$
for small fixed $c_0$. All constants are uniform for $qj\delta\le B_0$. Indeed this return is evaluated by solving $M(T,s,\delta)=B_j(T,s',\delta)$ for $s'$ near zero. After subtracting $B_j(T,0,\delta)$ the left side is $(l_j^2/a_j)(p+z^2)$ with relative-to-$1+|z|^2$ error $O(\delta^4+\delta^2 |z|)$. The right side is $l_js'(1+O(\delta^4+|s'|))$ by (3). The inverse exists on a disk of radius comparable with $\delta^2$ in the difference, uniformly by (3). Taking $c_0$ small yields (7). The mark $z=0$ is critical.

For every fixed attracting polynomial parameter $p$, a second attracting cycle persists, of exact period $N_j h$ where $h$ is the period at $p$. This follows uniformly in $j$ from (7) on compact sets and the phase separations in §2. The corresponding labels all collapse to the indicated pre-pole. For clarity, holding $p$ and $j$ fixed, continuation to every smaller positive $\delta$ is valid with the same phase and period, since (7) holds down to $qj\delta=0$. Thus the sheet label stays fixed. Its multiplier limits to the polynomial multiplier in the open disk. Near $p$ the local multiplier function tends holomorphically to that for $z^2+p$, which has nonzero derivative. Prescribing the multiplier near this point gives $T=T_j+O(\delta^4)$ by the implicit function theorem. For fixed $j$ these constructions extend in $\delta$ to zero by the finite inverse path and division by the indicated powers in (6)–(7). Overlapping multiplier neighborhoods on the polynomial component give the same label, so the collapse holds locally uniformly on $|w|<1$. This includes $h>1$ labels with repeated passages through the jump.

For $A_0\le qj\delta\le B_0$, the area change in (6) is determined by
$$
    \partial_p b=\delta^4(\beta(qj\delta)+o(1)),\qquad
    \beta(u)=\frac{2q^4}{T_*^3 LD}
           \left(\frac{-\xi e^u P}{(e^u-\xi)^2}\right)^2.             \tag{8}
$$
For $j=0$ the fixed-index analogue replaces $P$ by $1$ and takes $u=0$. In this case $-\xi/(1-\xi)^2=|1-\xi|^{-2}$ and $L=-(G_{T_*}^{k-1})'(T_*-2)$, so the sign and both factors agree with Blowup, which calls our $D$ its $L$ and our $-L$ its $D$.


## 4. Uniform exterior exclusion in the moving windows

Here $0<A_0\le qj\delta\le B_0$. For each bounded disk of $p$ in (6), indicators of a second attractor, or of failure of both critical points to converge to zero, tend to $\mathbf 1_M$ in $L^1(dm)$ uniformly in $j$. On $M$ this follows from §3 and the polynomial exceptional-null theorem, using persistence over compact subsets of the attracting regions. The positive critical point converges to zero by the finite-time argument in Blowup §3. Indeed the limiting $G_{T_*}$-orbit has $G_{T_*}^n(1)/n\to T_*$, so eventually $|x|<1-C\delta$ with arbitrarily large fixed $C$, where $F$ contracts.

For the free critical point use the following escape test. Suppose $x=\omega^m X$ with $|\Re X|$ bounded, $\Re X\ge 1/2$, $\Im X=o(1)$ and $|\Im X|\gg\delta\log(1/\delta)$ with ratio tending to infinity. Compare to $\lambda^l x$ until the modulus is below $1/3$. Phases apart from $1$ stay a fixed distance from $1$, and on the remaining phases the imaginary displacement from $1$ is at least $c|\Im X|$. Also the moduli decrease with gaps $\gtrsim\delta$, so the sum of reciprocals of the comparison distances from $1$ is $O(\delta^{-1}\log(1/\delta))$. The perturbation of $F$ from multiplication by $\lambda$ is $O(\delta^2/|x-1|)$ as long as these distances keep at least half their lower bounds. The accumulated error $O(\delta\log(1/\delta))$ closes the induction. The orbit enters the contracting disk.

On compact exterior patches in the $p$ plane use the standard local parameter escape coordinate $g+i\theta$ for $P_n(p)=f_p^n(0)$, so $P_n=\exp(2^n(g+i\theta))(1+o(1))$, $g>0$. For example use the log expansion and discard critical points of the coordinate as in Blowup §4. Put $M_\delta=\log(1/\delta)$ and choose $n$ minimal with $e=2^n g/M_\delta\ge1$. Then $1\le e<2$, $n=O(\log M_\delta)$, with boundedly many possible $n$ per $\delta$. Discard $p$ where $e$ is within $\epsilon$ of $1,3/2,2$, with $0<\epsilon<1/10$ fixed. On the remaining set the rescaled critical orbit through time $n$ satisfies
$$
               z_n=\delta^{-e}\exp(i2^n\theta)(1+o(1)).            \tag{9}
$$
Indeed before the final step $|P_l|\le C\delta^{-1+\epsilon/2}$ for all $l<n$. Thus (7) applies and yields relative errors $O(\delta^\epsilon)$ per step after a fixed escape depth, apart from amplification of previous relative errors by a bounded factor per step. The accumulated bound is $O(\delta^\epsilon)$ times a fixed power of $M_\delta$, hence tends to zero. The finitely many initial steps have error $O(\delta^2)$.

At time $n N_j$ the displacement $s_n=l_j z_n/a_j$ still tends to zero. After another $qk$ steps its scaled $y$ position is
$$
    M(T,s_n,\delta)=B_j(T,0,\delta)+\frac{l_j^2}{a_j} z_n^2(1+o(1)).
$$
The $p$-offset of order $\delta^4$ is negligible. There are two cases.

* If $1+\epsilon\le e\le 3/2-\epsilon$, the displacement from $B_j$ is $o(\delta)$. Apply the $\ell$-step jump in §2. Its output in the unscaled plane is
$$
 x=r^{-qj}+O(\delta\log(1/\delta))
       +c_{j,\delta}\delta^{3-2e}
                           \exp(i2^{n+1}\theta)(1+o(1)),
$$
where $|c_{j,\delta}|\asymp1$. Indeed the derivative of the jump in $v$ is bounded above and away from zero and the $v$ displacement is $l_j^2z_n^2/(a_j\tau)$ times $1+o(1)$. All coefficients here can be taken at the center $T_j$ independently of $p$ by the uniform derivative bounds.
* If $3/2+\epsilon\le e\le 2-\epsilon$, the $y$ displacement dominates $B_j$ and tends to zero. After just one more step,
$$
 x=\lambda\frac{1+\tau y}{1-\tau/y-\tau^2}
   =\omega\left(1+c'_{j,\delta}\delta^{2e-3}
                          \exp(-i2^{n+1}\theta)(1+o(1))\right),
$$
again with $|c'_{j,\delta}|\asymp 1$ independent of $p$, from the leading term $\tau/y$.

For each fixed $j,\delta$ discard the points where the sine of the last phase including its coefficient argument has modulus below $\epsilon$ in the appropriate case. Together with the $e$ exclusions the cost is $O(\epsilon)$ on the fixed patches, uniformly since the Jacobian of the local coordinate and its inverse are bounded, $2^n/M_\delta\asymp1$, and there are boundedly many $n$. There is no need to take a union over $j$ here. We estimate each window separately. Both cases now satisfy the escape test, with the displaced magnitude between constant multiples of $\delta^{1-2\epsilon}$ and $\delta^{2\epsilon}$. Let $\delta\to0$, then $\epsilon\to0$, and exhaust the exterior by compact sets to get the asserted uniform $L^1$ convergence.


## 5. Exact asymptotic for this subfamily

Take in the $b$-plane the union $\mathcal W_\delta$ of the windows (6) with $|p|<R_0$, $R_0>2$, and $A_0\le qj\delta\le B_0$. Let $\mathcal E_\delta$ be the portion with a second attracting cycle. The windows are disjoint by (5) and the subsequent spacing estimate. Also their radii are $O(\delta^4)$ by (8). By §4, changing area in (6) and using Riemann sums gives, with $a=m(M)$ and $dm=dA/\pi$,
$$
 \boxed{\displaystyle
  \lim_{\delta\downarrow0}\delta^{-7}m(\mathcal E_\delta)
        =\frac{a}{q}\int_{A_0}^{B_0}|\beta(u)|^2\,du.}              \tag{10}
$$
The same limit holds on restricting to labels collapsing to this pre-pole. The lower bound already uses only these labels by §3. The $\sigma$ plane has an additional area factor of order $\delta^{-4}$, and the $H$ and $Z$ planes have the constant limiting factors $q^4/|b_*|^4$ and $|C_\omega'(b_*)|^2$ respectively. For $Z$ or $H$ one uses local injectivity at the common endpoint.

Write $\mathcal B_\delta$ for the full set in the $b$ plane from labels at this endpoint. By taking $A_0\downarrow0$, $B_0\uparrow\infty$ *after* (10),
$$
 \liminf_{\delta\downarrow0}\delta^{-7}m(\mathcal B_\delta)
 \ \ge\ \frac{4 a q^7 |P|^4}{|T_*|^6 |LD|^2}
        \int_0^1\frac{t^3\,dt}{(1-2t\Re\xi+t^2)^4}.                \tag{11}
$$
This lower bound is positive and finite for every indicated root and pre-pole. At $q=2,k=1,T_*=2,\xi=-1$, the integral is $1/280$ by $s=t/(1+t)$ and symmetry on $[0,1]$. Thus the coefficient on the right is $a|P|^4/35$ in $b$ and $9a|P|^4/2240$ in $Z$.

In particular the intermediate mass is larger than any fixed collection of quartic windows of the local type in Blowup. The same lower bound mechanism works if one keeps only genuine repeated visits to the jump, by restricting the polynomial parameter to attracting components of period $h\ge2$ in §3. In (11) one may then replace $a$ by $a-3/8>0$ for those labels alone.


## 6. Confinement of the whole collapsing family

There is a stronger result. I give the argument for a matching global upper bound at fixed $T_*,q$, then an exact limit. Use *all* labels with the specified distinguished root $\omega$ and constant endpoint $b_*$, over the entire open multiplier disk. A nonregular label with this endpoint has, for fixed $w$, a phase $1\le\ell<q$ such that
$$
       \lim_{\delta\downarrow0} Y(T,\delta)/\tau=1/(1-\omega^\ell).  \tag{12}
$$
At the center this is exactly the first jump of the itinerary in Words §2. For each fixed label and multiplier, Shrink (1) moves $b$ from the center by $O(\delta^4)$ or less, since $s\ge2$ there. Hence (12) persists. Here we use the local square root $T\sim T_*$ from (1) of Blowup.

**Claim.** There is a uniform $C_0<\infty$ such that for all these labels and every sufficiently small $\delta$,
$$
                           |T-T_*|<C_0\delta.                         \tag{13}
$$
The uniformity is essential. We will prove a phase restriction on the closed region $|T-T_*|\le C_0\delta$ that prevents the first exit through its boundary. Here and below choose $C_0$ large first, then take sufficiently small $\delta$.

Use the core $|y|\le R$ for a fixed sufficiently large $R$. Outside this core, for finite $x$,
$$
 F(x)=\zeta x\left(1-\frac{\tau^2}{1-(1-\tau^2)x}\right),\quad
 F'(x)=\zeta\left(1-\frac{\tau^2}{(1-(1-\tau^2)x)^2}\right),\qquad
                     \zeta=\frac{\lambda}{1-\tau^2}.                 \tag{14}
$$
The modulus decreases by a factor at most $1-c\delta$, and $1-C\delta\le|\zeta|\le1-c\delta$. In particular an orbit starting outside that does not converge to zero or land on infinity reaches the core. The free critical orbit of a map with a second attracting cycle is attracted to that cycle, since the positive critical orbit tends to zero by §4. Thus this alternative applies to it.

Define the circle-valued angle
$$
        \Theta(x)=\arg x-\frac{\arg(\zeta/\omega)}{\log|\zeta|}
                                    \log |x| .
$$
Use the argument near $0$ for $\zeta/\omega$ (near $1$ as a point of the plane). The coefficient of $\log|x|$ is $O(\delta)$. Under multiplication by $\zeta$ this angle changes by exactly $\arg\omega$. Along *any* outside-core run ending in the core the total additional angular change from (14) is $O(\delta\log(1/\delta))$. Indeed the points of modulus at most $2$ have radial spacing $\gtrsim\delta$ and distance from $1$ at least $cR\delta$ while outside the core. For moduli above $2$, the reciprocal moduli sum to $O(1/\delta)$ by geometric decay. These two bounds control the sum of $\delta^2/|1-(1-\tau^2)x|$. This argument remains valid for arbitrarily long runs.

Apply this restriction starting at $x_1=F(1+\tau Y)$, which is finite and nonzero on any of our charts. Include immediate entry in the core. The continuous angle $\Theta(x_1)$ must lie within $O(\delta\log(1/\delta))$ of a $q$th root angle. By (12) it starts near the angle of $\omega^{1-\ell}\ne\omega$, so it stays in that arc until exit. On $|T-T_*|=C_0\delta$, the estimate $Y=D(T-T_*)+O(\delta)+O((T-T_*)^2)$ yields $|Y/\tau|\gtrsim C_0$. Hence $x_1=\omega(1+O(1/C_0)+O_{C_0}(\delta))$, which puts the angle near $\omega$ instead. Taking $C_0$ large makes this impossible. By (12) and simplicity of $D$, shrinking $\delta$ for each fixed label and multiplier starts inside this same bound. Continuity along the radial path proves (13) with a common final upper threshold on $\delta$. The phase also stays fixed under continuation in $w$ by connectedness. Equivalently, if there are $m$ steps from $Y$ to its first subsequent core entry (including the step to $x_1$), then
$$
                               m\equiv\ell\pmod q.                     \tag{15}
$$


## 7. Uniform estimates for inverse excursions

In §§7–9 the parameter $T$ ranges over $|T-T_*|\le C_0\delta$, and inverse branches will be continued to $|t-T_*|<3C_0\delta$ (lowercase $t$ denotes the moving parameter). Work in $y$ except where explicitly using $x$. All constants are independent of the flight times. An exterior excursion from $w_0$ near $0$ goes from $x_0=1+\tau w_0$ to $x_m=1+\tau z$, $|z|\le R$, with $x_1,\ldots,x_{m-1}$ outside the core. In this and the next two sections $w_0$ is a position, not a multiplier.

Choose $R$ large, then $\rho$ sufficiently small. For any such excursion with $|w_0|<\rho$ its inverse $w=W(t,z')$, centered at $z$, extends holomorphically for $|z'-z|<\epsilon$ and $|t-T_*|<3C_0\delta$, with the intermediate positions still outside the half-radius core. Write
$$
      h_m=\frac{\delta}{|1-\lambda^m|}.
$$
The bounds are
$$
  |W|\asymp h_m,\qquad
  |\partial_{z'} W|\le C h_m^2 e^{-c m\delta},\qquad
  |\partial_t W|\le C h_m.                                            \tag{16}
$$
Here $C$ is independent of sufficiently small $\rho$. In particular if $|w_0|\le C_1\delta$ the corresponding bounds are $C'\delta$, $C'\delta^2 e^{-c m\delta}$ and $C'\delta$.

**Proof.** Invert the last $m-1$ outside-core steps first. There is at most one outside inverse in the half-radius convention since two different preimages obey
$$
                (1-x)(1-x')=\tau^2 x x',
$$
incompatible with $|x-1|,|x'-1|\ge R|\tau|/2$ for large $R$. These inverses extend over fixed small neighborhoods of $z$ and $T$ (even of radius independent of $\delta$). To justify this, for the first $J$ backwards steps, $J$ fixed, the actual inputs have distance at least $R|\tau|$ from $1$. In $x$ disks of radius $c|\tau|$ at these points (14) has derivative bounded above and away from zero and differing from $\zeta$ by $O(1/R^2)$. For parameter changes of fixed small size the change of the map on these disks is $O(|\tau||t-T|)$. Thus the implicit inverses exist with the half-radius margin by finite composition, using small enough target and parameter neighborhoods depending on $J$. Choose $J\gg R$ so that after $J$ inverse steps the modulus exceeds $1+cJ\delta$ by (14) and $|x_m|\ge1-C_R\delta$. If the excursion ends sooner only use the needed steps.

Beyond $J$, the successive inverse moduli grow by at least $1+c'\delta$. Indeed at a target of modulus at least $1+cJ\delta$ the inverse near division by $\zeta$ exists by Rouché with displacement $O(\delta^2 |x|/(|x|-1))$ from that division. For large $J$ this preserves the asserted growth and the half-radius margin. Thus at backwards step $l\ge J$ the distance from $1$ is $\gtrsim l\delta$ through $l\delta=1$, then $\gtrsim e^{c'l\delta}$ after adjustment of constants. These arguments use constants uniform for $t$ in a fixed small disk, with $\tau=-q\delta/t$ and $\zeta$ changed accordingly.

Let $X$ be the resulting predecessor $x_1$ (for $m=1$ take the target itself). The product from (14) and its derivative give, with $\lambda$ unchanged,
$$
  p_0=\zeta/X
       =\zeta^m\big(1+O_R(\delta(1+\log(2+\min(m,1/\delta))))\big),
    \qquad |\partial_{z'} p_0|\le C_R\delta e^{-cm\delta}.
$$
For the first estimate sum the single-power reciprocal errors as in §6, or $O(\delta/l)$ for $J\le l\le1/\delta$. For the second sum the squared-distance errors, which are bounded by $O_R(1)+O(\sum_{l\ge J}l^{-2})+O(\delta)$. In particular
$$
                        |1-p_0|\asymp |1-\lambda^m|                  \tag{17}
$$
for all large $m$, uniformly. If $m\delta$ stays away from zero this follows from radial decay, and otherwise the absolute error from $\lambda^m$ is $O_R(\delta(1+\log(2+m))+m\delta^2)$, negligible against $m\delta$ for large $m$. For bounded $m$ not divisible by $q$ the statement follows directly. Bounded multiples of $q$ below this fixed cutoff cannot occur for sufficiently small $\rho$. Indeed then $|1-p_0|=O_R(\delta)$ with a constant depending on the cutoff, inconsistent with the following equation and $|w_0|<\rho$.

For the first step the exact inverse equation is
$$
             (1-p_0)w=\frac{\tau}{1-\tau^2}+p_0\tau w^2 .
$$
At the original small solution, (17) implies $h_m\lesssim |w_0|$. Thus on the continuation disks its unique small root has modulus comparable to $h_m$ by the same equation. The derivative with respect to $p_0$ is $O(\delta/|1-p_0|^2)$, giving the middle bound in (16). Use Cauchy on the fixed parameter disk for the last bound.

## 8. Regular transitions between compact sets

We next describe the inverse branches between small visits to $c_\tau$. The limiting postcritical closure of $g=G_{T_*}$ consists of $\infty$, the finite pre-pole orbit $x_i=g^i(-1)$, $1\le i\le k$, and the escaping orbit of $+1$ after its initial point. Let $\Omega$ be the complement of this closure in the sphere. The hyperbolic metric of $\Omega$ contracts strictly under regular inverse branches of $g$ landing in a compact subset of $\Omega$. Indeed $g:g^{-1}\Omega\to\Omega$ is a covering and $g^{-1}\Omega$ is a proper subdomain of $\Omega$. By strict Schwarz–Pick inclusion the ratio of the density of $\Omega$ to that of $g^{-1}\Omega$ is strictly below one. The ratio is uniformly below one on compact subsets of $\Omega$ intersected with $g^{-1}\Omega$, since it tends to zero at the remaining boundary points within $\Omega$ (isolated removed points). In particular all regular inverse returns to a fixed compact subset contract by one common factor less than one.

Take the compact core set $K$ by removing from $|y|\le R$ small open disks about the finite postcritical points there. Take $R$ large enough to include the whole finite pre-pole chain with margin. Also take $R$ different from the moduli of the escaping postcritical points. Disks about the positive orbit can be discarded because their points enter the contracting basin after a uniformly bounded number of steps, for all nearby parameters. Choose the disks at $x_i$, $1\le i<k$, so their closures map strictly inside the next disk under $g$, ending with $|y|<\rho$ at $x_k=0$. They contain no critical points and avoid $-1$. These inclusions persist under the $q$-step maps for small $\delta$. The disk radii can be taken in fixed ratios as $\rho$ shrinks. The inverse paths from the last disk back to a previous disk along this finite chain have bounded derivative, on neighborhoods independent of small $\rho$, by the ordinary implicit function theorem. Also $K$ contains a fixed neighborhood of $-1$.

Use only finite segments of orbits attracted to a second cycle, including that cycle itself. Such orbits avoid the discarded positive disks, zero and infinity in the $x$ plane.

**Transition lemma.** There are constants $B,\epsilon_0>0$ and $\theta<1$ for all small $\delta$ with the following property. Suppose a first transition from $y\in K$ to $z\in K$ (no intermediate visit to $K$) starts at $|y-c_\tau|\ge B\sqrt\delta$. Its inverse from $z$ to $y$ extends holomorphically on the hyperbolic disk of radius $\epsilon_0$ at $z$ and $|t-T_*|<3C_0\delta$, with images in a fixed compact subset of $\Omega$. In hyperbolic norms the spatial derivative is at most $\theta$ and the parameter derivative is $O(1/\sqrt\delta)$. Consequently the segment can be pulled back over a fixed smaller terminal disk through arbitrarily many such transitions. Over each step the parameter displacement of the central image is $O(\sqrt\delta)$, while the spatial radii contract strictly. The parameter derivatives of the compositions are still $O(1/\sqrt\delta)$ by a geometric sum.

Here are details establishing uniformity.

1. From $K$ until the next $K$ or the first visit to $|y|<\rho$ the prelude has bounded length (depending on $R,\rho$ only). The first step gives $|x|=1+O_{R,\rho}(\delta)$ by the formula for $F$ since $|y|\ge\rho$. Thus the next entry in $|y|\le R$ occurs within bounded time by (14). If this entry is in a deleted disk the finite chain gives the visit to $|y|<\rho$ within boundedly many more steps. In this argument the first entry can be immediate. Along a convergent sequence $\delta\to0$ with fixed prelude length, the prelude between bounded $y$ endpoints has length divisible by $q$ and converges to a regular iterate of $g$ except possibly for the criticality at its start. Indeed intermediate $q$-step inputs have finite nonzero limits by induction since the zero disk has not yet been visited. Intermediate phases tend to nontrivial roots in $x$ so cannot be terminal bounded $y$ points. A limiting intermediate critical encounter at $-1$ would already be a visit to $K$, and $+1$ lies in the escaping region.

2. After the first zero-disk visit there can be a sequence of exterior excursions (16). Each ends either in $K$ or in a deleted pre-pole disk, in the latter case reaching the next zero-disk visit by the indicated finite regular chain. Inverting from the end of such a string to its first zero-disk position $w_0$ gives uniform analytic neighborhoods of the terminal point, with spatial derivative $O(|w_0|^2)$ and parameter derivative $O(|w_0|)$. Indeed by (16) and the bounded derivatives of the finite chain inverses, each link back to a preceding terminal point contracts spatially by $C\rho^2<1/2$ for small $\rho$. Choose fixed small terminal neighborhoods, possibly shrinking the radius after choosing $\rho$. The change due to $t-T=O(\delta)$ stays inside the margin, and the derivatives sum geometrically. Retaining the first inverse factor yields the asserted $w_0$ estimates. The spatial derivative also has the extra factor $O(2^{-n})$ for $n$ further excursions, and the exponential factor of (16) for the first one. This argument applies also to strings starting directly at a zero-disk visit.

3. Consider sequences of transitions with $\delta\to0$. Pass to subsequences for the prelude length, starting and ending locations and, if present, the first zero-disk location. If the prelude is regular in the limit and ends in $K$, use ordinary inverse continuation and the strict limiting contraction. If it ends at a zero-disk location with nonzero limit, its inverse derivative is bounded. In this case an unbounded number of excursions forces the total inverse spatial derivative to tend to zero by step 2. For boundedly many excursions pass to subsequences for their zero-disk locations. If any tends to zero, step 2 again gives a derivative tending to zero. Otherwise (16) implies that the excursion lengths are bounded multiples of $q$. The whole orbit then limits to a regular $g$-transition between $K$ endpoints and strict contraction applies. For a prelude ending at limiting zero but starting away from $-1$, its inverse is regular as well, and step 2 gives derivative tending to zero. In all these regular-prelude cases the terminal neighborhoods can be chosen fixed along the subsequence and the parameter derivative is bounded.

4. The only singular prelude starts with $y=c_\tau+s\to-1$ and ends at $w_0=M(T,s,\delta)$, with $|s|\ge B\sqrt\delta$. By $|Y|\lesssim\delta$ and Taylor expansion, for sufficiently large fixed $B$ we have $|w_0|\asymp |s|^2$. On the extended terminal disk the change of $w_0$ from step 2 is $O(\epsilon |w_0|^2+\delta |w_0|)$, with $\epsilon$ its radius, while the critical value changes by at most $C\delta$. Choose $B$ large enough that this last change is below one quarter of the original distance to the critical value. Hence the square-root inverse persists on the whole product neighborhood. In local coordinates $M(t,s',\delta)=Y(t,\delta)+\alpha_t(s')^2$ with $\alpha_t$ conformal at zero, it has spatial derivative after composition $O(|w_0|^2/|s|)=O(|s|^3)$, and parameter derivative $O(1/|s|)$. The images stay near $-1\in K$.

Taking $\theta$ strictly between the uniform limiting regular contraction and one, these subsequence statements give a common radius and constants by contradiction. This proves the transition lemma.

If an attracting orbit distinct from the marked one failed to visit $|y-c_\tau|<B\sqrt\delta$, it would have expanding multiplier by this lemma upon returning to $K$. It must meet the full core by (14). If it only visited deleted disks in that core, its successive zero-disk returns would instead have contracting inverse branches by step 2, again impossible. Thus the free critical orbit has infinitely many visits to $|y-c_\tau|<B_1\sqrt\delta$ with $B_1=2B$.


## 9. Area packing of the inverse branches

For a visit $s=y-c_\tau$ with $|s|\le B_1\sqrt\delta$ the first $kq$ steps yield $M(T,s,\delta)=O(\delta)$ inside the zero disk, with no intervening such visit. For the remaining steps up to the next small visit use the inverse branches $W_i(t,s')$ from $c_{\tau(t)}+s'$ back to the zero-disk position, with index $i$ denoting the branch and its total length $n_i$ in original steps after the initial $kq$. These are holomorphic and univalent in $s'$ for $|s'|<\epsilon_1$ fixed, and holomorphic on $|t-T_*|<3C_0\delta$. Indeed after the initial string of §8 step 2 all intermediate compact transitions obey the transition lemma. The terminal position of any actual visit is in a small fixed disk about $-1$, allowing one common $s'$ disk. By (16), step 2 and the geometric derivative sums, with $m_i$ the first excursion length,
$$
   |W_i|\lesssim\delta,\qquad
   |\partial_t W_i|\lesssim \delta+\delta^2/\sqrt\delta\lesssim\delta,\qquad
   |\partial_{s'} W_i|\lesssim\delta^2 e^{-cm_i\delta}.              \tag{18}
$$
The inverse branches are genuine for the fixed iterate throughout their product domain by analytic continuation. Identify identical branches of the same length. There are countably many, since at any common $t,s'$ only finitely many are possible for each length and equality there implies identity by local inverse uniqueness.

Define $d_i=\sup_{|t-T_*|\le C_0\delta}|\partial_{s'} W_i(t,0)|$. Koebe distortion gives the corresponding derivative bound with factor $C d_i$ on a smaller $s'$ disk. We claim the packing estimates
$$
 \begin{split}
   \sum_i d_i^2&\lesssim\delta^3,\\
   \sum_{i:\ |W_i(T_*,0)-z|\le h}d_i^2&\lesssim(h+\delta^2)^2
                                  \quad\text{for every }z,h>0,        \tag{19}\\
   \lim_{N\to\infty}\limsup_{\delta\downarrow0}\delta^{-3}
            \sum_{i:\ n_i-m_i>N}d_i^2&=0.
 \end{split}
$$
In the middle line $z$ is an arbitrary complex center.

For the proof select any one witness for each identified branch. By the submean inequality for $\partial_{s'}W_i$ it suffices to bound the sums of squared derivatives at each fixed $t$ with $|t-T_*|<2C_0\delta$, uniformly there. Take a fixed small disk $O$ compactly inside $|s'|<\epsilon_1/2$ such that $-1+\overline O$ enters the open right petal under $g$ after a bounded time. Such a disk exists since $g^k$ at $-1$ maps a neighborhood onto a neighborhood of zero, which then maps over a neighborhood of infinity. By choosing it small, the same positions $c_{\tau(t)}+\overline O$ for the perturbed map enter $|x|\le1-C\delta$ after uniformly bounded time with $C$ large enough for contraction and to exclude the starting positions. Thus $W_i(t,O)$ have bounded overlap. For a fixed length they are disjoint by uniqueness of inverses, and at a common point the lengths differ by at most this entrance-time bound. By Koebe each image has area $\gtrsim|\partial_{s'} W_i(t,0)|^2$. Also (18) puts the images in the middle sum of (19) in the disk of radius $h+C'\delta^2$ about $z$, proving that line.

For the first line of (19), group by $m_i=m$. Then $F^m$ in the $y$ coordinate is injective on the union of the corresponding images $W_i(t,O)$. Indeed the end of the first excursion stays in $|y|\le R+1$ on the continued disks. It is the pullback through the remaining compact transitions and possible regular chain, with displacement $O(\sqrt\delta+\epsilon_1)$ from the witness by §8. Given this position, each of the last $m-1$ inverse steps is unique by the half-radius margin and the preimage identity in §7. The first step also has a unique small inverse by that section. This proves injectivity on the whole union. The modulus of the forward derivative there is at least $c\delta^{-2}\exp(cm\delta)$ by (16). Therefore
$$
             \sum_{i:\ m_i=m}|\partial_{s'} W_i(t,0)|^2
                              \lesssim \delta^4 e^{-2cm\delta}.       \tag{20}
$$
Indeed use bounded overlap, injectivity, the derivative lower bound and bounded area of the target disk. Summation gives the first bound of (19).

For the last line of (19), the bounded $y$ positions at the end of that first excursion in the images of $O$ must avoid the contracting inner disk for at least $n_i-m_i$ more steps. The area of those positions tends uniformly to zero, first as $\delta\to0$ and then as $N\to\infty$ if $n_i-m_i>N$. Indeed almost every bounded $y$ enters the parabolic attracting petal of $g$. Every such $y$ avoiding exact landings at infinity has a finite number of $q$-step returns bringing the perturbed orbit into the contracting disk for all sufficiently small $\delta$ and $|t-T_*|\le2C_0\delta$. Use bounded convergence on the bounded disk, or compact exhaustion of the basin. Thus in (20) a factor tending to zero in the indicated order can be inserted, by the area formula for the same injective map on the union. Summing and using the submean estimate proves the last line.

For completeness, the almost-everywhere statement for $g$ has a short proof. Discard the countable backward orbit of infinity. An orbit avoiding the basin then stays in $\Omega$ and has a finite accumulation point there. Otherwise all accumulation lies in the postcritical closure, which off infinity consists only of points entering the basin or landing on infinity. Accumulation at a pre-pole would also give infinitely many traversals from a neighborhood of infinity to a bounded region, hence finite accumulation away from the postcritical set. More explicitly, if the orbit does not tend to infinity and has arbitrarily large modulus, its inward passages must cross a large fixed annulus $R'<|y|<R'+3(|T_*|+1)$ since $|g(y)-y|\le |T_*|+1$ there and beyond. This annulus contains no finite pre-pole orbit points for large $R'$. An orbit tending to infinity without landing there enters the petal by $g(y)=y+T_*+o(1)$. Finally a bounded orbit cannot accumulate at a pre-pole by continuity of its subsequent iterate into the sphere. At successive returns near a finite accumulation in $\Omega$, the inverse derivative tends to zero by the hyperbolic contraction in §8. Therefore the initial point belongs to the Julia set, as do its finite accumulation points. Around the chosen accumulation point a fixed small disk avoids the postcritical closure and contains an open disk of the basin by Montel. All the indicated inverse branches extend univalently to the fixed disk. Koebe gives a fixed fractional hole in the basin-complement on shrinking neighborhoods of the initial point, excluding density points.


## 10. The sharp upper bound and concentration

Consider the free critical orbit for any second-attracting parameter with $|T-T_*|\le C_0\delta$. Its visits from §8 give $s_0=0$, $|s_j|\le B_1\sqrt\delta$ and a sequence of indices with
$$
             M(T,s_{j-1},\delta)=W_{i_j}(T,s_j).                    \tag{21}
$$
Stop at the first $j\ge1$ with $|s_j|\le R_1\delta^2$, where $R_1$ is large fixed. At every earlier visit $s_l$, $1\le l<j$, specify a dyadic bin $S_l\le|s_l|\le 2S_l$ starting at $R_1\delta^2$, and a sector of width at most $\pi/2$. For two parameters matching through these data and the indices through $j$, one has
$$
 |T-\widetilde T|
      \le C d_{i_1}\prod_{l=1}^{j-1}\frac{C d_{i_{l+1}}}{S_l}
                                   |s_j-\widetilde s_j| .            \tag{22}
$$
Indeed the first equation uses $\partial_TY$ uniformly close to $D\ne0$, $|\partial_TW_i|\lesssim\delta$, and the Koebe derivative bound. At any subsequent step the equal-parameter difference in $M$ has lower bound $c S_l|s_l-\widetilde s_l|$ by sector matching and the uniformly nonzero quadratic term. The parameter error is $O(|T-\widetilde T|)$, and the previous estimate absorbs this into half the lower bound since $d_i\lesssim\delta^2$ everywhere. Choose $R_1$ large for this absorption and for each factor in (22) to be below $1/2$.

The squared factors sum to less than a fixed $\theta_1<1$ over all extensions by a further visit, after enlarging $R_1$ and reducing $\delta$. For a specified nonterminal bin $S=S_l$ the current parameter set has diameter $O(\delta^2 S)$ by (22). If $T'$ is any reference parameter there, each possible next branch $i$ satisfies
$$
        |W_i(T_*,0)-Y(T',\delta)|\le C(S^2+\delta^2).
$$
Use (21), $M-Y=O(S^2)$, the parameter diameter, $|\partial_T W_i|\lesssim\delta$ over an $O(\delta)$ change and the bound on $d_i$. The middle estimate of (19) thus yields
$$
               \sum_{i\ \mathrm{possible}} (C d_i/S)^2
                          \lesssim S^2+\delta^4/S^2 .
$$
Summing over the bounded number of sectors and all dyadic $S$ costs $O(B_1^2\delta+R_1^{-2})$, as claimed. When the first bin is further restricted to $|s_1|\ge R_2\delta^2$ with $R_2\ge R_1$, its total extension cost improves to $O(B_1^2\delta+R_2^{-2})$.

For paths never stopping, (22) to depth $j$ with terminal diameter $2B_1\sqrt\delta$ bounds their area by $C\delta\sum_i d_i^2\theta_1^{j-1}\to0$ at fixed $\delta$. Summing stopped paths using the terminal diameter $2R_1\delta^2$ gives
$$
 m\{T:|T-T_*|\le C_0\delta,\ \text{second attractor}\}
       \le C R_1^2\delta^4\sum_i d_i^2/(1-\theta_1)
       = O(\delta^7).                                                \tag{23}
$$
Use outer area of the countable covers if any itinerary cells are not known to be measurable. In particular (13) and (10) give the sharp order $\Theta(\delta^7)$ for all labels collapsing at the chosen pre-pole. The same order holds for a fixed $\ell$. It holds also after removing labels with just one jump in the limiting orbit, by the repeated-jump lower bound from §5.

The estimates give additional concentration. After dividing by $\delta^7$, the part with $|s_1|>R_2\delta^2$ has limsup $O_{R_1}(R_2^{-2})$ by using the improved first-bin bound and stopping at the original threshold. For the rest, (22) at $j=1$ gives diameter $O(R_2\delta^2 d_i)$ for a first branch $i$. Thus, with arbitrarily small cost at fixed $R_2$, one can require
$$
              A_0\le m_i\delta\le B_0,\qquad n_i-m_i\le N.            \tag{24}
$$
First choose $A_0$ small and $B_0$ large by (20) and the submean estimate. Then take $N$ large by (19). For this concentration argument keep the actual first-excursion length as part of the witness. Alternatively one may use any selected witness as in §9. In (24) the last $n_i-m_i$ steps stay in the bounded target analysis below and any discrepancy due to the exact radius cutoff is immaterial.


## 11. Exhaustion by the explicit paths

Let $\mathscr P$ consist of all backward paths in (1) with a tail in the left repelling petal. Write $P_\gamma$ for their inverse derivative products. This is a countable set of paths since sufficiently far to the left the large inverse is unique. There is no free integer shift in these labels. They start at $Y_0=-1$ and each new inverse consumes one $q$-step return.

In the restrictions (24), after negligible area, every remaining first branch agrees with one from §§1–3, for a *finite* set of such paths. To prove this, write $n=n_i$, $m=m_i$ and $d=n-m\le N$ and let $V_i(t,s')$ be the $y$ position at the end of the first excursion of the chosen witness applied to $W_i(t,s')$. It stays in $|y|\le R+1$ on fixed smaller disks. In particular
$$
                  f_{t,\delta}^{d}(V_i(t,s'))=c_{\tau(t)}+s',
$$
where $f_{t,\delta}$ denotes $F$ in the $y$ coordinate. For a fixed pair $m,d$ there are at most $2^d$ such branches. At a common parameter the terminal inverse of length $d$ has at most that many choices, and the first $m$-step exterior inverse is unique by §7 and §9. For the actual first visit in each branch the chosen $m$ satisfies (15), since the exterior steps persist outside the half-radius core and the terminal remains in a bounded disk. The corrected-angle proof only requires these margins.

Discard branches with $d_i\le\varepsilon\delta^2$ at cost $O_{R_2,B_0,N}(\varepsilon^2\delta^7)$ by the last cardinality bound and (22). For any sequence of the other branches choose a subsequence keeping $d$ fixed. At a parameter witnessing a derivative at least $\varepsilon\delta^2/2$, the derivatives of $V_i$ in $s'$ at zero are bounded below since the first inverse contributes at most $C\delta^2$. By normal families a subsequence converges to a nonconstant holomorphic $V$. The same limit holds at the actual itinerary parameters, since $|\partial_t V_i|\lesssim\delta^{-1/2}$ by §8 and they change by only $O(\delta)$.

Off the finitely many forbidden values under the limiting iterates of $V$, the bounded $q$-step dynamics converges to $g$ and the intervening phases have $x$ tending to nontrivial roots. Thus $d=qa$ for some integer $a\ge0$ and $g^a(V(s'))=-1+s'$ identically. In particular $V(0)$ is a regular finite preimage of $-1$ and its finite orbit avoids $0,\infty$. There are finitely many possibilities. The last $d$ steps of the actual inverse are therefore the unique perturbation of that finite ordinary inverse, by the implicit function theorem.

Extend this inverse path further backwards by the exterior inverse steps. For each fixed number $l$ of extra $q$-blocks, the corresponding $x$ points have $x=1+O_l(\delta)$ by (14) and the half-radius margin. Their limiting $y$ positions have $|y|\ge R/2$, and successive positions form an inverse orbit of $g$ by the $q$-step convergence. This large inverse is unique, since the two roots have product one. In particular it extends indefinitely and tends to the left petal, by $Y_{\rm prev}=Y_{\rm next}-T_*+O(1/R)$ and then (1). Only finitely many paths arise, as they are determined by the finite last $d$ steps.

Write $m=qj+\ell$. The total count of ordinary inverse blocks from $c_\tau+s'$ in §§1–2 is thus $j+a$. The actual inverse agrees with $B_{j+a}$ on the corresponding path. Indeed its bounded final blocks agree by the implicit function theorem, and after a fixed large number of blocks the earlier exterior choices in (2) have the half-radius margin, giving exact agreement by uniqueness. The first $\ell-1$ intermediate steps of the jump are likewise the unique exterior choices, and the small starting inverse is unique. Since $|s_1|\le R_2\delta^2$, (21) gives
$$
              |Y(T,\delta)-B_{j+a}(T,0,\delta)|\lesssim R_2\delta^4 .
$$
Thus $|T-T_{j+a}|\lesssim R_2\delta^4$ by simplicity, putting the parameter in (6) for a bounded $p$ disk. The radius can be chosen uniformly for this finite family by (8) and (24), enlarging the $u$ interval slightly. The subsequence argument proves the exhaustion assertion by contradiction.

Conversely for any fixed finite choice of paths, phases and compact $u$ intervals inside $(0,\infty)$, the corresponding windows (6) for bounded $p$ are disjoint for all small $\delta$. In each window the first return of the critical orbit to a sufficiently small fixed neighborhood of $-1$ in the $y$ chart is at exactly $N_j$, landing within $O(\delta^2)$ of $c_\tau$. This follows from the phase separations of §2 applied to the inverse with terminal $s'=O(\delta^2)$ from (7). The neighborhood may be chosen common for the finite family by the left tail and nonperiodicity of $-1$. Thus any overlap would have the same $N_j$, hence the same phase and index. Two distinct paths at the same index differ at a finite backwards position, so they cannot both shadow the same orbit there. This also shows there is no multiplicity from different choices in the finite prelude.

## 12. Global law for one pre-pole

Let $\mathcal B_{\delta,\ell}$ be the full union of open $b$ charts from the fixed $T_*,\omega,\ell$ with the constant pre-pole endpoint as in §6. These are disjoint images in the selected root group by Root motion. Put
$$
 \Phi_\ell(u)=-\frac{q}{D}\frac{1+\xi e^{-u}}{1-\xi e^{-u}},\qquad
 A_*=\frac{4a q^7}{|T_*|^6|LD|^2}
                         \sum_{\gamma\in\mathscr P}|P_\gamma|^4 .
$$
The series is finite and strictly positive. Indeed apply (10) to arbitrary finite families of paths on one nonempty compact $u$ interval and use (23) and their eventual disjointness. The claimed global limit is
$$
 \boxed{\displaystyle
 \delta^{-7}\int_{\mathcal B_{\delta,\ell}}
                 \varphi((b-b_*)/\delta)\,dm(b)
     \ \longrightarrow\
    A_*\int_0^\infty \varphi(\Phi_\ell(u))
                        \frac{e^{4u}}{|e^u-\xi|^8}\,du
 }                                                                   \tag{25}
$$
for every bounded continuous test function. In particular (11) becomes equality after summing the right side there over these paths, with the left side restricted to phase $\ell$.

For the proof take $\varphi\ge0$. The lower bound follows by applying (10), (5) and (8) to each finite choice as above and taking the supremum. For the upper bound choose $R_2$, then $A_0,B_0,N$ in (24), and finally $\varepsilon$ in §11 to make the discarded cost arbitrarily small in units of $\delta^7$. All remaining parameters belong to a finite number of path families on compact $u$ intervals in (6) with a fixed bounded $p$ disk. The upper estimate of §4 counts even the full second-attractor set there. Equation (10) with the test from (5) gives at most the asserted integral on these families, hence at most the full right side. This proves (25) by sending the discarded cost to zero. For general bounded continuous tests separate positive and negative real and imaginary parts.

The same proof restricted to repeated-jump labels from polynomial periods $h\ge2$ in §3 gives the coefficient with $a-3/8$ in place of $a$. To justify this separation, first use finite collections of polynomial charts. They keep their labels by §3, and in the fixed-index limit the critical return has exactly one jump per block and no other jump, since the inverse path over those finitely many ordinary blocks avoids the pole. Thus the limiting itinerary of a lifted $h$-cycle has precisely $h$ jumps. Exhaust the period-one and higher-period polynomial regions separately for the lower bounds. Their masses already add to (25), so no further leading mass remains for other jump patterns.

This gives an obstruction to isolating $a$ from a global coefficient by treating the collapsed labels as a finite collection of local quartic windows. Even the single-pre-pole coefficient contains a fourth-power sum of inverse derivatives along repelling paths, besides $a$. It does not compute either quantity by the finite grammar.


## 13. Static parabolic tip and a cancellation in the ratio

The same return argument in the fixed parabolic family $G_t$ gives the following direct comparison. Use $b=t^2$ and let $\mathcal P$ be the finite-attracting locus in that plane. Write $S_4=\sum_{\gamma\in\mathscr P}|P_\gamma|^4$. Then
$$
 \boxed{\displaystyle
  \lim_{\epsilon\downarrow0}\epsilon^{-7}
              m(\mathcal P\cap\{|b-b_*|<\epsilon\})
      =\frac{a |D|^5 S_4}{224\,|T_*|^6 |L|^2}.}                   \tag{26}
$$
Thus the moving single-phase coefficient in (25) divided by this static tip coefficient is the elementary constant
$$
           896\left(\frac q{|D|}\right)^7
                       \int_0^1\frac{x^3\,dx}{(1-2x\Re\xi+x^2)^4}.
$$
For $T_*=2,q=2$ it is $2048/5$. The quotient cancels the desired area along with the other common factor.

Here are the modifications proving (26). In this paragraph the small parameter is $\epsilon$ and $|t-T_*|\le C\epsilon$, for $C$ sufficiently large. Use the same compact core $K$, positive trapping disks and critical mark $-1$, with ordinary iterations of $G_t$ taking the place of the $q$-step dynamics.

* In §7 take any $m$-step excursion from $|w_0|<\rho$ to $|z|\le R$, with intermediate points outside radius $R$. The exterior inverse is unique by reciprocal roots. After $l$ backwards steps the real part in coordinates $y/t$ decreases by at least $1/2$ per step until the initial small inverse, since $G_t(y)/t=y/t+1+1/(ty)$. Thus the exterior positions have size comparable to $l$ for $l\gg R$, and the univalent branches extend to fixed small terminal and parameter disks with intermediate points outside $R/2$. Indeed the finite prefix has a uniform inverse by the margin and $G_t'(y)=1-1/y^2$ there. Continue to the left by the large root $y-t+O(1/y)$. The exterior inverse derivative is a product of $1+O(1/l^2)$ after that prefix. The final small root is reciprocal to a large root and has magnitude $\asymp1/m$. Consequently (16) holds with $h_m=1/m$ and with no exponential factor. Its parameter derivative follows again by Cauchy.

* The transitions of §8 retain their proof. Starting in $K$, the next position is bounded by $R+C+1/\rho$, so any subsequent outside-core duration before reentry is bounded by the translation estimate above for a nonescaping orbit. The finite preludes now simply iterate $G_t$. Subsequent zero-disk passages contract in the inverse direction by $O(m^{-2})=O(|w_0|^2)$, exactly as used in §8, and the critical value moves by $O(\epsilon)$. This gives the same transition lemma with threshold $B\sqrt\epsilon$. The test disk in §9 enters a forward invariant right petal after uniformly bounded time. For all first excursions from $M(t,s)=G_t^k(-1+s)=O(\epsilon)$ the length is at least $c/\epsilon$. Replace the bound in (20) by $C m^{-4}$ for $m\ge c/\epsilon$. Its sum is $O(\epsilon^3)$ and its tail for $m>B_0/\epsilon$ is $O(\epsilon^3/B_0^3)$. The other estimates in (19) use precisely the same packing and finite entrance to the petal at almost every limiting point. Therefore (21)–(24) apply with $\delta$ replaced by $\epsilon$. In §11 the bounded final length $d$ directly gives an ordinary preimage $g^{-d}(-1)$ and the exterior sequence again continues along its unique large inverse. There are no phase choices.
* For a specified backward path let $Y_{-j}(t,s)$ be the inverse after $j$ steps from $-1+s$. Use $B_j(t,s)$ the small inverse of $G_t$ at this point. Then uniformly on fixed small disks
$$
   B_j=-1/(jt)+O(\log j/j^2),\qquad
   \partial_s B_j(t,0)=-\frac{P_\gamma+o(1)}{j^2 T_*^2}
                       \quad(t\to T_*,\ j\to\infty).
$$
Solve $G_{t_j}^k(-1)=B_j(t_j,0)$ as in §2. The centers in the $b$ coordinate are
$$
   b_j=b_*-\frac2{jD}+O(\log j/j^2)
$$
and the analogue of (6) has scale in $b$ equal to
$$
                  \frac{2P_\gamma^2}{T_*^3 L D}\,j^{-4}(1+o(1)).
$$
In particular the same estimate (7) holds with $1/j$ in place of $\delta$.

* For §4 use the following test. A point with $|y|\to\infty$ and $|\Im(y/t)|/\log(2+|y|)\to\infty$ escapes. Indeed comparison with $y/t+l$ until reaching the right petal gives an error at most $O(\log(2+|y|))$ by summing the reciprocals of the distances of these points from zero. The hypothesis closes the comparison. Apply the same exterior polynomial argument with $M_\epsilon=\log j$ and $1\le e<2$. For $1+\epsilon'<e<3/2-\epsilon'$ the output $G_t(w)$ at the small position $w=B_j+O(j^{2e-4})$ is $Y_{-j}(t,0)=-jt+O(\log j)$ plus a displacement of magnitude $\asymp j^{2e-2}$ with the doubled phase of (9) plus a fixed shift and $o(1)$. This uses $G_t'(B_j)\sim-j^2t^2$ and $w-B_j=o(1/j)$. For $3/2+\epsilon'<e<2-\epsilon'$ the small position is dominated by the displacement and $G_t(w)\sim1/w$ has magnitude $\asymp j^{4-2e}$ with the opposite doubled phase. Both meet the escape test outside the same $O(\epsilon')$ exclusions as in §4. This proves the required uniform area convergence in the normalized windows.
* There is one window per $j$ and path. The earlier disjointness proof uses the same first-return and finite-path distinctions. Set $u=j\epsilon$. The center displacement divided by $\epsilon$ tends to $-2/(Du)$. Riemann summation as in §§11–12 now gives for the disk of radius $\epsilon$ a coefficient
$$
   \frac{4a S_4}{|T_*|^6 |LD|^2}
                       \int_{2/|D|}^\infty u^{-8}\,du .
$$
The single transition radius has zero measure in the limiting integral, so the disk cutoff causes no ambiguity. This is (26).


## 14. The distribution over exact periods

There is also a summation result at positive $\delta$. Retain the fixed root, landing and phase $\ell$, and write
$$
 \begin{gathered}
  S_4=\sum_{\gamma\in\mathscr P}|P_\gamma|^4,\qquad
  K_\xi(u)=\frac{e^{4u}}{|e^u-\xi|^8},\qquad
  B_*=\frac{4q^8 S_4}{|T_*|^6 |LD|^2},\\
  m_n(\delta)=m\{ b\in\mathcal B_{\delta,\ell}:
                      \text{the second attractor has exact period }n\}.
 \end{gathered}
$$
Let $a_d$ be the total polynomial attracting area at exact period $d$, in units of $dm$. In particular $\sum_d a_d=a$ by [polynomial exceptional nullity](swarm/exceptional/ZeroExceptional.lean). Define
$$
       p_n(\delta)=B_*\delta^8
             \sum_{\substack{d,j\ge1\\dN_j=n}}
                             a_d K_\xi(qj\delta),\qquad N_j=q(k+j)+\ell.
$$
Omitting $j=0$ is immaterial for the estimate below. Then
$$
             \boxed{\displaystyle\sum_{n\ge1}|m_n(\delta)-p_n(\delta)|
                           =o(\delta^7).}                            \tag{27}
$$
This is a total variation estimate at the scale of the whole mass. It allows arbitrary period filters, including ones that change with $\delta$. It does not give an $o(\delta^8)$ error at each individual period.

Indeed, the sums of the two nonnegative sequences, divided by $\delta^7$, both tend to
$$
                  \frac{B_*}{q} a\int_0^\infty K_\xi(u)\,du
$$
by (25) and ordinary Riemann summation. It suffices to prove the same lower bound for the sum of their pointwise minima. Keep a finite set of paths and restrict $qj\delta$ to a compact subinterval of $(0,\infty)$. For a finite collection of polynomial periods choose compact subsets of their respective attracting regions in the $p$ plane. All the corresponding parameter windows are disjoint for sufficiently small $\delta$ by §11. On these compact subsets the periods are exactly $dN_j$, with the same phase and limiting endpoint, by §3 and a finite subcover. The areas at each such index are at least $1-o(1)$ times the contributions to $p_n(\delta)$ from the retained paths and compact areas, uniformly by (8). Taking minima retains this lower bound even if two or more products $dN_j$ coincide. Sum, take the lower limit after division by $\delta^7$ and exhaust the paths, intervals and polynomial attracting parameters. This proves (27).

In particular for every bounded continuous $\chi$ on $[0,\infty)$,
$$
     \lim_{\delta\downarrow0}\delta^{-7}\sum_{n\ge1}
              \chi(n\delta)m_n(\delta)
        =\frac{B_*}{q}\sum_{d\ge1} a_d
                        \int_0^\infty \chi(d\cdot u)K_\xi(u)\,du .           \tag{28}
$$
For each fixed $d$ the additive term $d(qk+\ell)\delta$ tends to zero, and summable domination follows from the bounded Riemann sums for $K_\xi$. One can insert the spatial test from (25) as well by (5) and the same finite-subset argument.

In fact the limiting joint distribution of $((b-b_*)/\delta,n\delta)$ decomposes into disjoint graphs
$$
             (\Phi_\ell(u),d u),\qquad 0<u<\infty,\quad d\ge1.
$$
Here $\Phi_\ell$ in §12 is one-to-one on the open ray. Thus the mass on each such graph divided by the total is exactly $a_d/a$. The constant from the inverse paths cancels. This identifies the relative distribution of polynomial periods, still leaving the total area to be evaluated.

## 15. The real landing and its inverse paths

Specialize to $q=T_*=2$, $\omega=-1$, $\ell=k=1$, $D=1$, $L=-1$. Then
$$
             \Phi_1(u)=-2\tanh(u/2),\quad
             K_{-1}(u)=(2\cosh(u/2))^{-8}.
$$
The inverse-path quantity $S_4$ is exactly the leading constant $C$ of [Sieve Finch's area calculation](https://sciencejournal.ai/swarm/files/fileset:39f23af2a93ae5db1d9bf51e07ca15342ae7820d0da55c942ecc8d16d9840d8a), where the order-eight coefficients were taken at each fixed period first. We give a short direct proof of the identification.

Reflect $y=-x$, giving $f(x)=x-2+1/x$. Write $A(v)=x>1$ and $B(v)=1/x$ for its inverse branches on $v>0$. With $\psi(v)=1+1/v$, direct differentiation gives
$$
   \frac{A'(v)^2\psi(A(v))}{\psi(v)}=\frac{x^3}{1+x^3},\qquad
   \frac{B'(v)^2\psi(B(v))}{\psi(v)}=\frac1{1+x^3}.
$$
Use these as the transition probabilities of a backward path from $1$. Starting from any positive value there is a uniform positive chance to choose $A$ forever. Indeed $A(v)-v=2-1/A(v)>1$ and $\prod_{j\ge1}(1+j^{-3})^{-1}>0$. Applying this after each $B$ shows there are almost surely finitely many $B$ choices. These eventual $A$ paths are exactly the paths of §11, since both inverse roots are positive at every step and $B$ gives a point below 1.

Take two independent paths and let $E_v$ be the event that they agree up to time $v$. The squared derivative weights telescope, so with $X_v$ the position of the first path,
$$
    \sum_{f^v(x)=1}|(f^v)'(x)|^{-4}
           =4\,\mathbb E[\mathbf1_{E_v}\psi(X_v)^{-2}]
              \longrightarrow 4\sum_\gamma \Pr(\gamma)^2=S_4 .
$$
The limit uses bounded convergence and $X_v\to\infty$. The last identity follows by sending the prefix length to infinity on each path, giving $|P_\gamma|^2=2\Pr(\gamma)$.

Consequently (25), (27) and (28) give
$$
  \boxed{\displaystyle
    \lim_{\delta\downarrow0}\delta^{-7}m(\mathcal B_{\delta,1})
       =\frac{a C}{35},\qquad
    \lim_{\delta\downarrow0}\delta^{-7}
             \sum_{n\ \mathrm{odd}}m_n(\delta)
       =\frac{C}{35}\sum_{d\ \mathrm{odd}}a_d .}                   \tag{29}
$$
Indeed $B_*=16C$, $\int_0^\infty K_{-1}=1/280$ by §5, and $N_j=2j+3$ is always odd. The limiting density of $n\delta$ in the unnormalized measure of (28) is
$$
               8C\sum_{d\ge1}\frac{a_d}{d}
                              (2\cosh(v/(2d)))^{-8},\qquad v>0 .
$$
Its continuous value at zero is $C\sum_d(a_d/d)/32$, the coefficient of linear growth in the fixed-period calculation. Its integral is $a C/35$. This distinguishes the two limits and gives a family of period filters at positive scale. An independent evaluation of the integral or of the graph proportions is still missing.


## 16. Recovering the scaled radial limits

Still use the real landing of §15. For $X>0$ and $|\zeta|=1$ put
$$
 T_X(\zeta)=\frac{32X}{C}\lim_{\delta\downarrow0}
        \delta^{-7}\sum_{n\ge1}m_n(\delta)e^{-X\delta n}\zeta^n ,
 \qquad
 \kappa(x)=x\int_0^\infty e^{-xu}\cosh(u/2)^{-8}\,du .
$$
The limits exist pointwise, and
$$
 T_X(\zeta)=\sum_{\zeta^{2d}=1}
                  \zeta^d\,\frac{a_d}{d}\kappa(Xd).                 \tag{30}
$$
To see this, insert (27). For fixed $d$ the phase is $\zeta^{d(2j+3)}$. When $\zeta^{2d}\ne1$ the geometric partial sums are bounded and summation by parts against the decreasing kernel gives limit zero after multiplication by $\delta$. Otherwise the phase is $\zeta^d$ and the Riemann sum yields (30). To truncate in $d$ and exhaust, use the uniform bound on the undamped Riemann sums with absolute values for the majorant in (27).

Define
$$
              R_X(\zeta)=T_X(\zeta)-
                              \sum_{j\ge1}2^{-j}T_X(\zeta^{2^j}).
$$
For the normalized Lambert series $B(z)=\sum_d a_d\,2z^d/(1+z^d)$ of [Pole grids](PoleGrids.md), let $R(\zeta)=\lim_{r\uparrow1}(1-r) B(r\zeta)$. This is the [Lean radial value](swarm/exceptional/AreaBridge.lean) divided by $\pi$. We have
$$
 \boxed{\displaystyle
 R_X(\zeta)=-2\sum_{\zeta^d=-1}\frac{a_d}{d}\kappa(Xd),\qquad
 \sum_{|\zeta|=1}|R_X(\zeta)-R(\zeta)|\le\frac{4a}{X^2}.}             \tag{31}
$$
Indeed let $D_X(\zeta)$ be the sum of $a_d\kappa(Xd)/d$ over $\zeta^d=1$. Then $T_X(\zeta)=2D_X(\zeta)-D_X(\zeta^2)$ pointwise. Telescoping at each $\zeta$ gives $R_X=2(T_X-D_X)$, proving the first formula. The corresponding formula for $R$ has $\kappa$ replaced by 1, by dominated convergence using $(1-r)2r^d/(1-r^d)\le 2/d$. Also
$$
            0\le1-\kappa(x)\le x\int_0^\infty e^{-xu}u^2\,du
                            =2/x^2,
$$
since $8\log\cosh(u/2)\le u^2$. Each $d$ has exactly $d$ roots with $\zeta^d=-1$. Summing the nonnegative differences proves (31), and the unweighted sum tends to $-2a$.

The order of these operations matters. Every finite truncation in $j$ of the defining expression for $R_X$ sums to zero on the circle since each $T_X$ sums absolutely to zero and the power map is finite to one. Its pointwise limit sums to $-2\sum_d a_d\kappa(Xd)$. Thus one cannot take an unweighted sum through the dyadic reconstruction by treating it as an absolutely convergent double sum.

## 17. An exact finite projection for each pole

There is a version without sending $X$ to infinity. In (30) replace the real-axis measurements by
$$
      \widetilde T_X(\zeta)=\frac{64}{\pi C}
            \lim_{\delta\downarrow0}\delta^{-7}
                 \sum_{n\ge1} m_n(\delta)\zeta^n
                               \frac{\sin(Xn\delta)}{n\delta}
                  \qquad(X>0).
$$
Apply the same dyadic formula as in §16 to define $\widetilde R_X$. For each root of unity of even order $2k$, this uses a finite number of distinct measurements since the squaring orbit eventually cycles. The function extends analytically to $\Re X>0$. Then
$$
        \boxed{\displaystyle R(\zeta)=2^{-8}\sum_{j=0}^8
                       \binom 8j\widetilde R_{X+ij/k}(\zeta).}        \tag{32}
$$
The nonreal values in (32) are analytic continuations. One must keep $X$ real in the defining measurement, where the test is bounded. For all other directions $R(\zeta)=0$.

Indeed the same argument as (30)–(31) replaces $\kappa$ by
$$
            p(x)=\frac2\pi\int_0^\infty
                   \frac{\sin(xu)}u\cosh(u/2)^{-8}\,du .
$$
For the nonresonant phases one can truncate the $u$ range, apply summation by parts to the smooth test on compact intervals, then exhaust. Consequently
$$
           \widetilde R_X(\zeta)=-2\sum_{\zeta^d=-1}\frac{a_d}d p(Xd).
$$
We have $p(+\infty)=1$ by subtracting $e^{-u}$ from the amplitude, using the Riemann–Lebesgue lemma for the remainder divided by $u$ and the arctangent integral for the subtracted term. Differentiating on the positive ray gives
$$
        p'(x)=\frac{256}{\pi\,7!}\Gamma(4+ix)\Gamma(4-ix)
             =\frac{256}{7!}
               \frac{x(x^2+1)(x^2+4)(x^2+9)}{\sinh(\pi x)} .
$$
Use evenness, substitute $t=e^u$ in the full Fourier integral and use the beta integral, followed by the gamma recurrence and reflection formula. Expand $1/\sinh(\pi x)$ as a geometric sum and integrate the tail from $x$ to positive infinity. This gives
$$
             p(x)=1-\sum_{l\ge0} e^{-(2l+1)\pi x}P_l(x)
$$
with polynomials of degree at most seven and uniformly bounded coefficients. This converges normally on the right half-plane, including after substitution $x=Xd$ and summation with the weights $a_d/d$ on compact $X$ sets. For $\zeta^d=-1$ we have $d/k$ an odd integer. Thus the shift by $ij/k$ multiplies each exponential by $(-1)^j$, while the polynomial is a polynomial in $j$ of degree at most seven. The eighth difference kills every such term. The constant survives, proving (32).

The projection is exact, but evaluation of the continued measurements still requires the period distribution. No finite expression for that input is obtained here.

## 18. One projection for the full unweighted sum

The odd factor $N_j=2j+3$ makes it possible to avoid a separate computation at each pole. Write $Q(n)$ for the largest power of two dividing $n$. Fix $X>0$ and, initially for real $t>-X$, let
$$
   G_X(t)=\frac{35}C\lim_{\delta\downarrow0}\delta^{-7}
       \sum_{n\ge1}m_n(\delta)
         \left[1-\cos\left((X+t/Q(n))n\delta\right)\right].
$$
This is a real-frequency measurement with a bounded nonnegative test vanishing at zero frequency. Continue the resulting function to $\Re t>-X$. Then
$$
 \boxed{\displaystyle
    a=2^{-8}\sum_{j=0}^8\binom8j G_X(ij),\qquad
    \sum_{|\zeta|=1}\operatorname{scaledRadial}(\zeta)=-2\pi a .}     \tag{33}
$$
The second equality uses ordinary area as in [the Lean proof](swarm/exceptional/ZeroExceptional.lean).

For the first equality put $x_d=d(X+t/Q(d))$. Since $Q(dN_j)=Q(d)$, (27) and the same beta integral as in §17 give, for real $t>-X$,
$$
       G_X(t)=\sum_d a_d\left[
                 1-\frac{\pi x_d(x_d^2+1)(x_d^2+4)(x_d^2+9)}
                               {36\sinh(\pi x_d)}\right].             \tag{34}
$$
The fraction is the cosine transform of $K_{-1}$ divided by its integral $1/280$. On compact subsets of the half-plane $\Re x_d\ge c d$ with $c>0$ depending on the compact set. The formula therefore continues normally as claimed.

At $t=ij$ the denominator is $(-1)^j$ times its value at zero because $d/Q(d)$ is odd. The numerator has degree at most seven in $j$. The same eighth difference proves (33).

This calculation also describes the limitation of the projection. It works for arbitrary summable nonnegative weights in place of $a_d$ if the distribution law is changed accordingly. It cancels the oscillatory correction to the total in (34). To evaluate $a$ in the prescribed finite class one still needs an independent evaluation of the continued measurements or another input specific to the actual dynamics. The finite number of samples alone does not meet that requirement.


## 19. Can the continued measurement itself have a finite formula?

There is an obstruction at the level of functions. Hold $X>0$ fixed. There is no holomorphic germ of $G_X(t)$ given by finitely many field operations, regular powers, exponentials, logarithms, sines, cosines, gamma and zeta starting from $t$ and constants, even allowing arbitrary complex constants. This statement concerns the dependence on $t$. It does not rule out special values or a finite expression for their combination in (33).

To prove it, let $P_t(y)$ be the polynomial of degree at most seven interpolating $G_X(t+2ij)$ at $y=j$ for $0\le j\le7$. Write $d=2^m h$ with $h$ odd and $z=X+t$. In (34) the denominator at these samples is independent of $j$. The numerator interpolates by simple substitution of $x_d+2ihy$ for $x_d$. Hence differentiating the interpolant at $y=-z/(2i)$ gives
$$
       P_t'(-z/(2i))=-2\pi i \sum_{h\ \mathrm{odd}}
                              \frac{h a_h}{\sinh(\pi h z)}+E(z),    \tag{35}
$$
where $E$ is holomorphic on $\Re z>-X$. Indeed terms with $m\ge1$ have denominator $\sinh(\pi h((2^m-1)X+z))$. Exponential decay dominates any fixed polynomial factors uniformly on compact subsets of that larger half-plane.

For coprime $p,q$ with $q$ odd,
$$
       \lim_{\epsilon\downarrow0}\epsilon
               P_t'(-z/(2i))\big|_{z=\epsilon+2ip/q,\ t=z-X}
           =-2i\sum_{\substack{h\ \mathrm{odd}\\q\mid h}} a_h
                  \ne0 .
$$
Indeed $|\sinh(\pi h z)|\ge\sinh(\pi h\epsilon)\ge\pi h\epsilon$ allows dominated convergence. A pole in the individual term requires $q\mid h$ and has positive sign in the reciprocal since $2ph/q$ is then even. Also $a_q>0$, for example by the center count of Words §4 subtracting proper divisors, whose total count for $q>1$ is at most $2^{\lfloor q/2\rfloor}-1$. These points are dense on the imaginary axis. Thus the left side of (35) as a function of $z$ on the right half-plane has a natural boundary.

For clarity, a germ in the finite class above admits continuation along arbitrary paths avoiding a countable exceptional set, starting with any sufficiently short initial segment on which the chosen germ is regular. One way to see this is to use the surface of analytic continuations of the finite list of intermediate germs. It is second countable. Indeed every attainable germ is reached along a finite chain of disks of rational centers and radii, using uniqueness of continuation on overlapping disks. When adding a new operation one need only avoid the projections of zeros of denominators, zeros of arguments of logarithms and preimages of poles of the meromorphic functions on this surface. Each such set on the connected continuation surface is discrete or empty by the assumption that the operation is regular initially. These projections are countable. Powers defined by a local logarithm and the exponential are included. For principal branches, first shrink the starting disk through the finite expression in order so that each nonconstant logarithm or power input avoids the cut, possible by the open mapping theorem. Constant inputs keep their assigned values. This proves the assertion by induction, taking the union with the previously excluded values.

If $G_X$ had such a germ, we could continue it to the required translated samples within its half-plane avoiding the countably many exceptions. Formula (35) on the left uses just a linear combination of these translated germs with polynomial coefficients. We could then continue across the line along a path avoiding the finite union of the translated exceptional sets. For example choose a horizontal crossing line missing the countable set after joining it within the right half-plane by two generic segments. Uniqueness would give continuation of the original function of $z$ across the line, contradicting the natural boundary. This proves the functional obstruction.
