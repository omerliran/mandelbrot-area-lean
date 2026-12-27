# A sharper estimate for changes of return and the error at each period

Informal mathematics, 27 December 2026. Equation numbers in parentheses refer to [the local law](Uniform.md) unless otherwise specified. I use its notation, including $dm=dA/\pi$ and $b'=|l_i|$, and the fixed-root continuation estimates of [Flights](Flights.md).

## 1. Results and checks

Sections 2–5 below check the logarithmic coefficients in (36)–(38), the weighted packing in (40) and the improvement from (39) to (44). The two logarithms inside the exterior derivative have opposite signs. The two logarithms in the all-period sum have distinct sources and for real $T_*$ give $-4+1=-3$ in units of $K_\xi(0)/T_*^2$. For $q=T_*=2$ I recover $1/35$ and $-3/64$ after multiplying by $C_*$.

For (44) alone there is a shorter argument using (16) directly, in §6 below. It avoids both (40) and (41). A further refinement in §§7–8 uses (40), sharpens (41) and gives the stronger bound
$$
             m\{\text{change parameters of Section 4}\}=O(\delta^{10}).
             \tag{A}
$$
This estimate concerns the changes alone. Section 9 combines it with the reverse angle barrier and two common first variations of the polynomial charts to prove a uniform $O(\delta^{10})$ remainder for the unexpanded branch convolution (I). In particular, the prime-period ratio in §14 of Uniform has error $O(\delta^2)$. There are still other errors in the expanded formula (45). Neither the expansion nor the improvement supplies a finite formula for the common area.

## 2. Matching estimates on which the two logarithms rest

**Inverse products.** Use the fixed compact set $K$ of Flights §8. The negative real half-plane contains the whole backward tree of $-1$ since its complement maps into the open right half-plane away from a pole. On this tree the resolving disk about any target of a length-$P$ prefix can have radius $c/P$. Indeed the reciprocal roots give $c/P\le |y|\le CP$. If a point tends to the finite pre-pole $x_i$, the bounded derivative of the fixed remaining chain to zero transfers the lower bound at zero. The shorter exceptional preimages are finite and avoid $x_i$. The positive postcritical orbit stays uniformly separated. Near $-1$ use $g(y)-g(-1)=(y+1)^2/y$ at the preceding target to get $|y+1|\gtrsim P^{-1/2}$. Thus a single inverse factor is $O(\sqrt P)$ even at the worst position.

To check (30), fix the source $Y_{-l}$ and vary the end of the subproduct in forward order. The portion through the first $K$ visit is bounded in product. On each exterior run $\Re(y/T_*)$ increases by at least $1/2$ per forward step, so the sum of inverse squares is bounded. Each complete intervening deleted chain followed by departure from the zero disk contributes at most $C\rho^2$, including its regular prelude, with $\rho$ chosen sufficiently small. The uncompleted portions have bounded factors. Between the first and last $K$ visits the inverse has bounded product by the hyperbolic comparison at the compact endpoints, with only one conversion to Euclidean units at each end. The same outside-$K$ argument applies after the last visit except for the derivative at that visit itself. A visit at $-1+s$, $|s|$ small, can cost $C/|s|$ for at most $k$ endpoints through the visit to the zero disk. The next derivative inverse from the zero disk costs $O(|s|^4)$. After that step the position has modulus comparable with $|s|^{-2}$, so returning to $K$ needs at least $c|s|^{-2}$ steps by the bounded forward increments until the core. That next visit exists since the path ends at $-1$. Choosing a sufficiently small fixed neighborhood of $-1$ makes these gaps disjoint. Their sum is at most $l$. This proves the $O(P)$ sum in (30), including the case of subproducts with no compact endpoint.

**Coordinate change.** For fixed $T$ write $\lambda=\omega(1+\tau T/q)$. Direct expansion of the first step at $1+\tau y$ uses
$$
 \frac{1+\tau y}{1-\tau/y-\tau^2}
       =1+\tau(y+1/y)+\tau^2(2+1/y^2)+O_y(\tau^3).
$$
The subsequent nontrivial phases give an extra $(q-1)/2$ in the coefficient of $\tau^2$ before division by $\tau$, since
$\sum_{s=1}^{q-1}\omega^s/(1-\omega^s)=-(q-1)/2$.
Consequently the coefficient of $\tau$ in the scaled return $\mathcal R$ is
$$
 \frac{q-1}{2q}T^2+\frac{q+3}{2}+y^{-2}+T(y+1/y)
    =h(G_T(y))-G_T'(y)h(y)+\frac{q^2-T^2}{2q},\qquad h(y)=\frac{1+y^2}{2}.
$$
Conjugating by $\phi_\tau=\mathrm{id}+\tau h$ therefore gives exactly (31). On the enlarged annulus $c/P\le |y|\le CP$, on $|\tau|\le c_1/P$, both the input perturbation near zero and the relative one at the large end are small by the choice of $c_1$. The nontrivial phases stay uniformly separated from 1. The scaled output is $O(P)$ and $\phi_\tau^{-1}$ is regular there. Cauchy gives the stated $O(\delta^2P^3)$ error and the extra factor $P$ for its spatial derivative.

**Bootstrap at the new cutoff.** In the conjugated coordinates the perturbation is $O(\delta+\delta^2P^3)=O(\delta)$. Under the induction bound $C_4\delta P$, the ordinary inverse fixed-point map on a $c/P$ disk has displacement $O_{C_4}(\delta P^{3/2})=o(P^{-1})$ and Lipschitz constant $O(\delta^2P^{9/2})=o(1)$ for $P\le C_3 c_0\delta^{-1/3}$. The two ordinary inverse branches are disjoint over the target disk, so the converse selects a unique root also. In the additive recurrence of §7, distortion makes the remainder inside the factor $A_l$ at most $C(1+C_4)^2\delta^2P^3$. The sum in (30) bounds the position error by
$$
               C\delta P+C'(1+C_4)^2\delta^2P^4 .
$$
Take $C_4$ large first, then $c_0$ small depending on $C_3,C_4$. Factoring $g'(y)$ as in §10 bounds the relative error per step by $O(\delta P^2+\delta^2P^{9/2})$. This sums to $O(\delta P^3)$ since $\delta P^{5/2}=o(1)$. Coordinate changes telescope in the derivative and add only $O(\delta)$ at bounded endpoints. At unbounded endpoints the position correction is $O(\delta P^2)$, which can be made smaller than any required fixed fraction of $1/P$ by decreasing $c_0$. It need not be $o(1/P)$ at the cutoff. This verifies (32) with the quantifiers used in the matching argument.

In the upper injection the endpoint after $a=d/q$ ordinary steps has bounded modulus, although it need not coincide exactly with the last core point in the ordinary path. This is enough. The estimate (19) is valid at any fixed enlarged core radius and the remaining large blocks have bounded derivative products. The upper and lower injections need only be injective separately. For upper uniqueness, both assigned paths agree through $\min(J,H)$ conjugated blocks at the same parameter. Any further choices must be exterior for both since $a\le H/q$, and the last small root is unique. For the lower construction all preterminal positions in the lifted prefix are separated from $-1$ by $\gtrsim P^{-1/2}\gg\sqrt\delta$. Remaining large blocks stay outside the half core. Continuing at each fixed $J,h$ to the endpoint suffices for label selection, with no uniformity required in the multiplier as $h\to\infty$.

## 3. Signs, factors and uniform errors in the exterior flight

Use $m=q(J-a)+\ell$, $P=1+a$, $N=m+q(k+a)$, $L_0=\min(J-a,\lfloor c_2/\delta\rfloor)$, $L_m=\log(1+L_0)$ and $c_T=q/T_*^2$. At the center set $X_0=1+\tau z$ and $F(X_l)=X_{l-1}$. Let $Y'_l=(X_{ql}-1)/\tau$ and use $Y_l$ for the corresponding ordinary large inverse position, both measured from the end of the first flight. Up through $L_0$, their moduli for $l\ge1$ are comparable with $1+l$. For the lower bound at large $l$ use the backwards radial growth. For the upper bound, each exterior inverse deviates from division by $\lambda$ by $O_R(\delta)$ in bounded $x$, so $X_{ql}=1+O_R((1+l)\delta)$ by iteration on this interval. Taking $c_2$ small after fixing the core separates all nontrivial phases from 1. These statements include the final partial block when all full blocks are covered.

The first-step formula in §2, now for $|y|\gg1$ and $\delta |y|\le C c_2$, gives
$$
 F^q(1+\tau y)=\lambda^q(1+\tau y+\tau/y+O(\delta^2)).
$$
Here the subsequent nontrivial inputs contribute only $O(\delta^2)$ in $x$. Since $(\lambda^q-1)/\tau=T+O(\delta)$ the scaled map is $g(y)-q\delta y+O(\delta)$. Thus for $\Delta_l=Y'_l-Y_l$,
$$
 \Delta_l-\Delta_{l-1}
       =q\delta Y'_l+\frac{\Delta_l}{Y'_lY_l}+O(\delta).
$$
The initial discrepancy is $O(\delta P)$ by (32). Resolving the factor $1-1/(Y'_lY_l)$ costs a bounded product since the inputs stay outside the half core and the inverse squares sum uniformly. This gives $|\Delta_l|\lesssim\delta(P+l^2)$. Substituting $Y_l=-lT_*+O_R(1+\log(2+l))$ and summing again gives
$$
 \Delta_l=-qT_*\delta l^2/2+
           O_R\!\left(\delta(P+l\log(2+l))+\delta^2 l^3\right).
$$
The potentially mixed term $\delta^2 l P$ is $O(\delta P)$ here. This proves (33) with its negative sign.

The exact formulas for $p_0=\zeta/X_{m-1}$ are
$$
 \frac{p_0}{\zeta^m}=\frac{1}{1+\tau z}
          \prod_{l=1}^{m-1}\left(1-\frac{\tau^2}{1-(1-\tau^2)X_l}\right),
 \qquad
 (p_0)_z=-\tau\zeta^{-m}p_0^2 Q_{m-1}.
$$
At a trivial phase the first product uses
$1+\tau/(Y'_l-\tau-\tau^2Y'_l)$. Its logarithm is
$$
 \frac{c_T\delta}{l}
       +O_R\left(\frac{\delta\log(2+l)}{l^2}
                  +\frac{\delta^2 P}{l^2}+\delta^2\right)
$$
after a fixed number of initial factors. Their cost is $O_R(\delta)$. In $Q_{m-1}$ the corresponding factor is $(1-(Y'_l-\tau-\tau^2Y'_l)^{-2})^{-1}$. The derivative of $-\log(1-y^{-2})$ is $-2y^{-3}/(1-y^{-2})$. Relative to the ordinary inverse derivative the leading logarithm is therefore
$$
 -2\Delta_l/Y_l^3
   =-\frac{c_T\delta}{l}
      +O_R\left(\frac{\delta P}{l^3}
                 +\frac{\delta\log(2+l)}{l^2}+\delta^2\right).
$$
For Taylor expansion at the remaining inputs the relative displacement is small by the choice of $c_2$. The sum of quadratic remainders is bounded by $C\sum_{l\le L_0}\delta^2(P+l^2)^2/l^4=O(\delta P)$. Replacing $-\tau-\tau^2Y'_l$ by zero and removing the factor $(1-Y_l^{-2})^{-1}$ in the derivative costs at most $C\sum(\delta/l^3+\delta^2/l^2+|\Delta_l|/l^5)=O(\delta P)$. Nontrivial phases cost $O(\delta^2)$ each. Beyond $c_2/\delta$ blocks the exterior bounds sum to $O_{c_2}(\delta)$, even for the single rather than squared denominator, by geometric radial growth. The omitted ordinary tail has inverse-square sum $O_{c_2}(\delta)$. Altogether
$$
 \frac{p_0}{\zeta^m}=1+c_T\delta L_m+O(\delta P),
 \qquad
 Q_{m-1}(V_i)_v
     =\frac{P_{\gamma_J}}{\sqrt L}
                         \left(1-c_T\delta L_m+O(\delta P^3)\right).
$$
The bounded endpoint chart contributes $1/\sqrt L$ through $u_y(c_\tau)$.

The small root satisfies $(1-p_0)W=\tau/(1-\tau^2)+p_0\tau W^2$. Its derivative in $p_0$ equals $W(1+\tau W)/(1-p_0-2p_0\tau W)$, giving $\tau(1-p_0)^{-2}(1+O(\delta^2))$. Put $A=\zeta^m$. The logarithmic multipliers in
$$
       -\tau^2\zeta^{-m}p_0^2(1-p_0)^{-2}Q_{m-1}(V_i)_v
                        (1+O(\delta^2))
$$
are $2$, $2A/(1-A)$ and $-1$ in units of $c_T\delta L_m$. Their sum is $(1+A)/(1-A)$. In particular, the square of $p_0$ is essential. Group $\zeta^{-m}p_0^2$ as $A(p_0/A)^2$ to retain the exponential on the errors for arbitrarily large $m$. The bound
$$
 |A-\xi e^{-\delta N}|\lesssim e^{-c\delta N}\delta P
$$
follows from $|A-\omega^m e^{-\delta m}|\lesssim m\delta^2 e^{-c'\delta m}$ and $N-m=q(k+a)$. Both denominators are separated from zero since $\ell\ne0$. This proves (36), including its negative leading sign, and yields
$$
 \left|\frac{2T_i l_i^2}{(1-\delta)E_i'(T_i)}\right|^2
   =\frac{4q^8\delta^8}{|T_*|^6|LD|^2}|P_{\gamma_J}|^4
     \left(K_\xi(\delta N)+\delta L_m J_\xi(\delta N)
                     +O(e^{-c\delta N}\delta P^3)\right).
$$
Indeed $K_\xi(u)=|X|^4/|1-X|^8$ and $J_\xi(u)=4K_\xi(u)\Re(c_T(1+X)/(1-X))$, with $X=\xi e^{-u}$. Quadratic logarithmic errors are $O(\delta^2 L_\delta^2)=O(\delta)$ and $\delta P^3$ is bounded. At $J=a$ there are no full exterior blocks. Both $L_m$ and the two harmonic sums vanish, as required.

## 4. Passage to the periods and the other logarithm

The matched errors at each $N$ sum to $O(e^{-c\delta N}\delta)$ after normalization, since $P^3|P_{\gamma_J}|^2\lesssim1$ and $\sum_{\gamma_J}|P_{\gamma_J}|^2\lesssim1$. The replacement $L_m\mapsto \log(1+\min(J,\delta^{-1}))$ costs $O(1+\log P)$ by $(1+J)/(1+J-a)\le1+a$, which the same estimate absorbs. Using $L_\delta$ instead adds a term with $\log_+(1/(\delta(1+J)))$, summable at total $O(1)$ after multiplication by $\delta e^{-c\delta N}$. At $H=\lfloor c_0\delta^{-1/3}\rfloor$ the fourth-power losses from (17)–(19) are $O(\delta)$ at fixed $N$, and $O(1)$ altogether, with the respective normalizations in (45) and (29). For (17), the fixed-$N$ packing must group by $d$ because equal $d$ also fixes the first exterior length. Otherwise a common point in $V_i(T,O)$ could have distinct exterior lifts. Different $d$ give bounded overlap by the fixed entry time into the contracting disk. For the all-period discard one uses (6) instead. The corrected main term stays nonnegative for all sufficiently small $\delta$ since $|J_\xi|\lesssim K_\xi$. Thus the separate upper and lower injections really do bound the absolute errors without needing their images to agree. Chart area errors cost $O(\delta)$ in total by (10). Summing with $a_h$ incurs no divisor count.

For the second logarithm let $a$ temporarily denote the last core depth. For $a\le j/2$ and $j$ large, the large choices extend uniquely outside forever. The tail satisfies
$$
 \prod_{s>j}(1-Y_{-s}^{-2})^{-1}
       =1+\frac{T_*^{-2}}{j-a}
                +O_R\left(\frac{\log(2+j-a)}{(j-a)^2}\right).
$$
This follows by summing $Y_{-a-l}^{-2}=T_*^{-2}l^{-2}+O_R(\log(2+l)l^{-3})$. To get the finite weight from the infinite one, divide by the fourth power of this modulus. The first moment in $a$ is finite by (19) and bounded products afterwards. The discarded fourth powers on either side for $a>j/2$ are $O(j^{-3})$. Hence
$$
        S_j=S_\infty(1-4\Re(T_*^{-2})/j)+O(\log(2+j)/j^2).
$$
The kernel sum over $N=q(k+j)+\ell$ has leading integral divided by $q\delta$ and remainder $O(1)$ by integrability of the derivative. The harmonic weight gives $K_\xi(0)L_\delta+O(1)$ by splitting at $1/\delta$, using Lipschitz continuity first and exponential decay afterwards. This harmonic sum has no $1/q$ factor. Summing the flight correction gives $q^{-1}L_\delta\int_0^\infty J_\xi(u)\,du+O(1)$ by the same integral estimate and (2). These computations give (38) with $a$ now again the polynomial area.

In detail $K_\xi'=-4K_\xi\Re((1+X)/(1-X))$. For real $T_*$ the integral of $J_\xi$ is $qK_\xi(0)/T_*^2$, giving the stated $-3K_\xi(0)/T_*^2$. Summing conjugate phases at a fixed complex $T_*$ cancels the imaginary parts and gives $-6\Re(T_*^{-2})K_\xi(0)$. At $q=T_*=2$, $k=\ell=1$, one has $L=-1$, $D=1$, $C_*=16$, $K_{-1}(0)=1/256$ and
$$
 \int_0^\infty K_{-1}(u)\,du
    =\int_0^1 \frac{x^3}{(1+x)^8}\,dx
    =\int_0^{1/2} t^3(1-t)^3\,dt=\frac1{280}.
$$
Thus $16/(2\cdot280)=1/35$ and $16(-3/4)/256=-3/64$.

## 5. Independent checks on packing, changes and restarts

**Parameter restart.** In §3 the properness argument works with the bidisk enlarged first. Along a convergent sequence at the parameter boundary each successive iterate is defined until the first exit from the closed bidisk by continuity on the larger one. A first earlier hit of $P$ makes the next modulus exceed $P$, impossible even if that next iterate is the terminal one. At $|p|=P$, use the second iterate, or the first when $j=1$. Hence $U_j$ is proper over the indicated disk. Each component contains a zero and every zero is in the same connected $\mathcal K_i$, because its orbit is periodic and cannot cross the growth threshold. The maximum-principle argument fills the holes. Proper disk maps of equal degree have equal total ramification, so between the nested domains there is none. The inverse tiles have bounded overlap across all $j$ by the rapid growth from the annulus. For a comparison factor independent of $A$ use disks with radii proportional to the central modulus and apply Cauchy to the inverse, whose values there are $O(|U_j|)$. For the square sum use the diameter factors in (11). Taking the smaller of the two factors is legitimate. The parameter center $T_i$ may be much closer to its witness than the Cauchy radius $\delta$. The derivative comparison (7) still holds since the *absolute* derivative variation is at most $C(d_i/\delta)|T-T_i|$ and the witness displacement already has its small local derivative as a factor.

**Weighted packing.** In (40) the membership $\kappa_i\le s$ is fixed before submean. Choose the enlarged $T$ disk for submean and the common terminal disk first, and the cap for $\kappa_i$ and the small upper cutoff for $s$ last. If the infimum over an open disk need not be attained, use a position with distance at most $2s$. Only compact transition endpoints can approach $u=0$. Exterior intermediates have the half-core margin, the deleted chains are away, and the bounded regular preludes cannot have an internal encounter with the critical point. For a witness intermediate displacement $u_w$ tending to zero, $|u_w|\ge10r$, and $|w_0|\asymp |u_w|^2$. The variation of $w_0-Y$ on continuation is at most
$$
             C(|u_w|^4+\delta |u_w|^2+\delta).
$$
Choose $B$ large and the critical neighborhood small so this is less than half of $|u_w|^2$. The intermediate modulus then remains comparable with $|u_w|$ over the entire enlarged domain. The compact-away cases remain away on shrinking the common terminal disk. In particular the same intermediate position is $O(s)$ at every parameter and every terminal test point. This is the useful uniform part of the infimum argument.

From the first exterior endpoint to this position, pull back the prefix on a disk about its terminal witness value. It contains a fixed disk about $u=0$ once $s$ is sufficiently small. The interior critical encounters obey the same threshold as on the witness, and the terminal point itself need not obey it. The initial endpoint can be in a deleted pre-pole disk, in which case the first chain of the prefix is regular and bounded as in Flights §8. When the prefix has length zero take the coordinate inverse. All prefix inverse images are bounded, the endpoint lies in the enlarged core, and the identity with $V_i$ continues throughout the product by inverse uniqueness. At fixed $T$ identify equal inverse germs of equal lengths. A fixed terminal test disk entering the inner contracting region in bounded time gives bounded overlap exactly as for $W_i$. Such a disk exists inside any of the small fixed neighborhoods of $u=0$ by the pre-pole relation and a choice entering the right petal. Koebe then gives
$$
 \sum_\alpha |R_\alpha'(0)|^2\lesssim1,\qquad
 m\left(\bigcup_\alpha R_\alpha(D(0,Cs))\right)
      \lesssim s^2\sum_\alpha |R_\alpha'(0)|^2\lesssim s^2 .
$$
The union contains the required $V_i(T,O)$. At each fixed $m$ the $f^m$ image need not be one common inverse chart. Use injectivity on the union of the $W_i(T,O)$ for $m_i=m$, by the half-core uniqueness of the last $m-1$ exterior inverses and the unique small first root. The derivative lower bound there and bounded overlap of the test images give
$$
 \sum_{i:m_i=m,\ \kappa_i\le s} |\partial_v W_i(T,0)|^2
                  \lesssim \delta^4 e^{-2cm\delta}s^2 .
$$
Submean in $T$ and summation prove (40). Its useful stronger consequence is
$$
           \sum_i d_i^2\kappa_i^{-p}\lesssim_p \delta^3
                                      \quad(0\le p<2),              \tag{B}
$$
by dyadic summation. At $p=2$ the same argument costs a logarithm.

**Local submean and disjointness.** With the larger repeat rule $D(0,2r)$, any change must have a different inverse germ from $i$. The images of $W_i(D(0,r/4))$ and $W_j(D(0,\kappa_i/2))$ are disjoint. For $n_i<n_j$ this uses the $r/2$ intermediate margin on $j$. For $n_j<n_i$ it uses the definition of $\kappa_i$. Equal lengths would give identical germs by inverse uniqueness, first at that parameter and then as holomorphic germs in both variables. Koebe gives $|\partial_v W_j(T,0)|\lesssim S^2/\kappa_i$ at the possible parameters, since $Y=W_i(T,u_1)$ and the input to $j$ is $Y+u^2$. The failure itself implies $S^2\gtrsim b'r$. A family in the bin has parameter diameter $O(b'S)$, and $b'/S$ is bounded and small. On the double of its enclosing submean disk the derivative changes by $O(\delta b'S)$ by Cauchy and the centers $W_j(t,0)$ still lie within $O(S^2)$ of the reference $Y(T')$. The factor $r$ in the terminal displacement is absorbed by $\kappa_i$. Bounded overlap on test disks, followed by submean, gives the squared extension bound
$$
 \Phi_i(S)\lesssim
 \min\left\{\frac{\delta^3}{S^2},\
   S^2+\frac{\delta^4}{S^2},\ \frac{S^2}{\kappa_i^2}\right\}.         \tag{C}
$$
It really is important here to localize in the moving parameter. At $T_*$ alone an $O(\delta^2)$ motion error can hide a much smaller scale.

The radial argument of (41) works as stated for the weaker bound. The first small input $O(\delta)$ at the witness forces $h_{m_j}=O(\delta)$, including the trivial phase, so the small denominator is uniformly excluded over the continuation. At common parameter $T'$, comparison with $\tau/(1-\zeta^{m_j})$ gives an interval of width $O(S^2/\delta+\delta L_\delta)$ for $|\zeta|^{m_j}$ by the chord difference of the reciprocals. For $w=|\zeta(T')|$ one has $|\zeta(t)|^{2m}\le w^m$ on the whole submean disk, and the $m$-group costs $O(\delta^4 w^m)$ by the union argument. End effects of the telescoping sum cost $O(1)$ in $\sum w^m$. This confirms the stated result. Section 7 below recovers an interval of width $O(S^2/\delta+\delta)$ for adjusted moduli.

**The original §13.** The proof of (43) is sound. In the direct case $H'\lesssim\delta^3$ and the cutoffs $\delta^{2\pm1/10}$ give the claimed $\delta^{1/5}$ by the diameter and the arbitrary extension bound. At distinct germs the disjointness argument only needs the location of $Y$ inside $W_i(D(0,r/4))$ and the current input $Y+v^2$. At the same germ with $b'>\delta^{2+2/10}$ one obtains $|v'-u_1|\lesssim\delta^{8/5}=o(S)$, and the squared cost $O(\delta^{-1/5})$ is offset by the next $O(\delta)$ extension. The smaller $b'$ gives $O(\delta^{1/5})$ directly. A large change preceded by a repeat uses the last repeat bin once and sums the previous repeated prefixes by their geometric total. A tile cannot restart at such a large bin because its modulus is $O_A(b')$. Thus the three types exhaust the possible large changes.

## 6. A shorter derivation of (44) from §4 alone

Keep the original §4 rule with $D(0,r/4)$. Write $\Phi(S)$ for the right side of (16), up to a constant. The sum over dyadic $S$ is $O(\delta^{3/2})$. For arbitrary extensions at a visit of size $U$ and incoming comparison $H\lesssim\delta^2$, $H\ll U$, the analogous estimate from (6) is
$$
 \Psi(U)=C\min\{\delta^3/U^2,\ U^2+\delta^4/U^2\}.
$$
The latter single-step estimate still holds below the standard terminal threshold when $H\ll U$ permits absorption. To see it, compare the possible centers $W_j(T_*,0)$ to the reference $Y(T')$. The diameter $O(HU)$, the motion $O(\delta^2)$ and the terminal variation $O(\delta^2r)$ put them in a disk of radius $C(U^2+\delta^2)$. The resulting new comparison must separately be small enough before using the usual terminal estimate.

Initial $|u_1|>r/100$ is already handled by §4 at cost $O(\delta^9)$ altogether. For the rest, changes in bins $S<\delta^{3/2}$ cost $O(\delta^2)$ in squared extension factors by summing $S^2/\delta$ from (16). It suffices at $S\ge\delta^{3/2}$ to gain $\delta^{1/2}$ in addition to the $O(\delta^{3/2})$ sum. A restart from an escape tile has $|u|\lesssim_A b'\ll\delta^{3/2}$. If there has been an expanding repeat since the restart, its last bin $U$ satisfies $U^2\gtrsim b'\delta^{3/2}$ by the two-sided growth comparison. Summing $(Cb'/U)^2$ only on these bins gives $O(b'/\delta^{3/2})=O(\delta^{1/2})$. All earlier repeated prefixes have geometric total.

Consider a direct change from $|u_1|\asymp S$ with $S\ge\delta^{3/2}$. Denote its new comparison by $H'$. Then
$$
               H'\lesssim b'\delta^2/S\lesssim\delta^{5/2}.
$$
We will cover the rest at cost $O((H')^2\delta^4\delta^{1/2})$.

* At $|v|\le\delta^{9/4}$ use the diameter immediately. At $|v|\ge\delta^{7/4}$ sum $\Psi(U)$ for these $U$ to get $O(\delta+\delta^{1/2})$, and then use the ordinary terminal estimate.
* In the intervening bins $U\asymp|v|$, $H'\ll U$. For the next germ $j'\ne i$ the local disjointness argument gives squared cost $O(U^2/\delta)$ as in §13, summing to $O(\delta^{5/2})$.
* For $j'=i$, split **per bin**. If $b'\le C_0 U^2/S$, the squared factors $(Cb'/U)^2$ sum to at most $C\delta^{7/2}/S^2=O(\delta^{1/2})$. Otherwise subtract $W_i(T,v')-W_i(T,u_1)=v^2$ and apply two-point distortion, which gives $|v'-u_1|\le C U^2/b'\le S/2$ for fixed large $C_0$. Thus $|v'|\asymp S$. The squared factors on these bins sum to at most $C\delta^{-1/2}$ and the new comparison is $O(\delta^{9/4})$. At $v'$ an arbitrary extension has squared sum $O(S^2+\delta^4/S^2)=O(\delta)$, since $\delta^{3/2}\le S\lesssim r$. The ordinary terminal estimate now applies.

All sector counts are bounded. In the last step only boundedly many bins at the known scale $S$ are used. The equality of germs there is tested against $i$, irrespective of the first change germ. This even allows the original convention in which a change can have the same germ as $i$. After multiplying by the squared restart costs $O_A((b')^2)$ and by $\delta^4$, then summing $\sum_i(b')^2\lesssim\delta^3$, one obtains (44). No estimate from §12 is needed.

## 7. Refining the length restriction and summing with a weight

Hereafter use the enlarged repeat rule of §12. For any possible change branch $j$ at a common parameter $T'$ the first-excursion endpoint is bounded, and its earlier exterior positions satisfy the same margin as before. No matching of the later prefix is needed for the following uniform refinement of (41). Put
$$
 c_T=q/T_*^2,\qquad B_m=\log(1+\min(m,\delta^{-1})),\qquad
                   A_m=\zeta^m(1+c_T\delta B_m)
$$
at $T'$. Then
$$
                   W_j(T',0)=\frac{\tau}{1-A_{m_j}}+O(\delta^2).
                                                                    \tag{D}
$$
Indeed put $Y'_l=(X_{ql}-1)/\tau$ on this exterior inverse flight up to the smaller of $\lfloor(m-1)/q\rfloor$ and $\lfloor c_2/\delta\rfloor$. The uniform size bounds in §3 used only the bounded endpoint and half-core margin. The same expansion of the scaled return gives
$$
 Y'_l-Y'_{l-1}=-T_*-(Y'_l)^{-1}+q\delta Y'_l+O(\delta),
 \qquad
 Y'_l=-lT_*+O_R(1+\log(2+l)+\delta l^2).
$$
Consequently the trivial-phase logarithms in $p_0/\zeta^m$ equal $c_T\delta/l$ up to $O_R(\delta\log(2+l)/l^2+\delta^2)$, with a fixed initial segment costing $O_R(\delta)$. The other phases and the far tail cost $O_{c_2}(\delta)$. The harmonic sum differs from $B_m$ by a bounded amount, including when there are no complete blocks. Exponentiating gives $p_0=\zeta^m(1+c_T\delta B_m+O(\delta))$. The possible $m_j$ have $|1-\zeta^{m_j}|\gtrsim1$, as checked in §5. Solving the small-root equation proves (D).

For $w=|\zeta(T')|$ let $w_m=|A_m|$. Then $w_m\asymp w^m$, and for all $m$ beyond a fixed $M$,
$$
                      w_m-w_{m+1}\asymp\delta w^m .
$$
Indeed $1-w=\delta+O(\delta^2)$ and the consecutive changes in $|1+c_T\delta B_m|$ are bounded by $C\delta/(1+m)$. By (D) and $|W_j(T',0)-Y(T')|\lesssim S^2$, all possible $w_{m_j}$ lie in an interval of length $O(S^2/\delta+\delta)$. Here all the comparison points have modulus $\gtrsim\delta$, which is enough for the two-point reciprocal estimate. The telescoping sum, including an overshoot $O(\delta)$ and the finitely many $m<M$, gives
$$
             \sum_{\text{possible }m}w^m\lesssim S^2/\delta^2+1.
$$
As in §5, the grouped packing and local submean bound at length $m$ costs $O(\delta^4 w^m)$ in squared derivatives. Hence
$$
                    \Phi_i(S)\lesssim\delta^2+\delta^4/S^2.          \tag{E}
$$
The important use of (E) is for $S\ge\delta$.

Throughout, $\Phi_i(S)$ may be taken as a universal constant times the minimum of the bounds in (C) and (E), valid for every preceding prefix and current sector. Then
$$
     \sum_S\Phi_i(S)\lesssim\delta^{3/2},\qquad
     \sum_S\Phi_i(S)\frac{b'}S\lesssim \delta^3\kappa_i^{-3/2}.       \tag{F}
$$
The first is (16) since $\kappa_i\gtrsim\sqrt\delta$. For $S\ge\delta$ use (E) and $b'\lesssim\delta^2$, giving $O(\delta^3)$ after summing $\delta^4/S$. For $S\le\delta$ the bound is at most $C\min(S^2/\kappa_i^2,\delta^4/S^2)$. Multiply by $\delta^2/S$ and sum on either side of $S=\delta\sqrt{\kappa_i}$. Both sides give $O(\delta^3\kappa_i^{-3/2})$. This is integrable over initial indices by (B).

## 8. Proof of the stronger change bound (A)

Use the same comparison accounting as in §4 of Uniform. Costs below refer to *squared extension factors*, before multiplying by the square of the incoming comparison and by the ordinary terminal area factor $\delta^4$. Absolute constants can absorb fixed sector and neighboring bin counts.

### 8.1. Small initial visit and a preceding repeat

Suppose $|u_1|\le r/100$. At a change of size $S$, failure of the repeat rule gives $S^2\gtrsim b'r$. In particular
$$
           \alpha=\frac{b'}S
                 \lesssim\min(\delta^2/S,\ S/r)\lesssim\delta^{3/4}. \tag{G}
$$
A restart from an escape tile has modulus at most $2A^2 b'$, too small for this failure since $b'\ll r$. If at least one expanding repeat precedes the change after the restart, its last bin $U$ satisfies $U^2\gtrsim b'S$. For each fixed prospective $S$ sum the last squared repeat factors $(Cb'/U)^2$ on these bins to obtain $O(b'/S)$. All earlier repeated prefixes have geometric total. Thus the whole cost of these changes after the initial comparison is at most
$$
            C\sum_S (b'/S)\Phi_i(S)
                       \lesssim \delta^3\kappa_i^{-3/2} .
$$
The $(b')^2$ restart cost will be included at the end. Each comparison immediately after a change is small enough for the ordinary terminal bound.

### 8.2. Small initial visit and a direct change

Here $S\asymp |u_1|$. After the change on branch $j$ the new comparison at $v$ is $H'\lesssim\delta^2\alpha$. The remaining itinerary has cost at most
$$
                           C(\alpha+\delta^{3/2}).                  \tag{H}
$$
To see this, stop immediately for $|v|\le U_c=\delta^2\sqrt{\alpha}$ by the diameter estimate, costing $O(\alpha)$. In bins $U\asymp |v|\ge U_c$ one has $H'/U\lesssim\sqrt\alpha\ll1$ and the next comparison is at most $C\delta^2\sqrt\alpha$, even when $U_c\ll\delta^2$.

Take the next smaller-threshold visit $v'$ on a germ $j'$. For $j'\ne i$, $W_{j'}(D(0,2r))$ misses $W_i(D(0,r/4))$ by the two margins. The input $Y+v^2$ lies at distance $|v|^2$ from $Y=W_i(T,u_1)$. As in (15)–(16), one obtains squared extension cost
$$
             C\min\{\delta^3/U^2,\ U^2+\delta^4/U^2,\ U^2/\delta\}
$$
by local submean on disks of radius $O(H'U)$. This uses only $H'\ll U$ and disjointness. It sums to $O(\delta^{3/2})$.

For $j'=i$ the factor is bounded by $Cb'/U$ by (7) at the actual parameters. Split according to $b'\le C_0 U^2/S$ for fixed large $C_0$. On these bins sum
$$
            C\min\{(U/S)^2,(b'/U)^2\}
                             \quad\text{to get }O(b'/S)
$$
by splitting at $U^2=b'S$. Otherwise, $|v'-u_1|\le C U^2/b'\le S/2$ by the same distortion as in §6. Thus $|v'|\asymp S$. Take one further smaller-threshold visit on germ $j''$ ending at $v''$. The new incoming comparison $H''$ at $v'$ satisfies $H''\lesssim H'b'/U\lesssim b'\sqrt\alpha$, hence $H''/S\lesssim\alpha^{3/2}\ll1$. This suffices even at $S$ below the usual stopping scale.

Use the two identities
$$
      W_j(T,v)=Y(T)+u_1^2,\qquad
      W_{j''}(T,v'')=Y(T)+(v')^2.
$$
By (5), the variations from moving to $T_*$ and replacing the terminal inputs by zero cost $O(\delta^2)$ in total. Thus all possible $j''$ satisfy
$$
       |W_{j''}(T_*,0)-W_j(T_*,0)|
                         \lesssim \delta^2+S U^2/b'.
$$
The second bound in (6) now gives a squared extension sum at $v'$ of at most
$$
                      C(\delta^4/S^2+U^4/(b')^2).
$$
The individual comparison after that extension is at most $C H''\delta^2/S\lesssim\delta^2\alpha^{3/2}$, enough for the ordinary terminal bound. Multiplying the last display by $(Cb'/U)^2$ and summing over $U\gtrsim U_c$, $U^2\lesssim b'S$ gives
$$
        C\left(\frac{(b')^2\delta^4}{S^2 U_c^2}+b'S\right)
                     \lesssim \alpha .
$$
The upper restriction on $U^2$ follows from the current large-$b'$ case. This proves (H). By (F) the direct changes therefore cost at most $C\delta^3(1+\kappa_i^{-3/2})$ before the initial and terminal factors.

### 8.3. Large initial visit

Suppose $r/100<|u_1|\le10r$. After an arbitrary next smaller-threshold visit $v$ on germ $j$, the squared extension sum is $O(\delta^3/r^2)=O(\delta^2)$, and $H'\lesssim b'\delta^2/r\lesssim\delta^{7/2}$. We need a further gain of $\delta$. Here the radius for the visit *after* $v$ will be $100r$. Allow starts up to $100r$ in the smaller-threshold collection as well. This changes only fixed constants in §1. The finite prelude still maps into $|w_0|\lesssim\delta$, the new intermediate margin for a $100r$ terminal rule is $50r$, and the ordinary attracting orbit has infinitely many such visits by the existing smaller-threshold result. The initial branches themselves retain their $10r$ rule.

Stop at $|v|\le \delta^{5/2}$ by diameter, gaining $\delta$. For remaining bins $U\gtrsim\delta^{5/2}$, $H'\ll U$ and the next comparison at $v'$ is at most $C\delta^3$. Take this next visit with threshold $100r$.

* If $|v'|\ge r$ the extension to it costs in total $O(\sum_U(U^2+\delta^4/U^2))=O(\delta^{-1})$. Its subsequent arbitrary smaller-threshold extension costs $O(\delta^3/r^2)=O(\delta^2)$ from the bounded number of bins for $|v'|\asymp r$. The product is $O(\delta)$.
* If $|v'|<r$ and $j'\ne i$, the images $W_i(D(0,20r))$ and $W_{j'}(D(0,2r))$ are disjoint. Indeed the earlier terminal time would contradict the other intermediate margin, respectively $50r$ on $j'$ or $5r$ on $i$. For equal lengths use inverse uniqueness. Now $Y$ lies in the former image even for this large initial visit. The local submean argument in §8.2 applies again and costs $O(\delta^{3/2})$.
* If $|v'|<r$ and $j'=i$, use the same per-bin split as in §8.2 with $S\asymp |u_1|\asymp r$. The small-$b'$ bins cost $O(b'/S)=O(\delta^{3/2})$. Otherwise $|v'|\asymp S$ and another arbitrary smaller-threshold extension costs $O(\delta^2)$. The preceding squared factors $(Cb'/U)^2$ sum to $O(\delta^{-1})$ since $U\gtrsim\delta^{5/2}$. Their product is $O(\delta)$.

All resulting comparisons are small enough for the ordinary terminal estimate. This proves the required further gain at a large initial visit.

### 8.4. Total

The initial and restart comparison squares per branch cost $O_A((b')^2)$, including the summed escape tiles. Ordinary terminal continuation costs the area factor $O(\delta^4)$. The bounds in §§8.1–8.3 and (B) give
$$
  m\{\text{changes}\}
     \lesssim \delta^4\sum_i (b_i^0)^2
                        \delta^3(1+\kappa_i^{-3/2})
     \lesssim \delta^{10}.
$$
The estimate is unchanged under the bounded Jacobian to the $b$ plane. This is (A). It uses the original freedom to cover parameters by outer area, including the indefinitely nonterminal part covered by the geometric tail of §4. It applies without a period restriction.

## 9. An exact common branch set and a stronger unexpanded convolution

There is an additional way to use (A). One can separate the $O(\delta)$ error within the approximation of the single-return weights in (45) from the error in factoring out the whole polynomial period sequence. I obtain the following uniform statement. For each initial branch use precisely the coefficient in (10), and set
$$
 \mathcal C_i=\left|\frac{2T_i l_i^2}{(1-\delta)E_i'(T_i)}\right|^2,\qquad
 A_N=\sum_{i:N_i=N}\mathcal C_i .
$$
Then
$$
            m_n=\sum_{N\mid n} A_N a_{n/N}+O(\delta^{10})            \tag{I}
$$
uniformly in $n$. One can omit the branches with exceptional remainders and hence use only $N=q(k+J)+\ell$ in this formula. The $A_N$ here are true local branch weights, with no cutoff on $d$ and no flight asymptotic substituted.

### 9.1. The angle barrier in the reverse direction

Suppose at a sufficiently small $\delta$ a marked second-attractor parameter has $|T-T_*|<C_0\delta$ and the angle of Flights §6 at the first step from $Y$ lies near $\omega^{1-\ell}$, $\ell\ne0$. The conclusion of that section also works from this starting point towards the radial endpoint. To see this, continue its attracting bidisk label at fixed open-disk multiplier $w$ as $\delta'$ decreases. Follow the bounded unmarked fixed multiplier $\nu$ in the local normal form, so $\lambda\nu=1-\tau^2$ and $T$ lies in the local square-root chart at $T_*$. This choice is possible until the first exit because the unmarked multipliers are distinct and while in this chart one is bounded and the other has size comparable with $(\delta')^{-2}$. A putative obstruction at $\delta'>0$ strictly inside the disk is excluded by continuation of the attracting bidisk and the local inverse formula for $T$, with $\tau^2\ne0$ there.

While $|T-T_*|\le C_0\delta'$ the free critical orbit is attracted to the second cycle. Its first step $x_1$ from $Y$ cannot equal zero or infinity. The angle $\Theta(x_1)$ is continuous and remains in the same arc, since the finite collection of arcs of radii $O(\delta'\log(1/\delta'))$ is disjoint for all these $\delta'$. On the moving boundary the estimate $|Y/\tau|\gtrsim C_0$ forces the arc near $\omega$, a contradiction for sufficiently large $C_0$. Thus $T\to T_*$ as $\delta'\downarrow0$. The same argument along paths in the open multiplier disk at fixed $\delta'$ keeps every multiplier on that label in this local disk and arc. In particular the endpoint is constant over the label.

For identification with the prescribed multiplier choice in [Root motion](RootMotion.md), $2-\lambda-\nu\to|1-\omega|^2>0$ makes the other multiplier $\mu$ of order $(\delta')^{-2}$. If that were the chosen multiplier, its Cayley coordinate $S$ would satisfy $1-S=O((\delta')^2)$, violating the Harnack lower bound on $\Re(1-S)>0$ at this fixed $w$ on this fixed label. Hence the chosen multiplier is the bounded one. For $\phi=1/\nu$ one has $\phi(\lambda)=\lambda+O((\delta')^2)$ along this radius, so passing to the limit in Schwarz–Pick gives the boundary point inequality of Root motion §1 at $\omega$, the unique distinguished root. The formula for $b$ gives $b_*=T_*^2$, and (12) of Flights gives phase $\ell$ by the disjoint arcs. No lower Harnack constant uniform over growing periods is used.

Apply this to every inserted attracting polynomial label of every witnessed initial branch, including $d>H$. At the witness the initial flight has $m_i\equiv\ell\bmod q$. The continued inverse at the inserted parameter still has a bounded terminal $y$ position after these $m_i$ steps and the half-core exterior margin at all intervening positions. The angle estimate of Flights §6 works with that half core after fixing $R$ sufficiently large. Thus $\Theta(x_1)$ is within $O(\delta\log(1/\delta))$ of $\omega^{1-m_i}$ on the inserted parameter. A literal first entry at the same radius $R$ is unnecessary. Also these parameters lie in the required disk by (7) and the bound on $|T-T_i|$. For room at its edge use the confinement constant of the original witnesses strictly smaller than the enlarged barrier constant. Therefore every inserted attracting label is included in $m_n$ at the appropriate period.

Different inserted families are disjoint. At each such parameter the first $r$-visit occurs precisely at $N_i$, since the intermediate margin is $5r$ and the terminal position is $O(b')$. At the same $N_i$ inverse uniqueness identifies the germ. This argument allows the first $10r$-visit to move slightly on continuation. Conversely every parameter of $m_n$ in the bounded polynomial locus on its actual initial branch is included by §2 of Uniform. Consequently the area left over after counting the disjoint inserted families is nonnegative and bounded in sum by (A).

### 9.2. The first variation of the charts has only two common directions

Use $f=p+z^2$ temporarily. At $(T_i,0)$ put
$$
 \beta_i=\frac{(W_i)_{vv}}{2l_i},\qquad
 \sigma_i=\frac{(W_i)_{Tv}}{E_i'(T_i)},\qquad
 t_i=-l_i\beta_i,\qquad s_i=-l_i\sigma_i.
$$
Koebe and Cauchy give $\beta_i=O(1)$ and $\sigma_i=O(\delta)$. On any fixed sufficiently large bidisk, the normalized return of (8) has the more specific expansion
$$
             P_p(z)=f+t_i f^2+s_i p f+O((b')^2).                    \tag{J}
$$
Indeed $E_i''=O(1)$ by Cauchy on $\partial_T W_i$, so $T=T_i+l_i^2p/E_i'(T_i)+O((b')^4)$. On the central parameter subdisk $(W_i)_{TTv}=O(1)$ and $(W_i)_{Tvv}=O(\delta)$ by (5), Koebe and Cauchy. Thus
$$
 \frac{(W_i)_v(T,0)}{l_i}=1+l_i\sigma_i p+O((b')^3),\qquad
 \frac{(W_i)_{vv}(T,0)}2=l_i\beta_i+O(\delta(b')^2).
$$
The remaining $v$-Taylor terms in the inverse equation for $v=l_i z'$ cost $O((b')^2)$ after dividing by $l_i^2$, uniformly by Koebe and (7). This gives $f=z'+l_i\sigma_i p z'+l_i\beta_i(z')^2+O((b')^2)$, proving (J).

To justify the resulting uniformity over $h$, take the direct sum Hilbert space of the multiplier derivative charts as in the proof of (9), grouped into vectors by period. First use the fixed family $f+t f^2+s p f$. On a small fixed bidisk of $t,s$ the hypotheses for degree-one straightening and the absolute Hilbert norm bound apply as in §2. Thus the chart vector is
$$
                  F_0+tF_1+sF_2+O((|t|+|s|)^2)
$$
in Hilbert norm. One may label components by straightening to the same polynomial components. Equivalently, use the holomorphic derivative vectors on the small coefficient disk, whose labels are fixed by continuation from the polynomial family. Each coordinate is holomorphic, the norm is locally bounded by disjointness, and the Hilbert-valued expansion follows by Cauchy. To include the remainder in (J), add a third coefficient multiplying the uniformly bounded remainder divided by $(b')^2$. This term preserves the marking at zero since every term in (J) has zero derivative there. On a fixed smaller coefficient disk the same argument applies uniformly, and evaluating the third coefficient at $(b')^2$ changes the norm by $O((b')^2)$. The vectors $F_1,F_2$ at zero are common to all $i$.

With the inner product linear in the first variable let $u_h=\langle F_{1,h},F_{0,h}\rangle$ and $v_h=\langle F_{2,h},F_{0,h}\rangle$. By Cauchy–Schwarz,
$$
 \sum_h(|u_h|+|v_h|)<\infty,\qquad
 a_{i,h}=a_h+2\Re(t_i u_h+s_i v_h)+r_{i,h},\qquad
                    \sum_h|r_{i,h}|\lesssim (b')^2 .
$$
For example the second direction can also be checked by conjugating $(1+sp)(z^2+p)$ by $z\mapsto(1+sp)z$. This gives $z^2+(1+sp)^2p$ and hence $v_h=-4\int_{M_h}p\,dm(p)$ for the union $M_h$ of attracting components of period $h$.

The $b$-Jacobian in (10) has relative variation $O((b')^2)$ since $T-T_i=O((b')^2)$ and $E_i''$ is bounded. After multiplication by $\mathcal C_i$, the chart and Jacobian remainders for all $h$ sum to $O((b')^6)$ per $i$. Summed over all initial indices this is $O(\delta^{11})$ by (5)–(6). At each fixed $N$,
$$
 \sum_{i:N_i=N}\mathcal C_i(|t_i|+|s_i|)
     \lesssim \sum_{i:N_i=N}(b')^5
     \lesssim\delta^6 \sum_{i:N_i=N} d_i^2
     \lesssim\delta^{10}
$$
by (17). For a given $n$, sum these contributions with the common $\ell^1$ weights $|u_{n/N}|+|v_{n/N}|$ over $N\mid n$. This bounds the first variations by $O(\delta^{10})$ uniformly, with no divisor loss. Together with §9.1 and (A) this proves (I). The omission of exceptional remainders costs at most $C\delta^7\sum_i d_i^2=O(\delta^{10})$ in total by (18) and (6). Congruence of the remaining $N$ follows from §5 of Uniform.

### 9.3. Prime period isolation

For $\ell=1$, $1\le h<q$ and primes $p\equiv1\bmod q$ tending to infinity, the divisor argument in §14 of Uniform leaves only $N=p$ after omitting exceptional remainders. Denote its unexpanded remaining weight by $\widetilde A_p$. At $\delta=u/p$ for a fixed $u>0$, (I) gives
$$
          m_{hp}=a_h\widetilde A_p+O(\delta^{10}),\qquad
          m_p=a_1\widetilde A_p+O(\delta^{10}).
$$
The leading law shows $m_p\asymp_{q,u}\delta^8$ since $S_\infty>0$ and $K_\xi(u)>0$. Hence
$$
                     \frac{m_{hp}}{m_p}
                   = \frac{a_h}{a_1}+O_{q,u}(\delta^2).
$$
The benefit here is that the entire unknown flight weight cancels. This is still an asymptotic period-isolation statement, without a finite evaluation of the sum of the polynomial areas.
