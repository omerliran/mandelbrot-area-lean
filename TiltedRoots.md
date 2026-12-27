# An affine change that isolates the parameter root sum

Informal proof, December 27. The [matched dynamical sums](DyadicTipRoots.md) near $-2$ imposed no equality of the starting point and the parameter. One can impose that condition in the return map by changing the parameter by a vanishing multiple of the starting point. We give both limiting constants. The comparison shows why ignoring this small coefficient in the root sum would give a wrong answer.

Use $f_c(z)=z^2+c$, $P_i(c)=f_c^i(c)$, $dm=dA/\pi$ and $a=m(M)$. Let $b=b_n$ be the **second smallest real root** of $P_n$. Set
$$
       p=n+1,\qquad r=P_n'(b),\qquad J=(f_b^n)'(b),\qquad
       c_s(z)=b+s z/r,\qquad s=0,1 .
$$
The parameters $b,r,J$ are real algebraic and $r,J$ tend to positive infinity. In each orbit the value $c_s(z)$ is held fixed once the starting point $z$ is chosen. Put
$$
       E_s=\{z:(f_{c_s(z)}^i(z))_{i\ge0}\text{ is bounded}\}.
$$
Then
$$
       \boxed{\qquad
       J^2 m(E_0)\to 3/2,\qquad
       \mathbf1_{J E_1}\to\mathbf1_M\ \text{in }L^1(\mathbb C,dm).
       \qquad}                                                       \tag{1}
$$
In particular the second normalized area tends to $a$. These conclusions persist for finite orbit tests and give the following algebraic root comparison.

Use $k=n^2$, $D=2^k$, $Q_s(z)=f_{c_s(z)}^k(z)$ and for a monic polynomial of degree $D$ put
$$
    V(Q,T)=\max_{0\le i<D,\ i\in\mathbb Z}
                         \sum_{Q(z)=T+i}|z|^2,\qquad
    W(Q)=V(Q,D^2)-V(Q,D)
$$
with multiplicities. Then
$$
     \boxed{\qquad
       \frac{J^2 W(Q_0)}{2\log D}\to\frac32,\qquad
       \frac{J^2 W(Q_1)}{2\log D}\to a,\qquad
       \frac{3 W(Q_1)}{2 W(Q_0)}\to a .\qquad}                      \tag{2}
$$
Each maximum can instead use **one** target chosen by a finite critical-value test in §6. This avoids assuming that the shifted roots are all regular for the varying mark. In particular the last limit in (2) uses algebraic inputs only, with no logarithm. We do not know a finite evaluation of this limit.

## 1. The two scales

Let $\epsilon=2^{-n}$. By [TipMass §3](TipMass.md#3-the-centers-that-carry-the-mass) we have, locally uniformly for complex $t$ and each fixed integer $j$,
$$
   P_{n+j}(-2+\epsilon^2 t)\longrightarrow
                        Y_j(t)=2\cos(2^j\sqrt{2t/3}).
$$
Thus the second smallest real root exists for large $n$ and has the following data, by the first two simple zeros of $Y_0$ and the absence of roots to the left of $-2$:
$$
 \begin{gathered}
   b=-2+\epsilon^2(u+o(1)),\quad u=27\pi^2/8,\qquad
   \epsilon^2r\to A=4/(9\pi),\qquad \epsilon^2J\to B=2/(3\pi).
 \end{gathered}                                                     \tag{3}
$$
In particular for $|z|\le4$ the two parameters are in a compact rescaled annulus, since $uA=3\pi/2>4$. With $\Delta=1/(rJ)$, the [return estimate in TipMass §4](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape) is
$$
           T_{n,w}(Y):=J f_{b+\Delta w}^p(Y/J)
                             =Y^2+w+o(1)                            \tag{4}
$$
locally uniformly in $(w,Y)$, hence with derivatives as well. At $z=X/J$ we have $c_s(z)=b+\Delta sX$. Thus for $s=1$ the limiting return map starts at $X$ and uses parameter $X$. Local convergence alone does not imply (1). A point could return much later, or another preimage of zero might contribute.

We prove (1) simultaneously for $E_s$ and the outer tests
$$
                 F_s=\{z:|Q_s(z)|\le D^3\}.
$$
All of these sets are in $|z|\le4$ for large $n$, and $E_s\subset F_s$. Indeed for $|z|\ge4$ the first step has modulus at least $|z|^2/2$ and this growth continues. For $|z|\le4$ every entry of a bounded orbit has modulus at most three. In the finite test all entries up to time $k-O(\log k)$ have modulus at most three, since once three is exceeded repeated squaring with the factor $1/2$ suffices. Through time $N=k-O(n+\log k)$ we also have
$$
                          |\Im z_i|\le C\epsilon .                   \tag{5}
$$
Here $z_i=f_c^i(z)$, $c=c_s(z)$. Use the comparison $|H(f_c(v))-2H(v)|\le C\epsilon$ for
$H(v)=\operatorname{arccosh}((|v-2|+|v+2|)/4)$ from [TipMass §1](TipMass.md#1-the-orbit-is-forced-to-visit-a-very-small-disk), working backward through at least $n$ bounded steps. In particular the estimates also apply when we restart after any fixed number of blocks of length $p$, leaving $n^2-O(n+\log n)$ available steps.

## 2. Finite itineraries and the first visit

We give the quantitative estimates used both initially and after a restart. Choose large fixed $B_0$, and call an entry small if $|z_i|\le B_0\epsilon$, deep if $|z_i|\le L\epsilon^2$ for a larger fixed $L$. Stop at the first deep visit, or at time $N$ without one. Group points by the lengths of their ordinary blocks, the signs of the real parts at ordinary entries, and one of four sectors of width $\pi/2$ at each nonterminal small entry. Boundaries can be allocated to either neighboring cell. Empty ordinary blocks at the beginning or end are allowed. The following product bounds hold for two points in the same cell, with entries $z_i,\tilde z_i$. Write $\lambda>\sqrt 2$ for a fixed constant.

* On the initial ordinary block of length $l$ ending at a small entry, the product of $|z_i+\tilde z_i|$ is at least $c_0\lambda^l$. A partial product of length $j$ has lower bound $c_0\epsilon\lambda^j$, also valid when stopping without a small entry.
* Immediately after a small entry the orbit starts within $C_{B_0}\epsilon^2$ of $-2$. A block from such a start ending at a small entry has length $m_0+j$, $m_0=n-C_{B_0}'$, $j\ge0$, with the first $m_0$ signs forced. Its product is at least $c_0\epsilon^{-2}\lambda^j$. Partial products of length $i$ are at least $c_0\lambda^i$ even in an unfinished block. All these bounds hold also for a prescribed start within $C_{B_0}\epsilon^2$ of $-2$ as long as (5) and boundedness hold.

For verification, with $\beta$ the fixed point near two and $\delta(v)=|v^2-\beta^2|^{1/2}$ use
$$
         |2v|\frac{\delta(v)}{\delta(f_c(v))}
                         =\frac{2|v|}{|v^2+c+\beta|^{1/2}} .
$$
The corresponding cross-multiplied inequality remains valid at zeros. The right hand side is at least $1.9$ on ordinary entries for large $B_0$ since $|c+\beta|=O(\epsilon^2)$. The estimates for the two points multiply by geometric mean, with loss at each step at most a cosine factor as in [TipMass §2](TipMass.md#2-a-summable-estimate-over-all-itineraries), since their arguments are within $\arcsin(C/B_0)$ of the same real half-axis by (5). At an endpoint of modulus at most $3/2$ the terminal metric factor is bounded below. Otherwise use this estimate through the last index with modulus at most $3/2$, then one factor at least $2B_0\epsilon$, and the subsequent factors at least three, on each orbit separately. If there is no such index all factors are at least three. This proves the initial bounds. Starting near $-2$ gains $\epsilon^{-1}$ from the initial metric factor, canceling the possible partial loss. In addition the first $m_0$ entries are close to the orbit $-2,2,2,\ldots$ by the quadratic error estimate in [CollisionDeterminant §7](CollisionDeterminant.md#7-a-lower-bound-on-what-remains) with a larger initial constant. Their metric factors and cosines give $2(1-O_{B_0}(\epsilon^2))$ per step. This supplies the other $\epsilon^{-1}$ in the completed block estimate. At a nonterminal small entry the sector condition gives $|z_i+\tilde z_i|\ge L\epsilon^2$.

For the initial comparison write $a_i=\prod_{h<i}(z_h+\tilde z_h)$. The exact difference formula is
$$
  z_i-\tilde z_i=(z-\tilde z)a_i
                  \left(1+\frac{s}{r}\sum_{h=1}^i a_h^{-1}\right).
$$
The first partial sum costs $O(1/\epsilon)$ before multiplication by $s/r=O(\epsilon^2)$. Through the $v$-th nonterminal small entry, $v\ge1$, the product is at least $c_0\epsilon^2(c_0 L)^v$ after possibly reducing $c_0$. Partial bounds on the next block give a total correction after multiplication of at most $C\sum_{v\ge1}(c_0 L)^{-v}$. Hence the bracket stays at least $1/2$ in modulus for large fixed $L$.

Suppose the terminal visit is deep and there were $v\ge0$ earlier small visits. With $l$ initial ordinary steps and later ordinary lengths $m_0+j_1,\ldots,m_0+j_v$, the diameter and count are bounded by
$$
       C L\epsilon^2(c_0 L)^{-v}\lambda^{-l-\sum j_i},
                 \qquad 4^v 2^{l+\sum j_i}.                         \tag{6}
$$
Since $2/\lambda^2<1$, summing squared diameters gives $O_L(\epsilon^4)$ in area. The part with $l>l_0$ costs at most $C_L\epsilon^4(2/\lambda^2)^{l_0}$. If the first small entry is larger than $H\epsilon^2$ for $H>L$, the part under that restriction gains a factor $(L/H)^2$ since the first small factor is improved. This argument compares only points satisfying the restriction.

Here are the bounds for the finite cutoff. Without any small visit the squared diameter sum is at most $C\epsilon^{-2}(2/\lambda^2)^N$, by (5) and the initial product bound. With $v\ge1$ small visits but no deep visit, let $h$ be the length of the unfinished ordinary tail, and $b'=l+h+\sum_{i=1}^{v-1}j_i$. Test the first $N$ entries at times $0,\ldots,N-1$ for deep visits and use time $N$ as the final bounded image. With this convention $N=b'+v+(v-1)m_0$. The squared diameter sum at these lengths is bounded by
$$
     C\epsilon^{-4}\left(\frac4{(c_0L)^2}\right)^v
                                          (2/\lambda^2)^{b'}.
$$
Take a fixed $a_0>10\log 2$ and multiply by $\exp(a_0 N/n)$. This costs at most $e^{2a_0}$ per visit and replaces $2/\lambda^2$ by $(2/\lambda^2)e^{a_0/n}$ in each of the geometric series over the $v+1$ free lengths. For sufficiently large fixed $L$ the sum over $v$ still converges uniformly. Removing the factor gives $O_L(\epsilon^{-4}e^{-a_0N/n})=o(\epsilon^4)$.

In particular only a fixed finite number of first entry times, with first small values of size $O(\epsilon^2)$, are needed up to arbitrarily small relative area error.

## 3. A restart estimate

We record a variant starting with an entry $v_0(X)$ within $C_{B_0}\epsilon^2$ of $-2$, with parameter $c(X)$ on a bounded input chart, and the same bounds through $n^2-O(n+\log n)$ steps. Here $X$ denotes a scaled input. For a pair $X,\widetilde X$ let $a_i$ now be the product from $v_0$ through the first $i$ steps. Suppose for some $b_0>0$ the expression
$$
    v_0(X)-v_0(\widetilde X)
       +(c(X)-c(\widetilde X))\sum_{h=1}^i a_h^{-1}                  \tag{7}
$$
has modulus at least $b_0\epsilon^4 |X-\widetilde X|$ for comparisons in one cell up to its endpoint. Only comparisons at a deep visit or at the cutoff are needed. Then the area of the allowed inputs in this chart is at most $C_L b_0^{-2}$, and that of inputs with a first small visit later than $m_0+j_0$ is at most
$$
                  C_L b_0^{-2}\big((2/\lambda^2)^{j_0}+o(1)\big).   \tag{8}
$$
A missing first visit counts as later.

Indeed the output difference is exactly $a_i$ times (7). In (6) the initial length is now $m_0+j_0'$ with only $j_0'$ free signs and the product gains $\epsilon^{-2}$ relative to $c_0\lambda^{j_0'}$. This replaces $C L\epsilon^2$ in the diameter by $C L/b_0$. The unfinished comparison now costs at most $C b_0^{-2}\epsilon^{-8}$ in the squared diameter sum before the factor $e^{-a_0 N/n}$. This includes a last unfinished block or no small visit, by the partial bounds. It tends to zero, proving (8).

We will use two properties of the reciprocal sum in (7). It is uniformly bounded by a constant independent of large $L$. Moreover at a deep visit or a late cutoff it equals
$$
                   -1/3+o(1)+O_{B_0}(1/L).                         \tag{9}
$$
For the first block, fixed initial entries tend to $-2,2,2,\ldots$ and the reciprocal sum tends to $-\sum_{i\ge1}4^{-i}$ by the partial estimates. The rest costs $O_{B_0}(1/L)$ since each completed ordinary block and following nonterminal small step have joint product at least $c_0 L$. One may choose $L$ separately for the restart, including larger values than in §2.

## 4. The other preimages of zero

At each fixed first small time $l$ the possible limiting locations are the simple roots of $f_{-2}^l(z)=0$, namely
$$
    x=2\cos\theta,\qquad \theta=\pi q/2^{l+1},\quad q\text{ odd},
                  \quad0<\theta<\pi .
$$
For $l=0$ this means $x=0$. Write $D_x=(f_{-2}^l)'(x)$, of modulus $2^l/\sin\theta$. Let $z_n$ be the nearby zero of $f_{c_s(z)}^l(z)$, unique by simple convergence. The restriction $|z_l|\le H\epsilon^2$ puts the inputs within $O_{l,H}(\epsilon^2)$ of such zeros. We can use the coordinate $X=Jz_l$ on bounded disks there. The inverse is
$$
           z=z_n+\frac{X}{J D_x}+o(1/J)
$$
uniformly with first derivatives on compact sets. This follows by Taylor expansion and local inversion on a disk of fixed size about the simple zero.

Take $s=1$ and $l\ge1$. We show that for each such disk of bounded $X$, the allowed area in the $X$ plane tends to zero. Start §3 immediately after $z_l$, with
$$
             c(X)=b+z/r,\qquad v_0(X)=c(X)+X^2/J^2 .
$$
On this chart $(c+2)/\epsilon^2\to u+x/A$ and
$$
    \frac{c(X)-c(\widetilde X)}{\epsilon^4(X-\widetilde X)}
                          \longrightarrow \frac1{AB D_x}.
$$
Thus (7) divided by $\epsilon^4(X-\widetilde X)$ equals
$$
               \frac{2}{3AB D_x}+\frac{X+\widetilde X}{B^2}
                                     +o(1)+O(1/L)
$$
by (9), with constants allowed to depend on the fixed chart. Cover the disk outside a small neighborhood of the one zero of this affine expression on $X=\widetilde X$ by finitely many smaller disks on which the leading term stays separated from zero for every pair. Taking $L$ sufficiently large makes (7) applicable on them.

At each fixed $j$, the entry at time $n+j$ **after** the restart tends to $Y_j(u+x/A)$. Indeed the initial displacement $X^2/J^2=O(\epsilon^4)$ is negligible here, by the two-variable calculation in [TipThreshold §1](TipThreshold.md#1-a-local-green-function-calculation). This limit is nonzero for every $j$. Otherwise
$$
             u+x/A=(3\pi^2/8)\,q'^2 4^{-j}
             \ \Longrightarrow\quad
             x=(\pi/6)(q'^2 4^{-j}-9)
$$
for a positive odd $q'$. But $x$ is algebraic and nonzero, contradicting transcendence of $\pi$. Thus no first small visit in a fixed range $m_0$ through $m_0+j_0$ is possible after this restart. Apply (8), send $j_0$ to infinity, then shrink the removed neighborhood. This proves the required exclusion. The initially small error in §2 is controlled by choosing $l_0,H$ before these finitely many applications.

## 5. The surviving models

For $s=1$, $l=0$ use $z=X/J$. For $s=0$ and any fixed $l$ use the coordinates of §4. In both cases the iterates starting from the small entry, every $p$ steps and multiplied by $J$, are those of $T_{n,sX}$ starting at $X$. By (4) their fixed-time limits are
$$
          Z_i(X)=f_{sX}^i(X)
                   =\begin{cases} X^{2^i}&s=0,\\ P_i(X)&s=1.\end{cases}
$$
In each case the allowed $X$ sets for both $E_s$ and $F_s$ converge in local area to the corresponding model, the closed unit disk for $s=0$ and $M$ for $s=1$.

For the lower assertion, when $|X|<1$ in the first case, or $X$ belongs to an attracting component in the second, a finite prefix reaches a trapping disk for a suitable iterate. The strict inclusions persist under (4). Boundedness along this subsequence implies boundedness for the whole orbit at that fixed $n$. This suffices almost everywhere in the models by [full attracting area](swarm/exceptional/ZeroExceptional.lean).

For the upper assertion take a compact subset of the exterior of the corresponding model. For a large fixed $i$ let $d'=2^i$ and $Z_{n,i}(X)=T_{n,sX}^i(X)$. There are $O((d')^2)$ disks covering the compact set on each of which, for all sufficiently large $n$,
$$
        |Z_{n,i}|\ge e^{\eta d'},\qquad
        |Z_{n,i}(X)-Z_{n,i}(\widetilde X)|
                      \ge e^{\eta d'}|X-\widetilde X|
$$
and the values lie in a sector of width $\pi/2$. Here $\eta>0$ depends only on the compact neighborhood. For $s=0$ use $X^{d'}$ on disks of radius $c/d'$ for small $c$ and convergence with derivatives at fixed $i$. For $s=1$ the same proof with $\Phi(X)^{d'}$ is [TipMass (8)](TipMass.md#escaping-in-the-model), where $\Phi$ is the exterior coordinate of $M$.

Restart with $v_0=c+Z_{n,i}^2/J^2$. For each fixed $i$ this is within $C_{B_0}\epsilon^2$ of $-2$ for all sufficiently large $n$, since the chart functions for fixed $i$ stay bounded. The first term from the difference of squares in (7) now has modulus at least $c e^{2\eta d'}\epsilon^4 |X-\widetilde X|$. The parameter difference times one plus the reciprocal sum costs only $O(\epsilon^4|X-\widetilde X|)$. Thus the upper area bound from §3 summed over the charts is $O((d')^2 e^{-4\eta d'})$. Send $i$ to infinity and exhaust the exterior. This proves the claimed local area convergence.

For $s=1$ only $l=0$ survives by §4, and the two tails in §2 bound the loss outside compact $X$ disks. This proves (1) for $s=1$, also with $F_1$. For $s=0$, at each fixed location $x$ the contribution after multiplying by $J^2$ tends to $|D_x|^{-2}$ by the coordinate change and the unit disk model. Distinct fixed locations are disjoint at these scales. The same tails show that these account for the whole limit, giving
$$
        \lim J^2 m(E_0)=\lim J^2m(F_0)
             =\sum_{l\ge0}\sum_{\theta}4^{-l}\sin^2\theta
             =1+\sum_{l\ge1}2^{-l-1}=\frac32 .
$$
In fact these local weights are exactly $3\nu_\theta$ from [DyadicTipRoots](DyadicTipRoots.md#1-an-exact-matrix-at-the-base-parameter).

## 6. The finite root comparisons

For $T=D,D^2$ consider $T+i$, $0\le i<D$. Choose any such integer at distance at least $1/3$ from every critical value of $Q=Q_s$, possible since there are at most $D-1$ critical values. Write $t$ for the chosen integer. All $D$ inverse branches are regular throughout $|w-t|<1/3$. Consequently
$$
           \int_{\mathbb C}\log^-|Q-t|\,dm
                             \le C m(F_s)=O(\epsilon^4).
$$
Indeed outside the preimage of that disk the integrand is bounded by $\log3$ and supported in $F_s$. Inside, change variables on the branches. The circle mean of the sum of squared moduli of their derivatives is nondecreasing in the radius. Its integral against the decreasing log weight in disk area is thus bounded by the unweighted integral times the finite disk average of that weight.

Write $I(Q,t)=\sum_{Q(z)=t}|z|^2$. By integrating the log factors on $|z|\le 4$ (all the roots are inside),
$$
          I(Q,t)=C_D+2\int_{|z|\le4}\log|Q(z)-t|\,dm(z)
$$
with $C_D$ independent of $t$. For two candidates at the same $T$ use this identity to compare the chosen $t$ with any other $t'$. On $E_s$ the difference of logs is bounded by a constant, since $|Q|\le3$. Off $F_s$ it is $O(1/D)$ by $|Q|>D^3$. On $F_s\setminus E_s$, the upper bound on either log is $O(\log D)$, the negative part at $t$ has the bound just proved, and $m(F_s\setminus E_s)=o(\epsilon^4)$ by §§4–5. Thus the maximum exceeds $I(Q,t)$ by $o(\epsilon^4\log D)$.

Comparing the two chosen integers at the two different targets gives the same estimates on the last two regions in absolute integral. On $E_s$ the log difference is $\log D+O(1)$. Therefore
$$
          W(Q_s)=2 m(E_s)\log D+o(\epsilon^4\log D),
$$
proving (2) by (1) and (3). For each $T$ the maximum may be replaced by the single chosen regular target. For $s=0$ the original $D,D^2$ already work since all critical values lie in $|z|\le2$.

In particular passing to a zero slope before computing this comparison would change the answer by a fixed amount. The vanishing slope has two separate effects. It removes the mass of the noncentral preimages, and replaces the surviving unit disk at zero by the entire parameter set. The latter change is precisely the unresolved scalar.
