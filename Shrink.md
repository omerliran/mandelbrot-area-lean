# Area scales and limiting polynomials at collapsing components

This informal extension of [Fourth-order rescaling](Blowup.md) applies to **every fixed label** that collapses to a pole parameter. It allows several visits to the critical neighborhood, different routes and nested returns. The window is chosen from a fixed itinerary. Its area limit includes all polynomial periods, and §7 explains why summing over all windows is a separate problem.

For related theory see Kiwi on [Puiseux series dynamics](https://arxiv.org/abs/1106.0059), [rescaling limits](https://arxiv.org/abs/1211.3397) and [asymptotics of transversality](https://arxiv.org/abs/2501.13738). We spell out the contact and parameter estimates for this choice of slice and area coordinates.

Write $m(E)=\operatorname{area}(E)/\pi$ and $a=m(M)$. Use [Counting the components](Words.md) and [Fourth-order rescaling](Blowup.md), with $\mathcal R=f^q$ as in the counting note. For $\lambda=\omega(1-h)$ take $h>0$ tending to zero. Let $U$ be a collapsing label of exact period $p$, with inverse multiplier chart $b_U(h,w)$ in the $b$ coordinate and center $b_0(h)=b_U(h,0)$. By the counting result, it has a fixed first landing $G_{T_0}^k(-1)=0$ and an ordered tuple of $r$ routes of length $p$ in total, cut at the visits near $-1$.

We obtain a positive rational $s$, a nonzero algebraic coefficient $\beta$ and a polynomial component $V$ of period $\ell\mid r$, with center $c_*$, such that
$$
 \begin{aligned}
 b_U(h,w)&=b_0(h)+\beta h^{2s}(g_V(w)-c_*+o(1)),\\
 m(b_U(h,\mathbb D))&\sim|\beta|^2 h^{4s} m(V).                       \tag{1}
 \end{aligned}
$$
Here $g_V$ is the inverse multiplier chart and the first limit is locally uniform on the open disk. For a tuple that is not a power of a shorter tuple, $V$ is the main cardioid. The general rule uses the first return of disks.

There is also a full area statement in the parameter window
$$
                b=b_0(h)+\beta h^{2s}(c-c_*) .                         \tag{2}
$$
On every bounded $c$ disk, the indicators of having a second attracting cycle and of failing to send both critical orbits to the marked fixed attractor both tend to $\mathbf1_M$ in $L^1$. Thus for any fixed $R>2$ the area in (2) with $|c|<R$ and a second attractor is asymptotic to $|\beta|^2 h^{4s}a$. Only this full statement uses polynomial exceptional nullity.

## 1. Contacts of the critical visits

Work along a single center branch, with $T=T_b(h)$ near $T_0$. We can use convergent Puiseux series in $h$. Indeed after clearing denominators the center satisfies the polynomial equation for a critical return at time $p$. The branch is simple off the origin by the counting proof, so on a sufficiently small positive interval the chosen label follows one Puiseux branch. The route data are fixed there by the distinct limiting positions. All leading coefficients used below are algebraic by the equations and the choice of the positive ray.

Put $A=-D$ and $a_0(h,T)=\mathcal R^k(C)$. Use the same analytic dynamical coordinate $u$ at every visit, so
$$
            u(C)=0,\qquad \mathcal R^k(Y)=a_0(h,T)+A u(Y)^2.
$$
Take the square root after division by $A(Y-C)^2$, with limiting value 1 at the critical point. Write $u_i$ for the successive positions at the center branch, with $u_0=u_r=0$, and extend cyclically. Write $P_i(v)$ for the inverse chain of route $i$ after the first $k$ regular returns, now with target $Y=u^{-1}(v)$. Suppress $h,T$ in this notation. Then
$$
         a_0+A u_{i-1}^2=P_i(u_i),\qquad
         P_i'(v)=h^{e_i}(\rho_i+o(1)),\qquad e_i=2m_i,                 \tag{3}
$$
where $m_i\ge1$ counts jumps, $\rho_i\ne0$ is the product in Words §2, and the estimate holds jointly as $(h,T,v)\to(0,T_0,0)$. In particular $P_i$ is zero at $h=0$ for every nearby $T,v$ and $\partial_T P_i=O(h)$.

Write $v_h$ for order in $h$, with $v_h(0)=+\infty$, and $t_i=v_h(u_i)$. Thus $t_0=\infty$ and all other $t_i$ before $r$ are positive and finite by exact period. For any two distinct routes $a,b$ and Puiseux targets tending to zero in the $u$ coordinate,
$$
           v_h(P_a(v)-P_b(w))\le\min(e_a,e_b).                       \tag{4}
$$
For the same route the order is $e_a+v_h(v-w)$. Indeed at the first differing jump length the leading jump inputs differ at order 1 by their distinct constants $(1-\omega^j)^{-1}$. If the jump length agrees but its limiting output differs, the jump inputs differ at order 2. The inverse jump expansion with bounded outputs gives the same nonzero linear coefficient for any two distinct finite limiting outputs. Equal outputs at the limit force the same regular branch, including the choice of whether it ends at 0 or $-1$. Follow the forward orbit until the first such hit, which is forced by regularity. Earlier identical pairs add order 2 each by the chain rule. This proves (4).

## 2. The first disk return

For a Puiseux center $u$ use balls $\{z:v_h(z-u)\ge d\}$ with rational exponent $d>0$. Work in the field of convergent complex Puiseux series. There is a unique positive cyclic solution $d_i$ of
$$
         d_{i+1}=d_i+\min(d_i,t_i)-e_{i+1}.                          \tag{5}
$$
Indeed the backward map from $d_{i+1}$ to $d_i$ is the maximum of $(d_{i+1}+e_{i+1})/2$ and $d_{i+1}+e_{i+1}-t_i$. It takes the nonnegative half-line into the positive half-line and is 1-Lipschitz, with Lipschitz constant $1/2$ at the step $i=0$. The resulting fixed point is rational by piecewise affinity.

Let $B_i$ have center $u_i$ and exponent $d_i$. One stage, consisting of the initial $k$ regular returns and the chosen chain, maps $B_i$ onto $B_{i+1}$. Squaring takes the input ball to the ball about $u_i^2$ of exponent $d_i+\min(d_i,t_i)$. This follows by taking square roots directly if the ball contains zero and by the local square-root expansion otherwise. The same-route assertion after (4) applies in both directions since
$$
          h^{-e_{i+1}}(P_{i+1}(v)-P_{i+1}(0))
$$
is analytic and has nonzero derivative at the limiting origin. Thus (3) and (5) give the stated image.

Any two of these balls are disjoint or equal. If they intersect, they are nested. A common point forces identical next routes by (4), so their images stay nested. In (5) the term $\min(d_i,t_i)$ is the minimum order of a point of the ball. It cannot be lower on the smaller ball. Hence any strict exponent gap persists, and doubles at a step where the smaller ball contains zero. Such a step occurs in a full cycle, contradicting periodicity of the gap.

Let $m$ be the first positive index with $B_m=B_0$ and put $s=d_0$. Equality propagates, so $m\mid r$, and the tuple consists of $\ell=r/m$ repetitions of the first $m$ routes. Let $N=p/\ell$ be their time length. For $0<i<m$,
$$
        t_i<\min(s,d_i),\quad
        S_i=\sum_{j=1}^i e_j-\sum_{j=1}^{i-1}t_j,\qquad
        d_i=2s-S_i .                                                  \tag{6}
$$
Indeed the balls are disjoint from $B_0$. The same formulas defining $S_i$ and giving $d_i$ hold at $m$, with $S_m=s$ and $t_m\ge s$.

## 3. Parameter variation enters at the first step

The essential strict inequalities are
$$
                        S_i>t_i\qquad(0<i<m).                         \tag{7}
$$
This ensures $d_i+t_i<2s$ at every intermediate cut. We give the proof since retaining a term of the same order there could cancel the parameter derivative in the limit.

Suppose $n<m$ is the first failure. For any $1\le j<n$ compare the orbit starting at $u_j$ to the one starting at zero, for $1\le i\le n-j$. As long as
$$
                           2t_j>S_i+t_i                              \tag{8}
$$
has held up through step $i$, those $i$ routes agree and
$$
             v_h(u_{j+i}-u_i)=2t_j-S_i>t_i,\qquad t_{j+i}=t_i.
$$
Indeed, assuming earlier agreements, the order of the difference of the two inputs to the chains at step $i$ is $2t_j-S_i+e_i$. This is $2t_j$ at the first step. Later it follows by factoring the difference of squares since the previous displacement has higher order than the position. Under (8) this order exceeds $e_i$, forcing equal routes by (4), and then (3) gives the displacement.

If this holds all the way through $n-j$, then
$$
                 S_n-t_n=(S_j-t_j)+(S_{n-j}-t_{n-j})>0,
$$
which is impossible. At the first failure of (8), say $i$, we have
$$
              S_{j+i}=S_j-t_j+S_i+e_{j+i}-e_i .
$$
For equal routes $S_i>t_i$ and $2t_j\le S_i+t_i$ give $S_i>t_j$, hence $S_{j+i}>S_j$. For different routes, (4) gives $e_{j+i}\ge 2t_j-S_i+e_i$, hence $S_{j+i}\ge S_j+t_j>S_j$. Thus from **every** $j<n$ there is a later index at most $n$ with larger $S$. Iterating gives $S_n>S_j$ for all $1\le j<n$.

Now $t_n\ge S_n$, so $2t_n>S_j+t_j$ for $1\le j<n$. Start the ball of exponent $t_n$ at zero. Under the first $n$ routes it maps successively to balls of exponent $2t_n-S_j$ about $u_j$. The intermediate ones avoid zero, and the last lies in the starting ball since $2t_n-S_n\ge t_n$. This follows from the same square and inverse calculations as (5). Every subsequent block of $n$ stages repeats these routes, by (4). Thus $n\mid r$, since the critical point can return only at block boundaries. Strict inequality $t_n>S_n$ would exclude zero from the last ball, contradicting periodicity. In the equality case the starting ball repeats, and the indicated exponents solve (5) cyclically. Uniqueness then gives $B_n=B_0$, impossible for $n<m$. This proves (7).

In particular $m$ is exactly the first positive index with $t_m\ge S_m$. Applying the comparison argument through that index gives $s=S_m>S_i$ for every earlier positive index.

## 4. A normalized quadratic family

For $1\le i<m$ put $U_i=\lim h^{-t_i}u_i$. Set
$$
                 K=A\frac{\prod_{i=1}^{m-1}(2A U_i)}
                             {\prod_{i=1}^m\rho_i},\qquad
                 c_*=K\lim h^{-s}u_m,\qquad
                 \beta=\frac{2T_0 A}{L K^2}.                         \tag{9}
$$
Here $K\ne0$ and $c_*$ is finite. In (2) take $T$ near $T_0$, so
$$
 T-T_b(h)=h^{2s}\left(\frac{A}{L K^2}(c-c_*)+o(1)\right).
$$
Take the dynamical coordinate $u=h^s Z/K$ in this moving parameter. The return after $N$ steps in $Z$ tends locally uniformly in $(Z,c)$ to
$$
                              Z^2+c.                                 \tag{10}
$$
More precisely, the map extends analytically in a fixed root of $h$ near zero on any bounded $(Z,c)$ polydisk.

Indeed at the first step subtract the center equation (3). The difference from $P_1(u_1)$ at the new parameter, divided by $h^{2s}$, tends to
$$
                       \frac A{K^2}(Z^2+c-c_*).
$$
Here $\partial_T a_0\to L$ and $\partial_T P_1=O(h)$. The resulting displacement from $u_1$ divided by $h^{d_1}$ has this limit divided by $\rho_1$. If the displacement from $u_i$ is $h^{d_i}V_i$, $0<i<m$, the next displacement divided by $h^{d_{i+1}}$ is
$$
                      \frac{2A U_i}{\rho_{i+1}} V_i+o(1).
$$
The quadratic error is lower order by $d_i>t_i$, and the parameter terms are lower order by (7). At every step we use ordinary local inversion of the rescaled $P_i$ from §2. All divisions involve removable powers after a fixed root substitution because of the displayed exponents. Combining the steps, adding $u_m$ and multiplying by $K h^{-s}$ gives (10).

At $c=c_*$ the limiting critical point has period dividing $\ell$ by convergence of the first $\ell$ iterates. If a smaller period $j\mid\ell$ occurred, zero would be a simple root of both return equations for $j$ and $\ell$, since both multipliers vanish. The unique nearby root of the former would be the unique nearby root of the latter, which is zero at the exact center. This contradicts exact period $p$. Thus $c_*$ is the center of a polynomial component $V$ of period $\ell$. In particular a primitive tuple has $m=r$, $\ell=1$, and $c_*=0$.

## 5. The area of one label

In the chart (2) put $c_h(w)=c_*+(b_U(h,w)-b_0(h))/(\beta h^{2s})$. Persistence of the attracting cycle and the nonzero multiplier derivative in $c$ give $c_h\to g_V$ near zero by analytic inversion in (10). The cycle of (10) over the center lifts to the given cycle of the label, since the latter is the actual critical orbit used in the construction.

There is a uniform bound on the **entire** multiplier disk. Fix $R=8$ and a disk $|Z|\le B$ with $B=12$. On $|Z|=B$ the return maps for $|c|\le R$ have modulus strictly greater than $B$ by (10). At $|c|=R$ all polynomial cycles in this disk are repelling. For example a bounded orbit has modulus at most 4 everywhere, by growth beyond that radius, and so at least 2 everywhere by $|Z^2+c|\le4$. Hence for small $h$ no $\ell$-cycle, even one with smaller period dividing $\ell$, in this dynamical disk at $|c|=R$ can have return multiplier of modulus at most one. Otherwise one could pass to a limiting cycle, using also derivative convergence.

Follow $c_h(w)$ and the $\ell$ points of the rescaled cycle along a radius from $w=0$. As long as they stay in the indicated parameter and dynamical disks, these points are continued as the suborbit sampled at times spaced by $N$. They remain attracting, with multiplier $w$ for $\ell$ returns. They cannot reach either boundary first. A point on the dynamical boundary would have its successor outside, and a parameter on the boundary is excluded by the repelling estimate. Compactness and ordinary continuation therefore keep them inside for every $|w|<1$. In particular $|c_h|<R$ and normality gives the asserted locally uniform convergence on the whole disk.

It follows that every $c\in V$ belongs to $c_h(\mathbb D)$ for all sufficiently small $h$, by local inversion or Rouché. Conversely if $c$ belongs along a sequence, take a subsequential limit of the corresponding multipliers and bounded cycles. An interior limit of multipliers forces $c\in V$. A boundary limit forces a polynomial cycle with multiplier of modulus one for the $\ell$-th iterate. The latter parameters have zero area. Indeed away from a finite discriminant set the roots of $f_c^\ell(Z)=Z$ are locally analytic with nonconstant multipliers. The discriminant is nonzero at $c=0$, and continuation to infinity precludes a constant multiplier, since every periodic point has modulus tending uniformly to infinity there by the same escape bounds. This proves area convergence by dominated convergence, and gives (1).

For one jump of length $j$ with no further regular returns, $s=2$, $K=A T_0^2|1-\omega^j|^2/q^2$, recovering Blowup (2). For the two tuples of lengths $3+4$ and $4+3$ at period seven in Words, $q=2,k=1$ and the jump counts are one and two in some order. The two route inputs differ exactly at order 2 since after the common first jump their targets have respective limits $-1$ and 0. Thus $2t_1=2$, $s=2+4-1=5$ and the area order is $h^{20}$. More precisely $\rho_i$ are $1/4,1/16$ in some order, $U_1^2=\pm1/4$, $|\beta|=1/1024$. The four labels together have area asymptotic to $3h^{20}/2^{21}$ since $m(V)=3/8$.

## 6. Leaving the polynomial window

We prove the full assertion in (2). By (10) each polynomial attracting cycle persists for small $h$ at the corresponding rescaled parameter. It differs from the marked attractor since some points are near the critical visit in the $Y$ coordinate. The positive critical point goes to the marked attractor as in Blowup §3, since $T\to T_0$. By polynomial exceptional nullity it remains to prove that on compact subsets outside $M$, the other critical point also goes to this attractor except on a set of area tending to zero.

Let $H_{h,c}$ denote the return in (10). For some $\eta,\alpha>0$ with $2\eta<s$, uniformly for $|Z|\le h^{-\eta}$ and $c$ in a fixed compact set,
$$
             H_{h,c}(Z)=Z^2+c+O(h^\alpha(1+|Z|^2)).                  \tag{11}
$$
Indeed put $W=1+|Z|^2$. The scaled first displacement estimate in §4 has error $O(h^\delta W)$ for some $\delta>0$ before applying the rescaled inverse, by the convergent expansions in a root of $h$. That inverse, expanded at $u_1$, adds at most $O(h^{d_1}W^2)$ to the error besides the coefficient errors. At an intermediate cut with $V_i=O(W)$ the squared displacement contributes $O(h^{d_i-t_i}W^2)$ to the next scaled step, the parameter change $O(h^{S_i-t_i})$, and inverse nonlinearity $O(h^{d_{i+1}}W^2)$. All coefficient errors at bounded centers are $O(h^\delta)$ after decreasing $\delta$. Thus we can choose $2\eta$ smaller than all these finitely many positive exponents and than $s$. All inversions stay local and induction gives (11).

Use the escape coordinate patches $g+i\theta$ of Blowup §4, removing sets of arbitrarily small area as there. Put $M_h=\log(1/h)$, and choose $n$ least with $E=2^n g/M_h\ge\eta$. Thus $E\in[\eta,2\eta)$ and $2^n\asymp M_h$. On each patch the number of possible $n$ is uniformly bounded. The argument of Blowup (7) applied to (11) gives
$$
                    H_{h,c}^n(0)=h^{-E}e^{i\psi}(1+o(1)),
                       \qquad \psi=2^n\theta .                       \tag{12}
$$
Indeed all polynomial inputs through step $n-1$ are $O(h^{-\eta})$, and the estimate (11) also holds with any fixed constant multiplying that radius, by the strict choice of $\eta$. The relative errors grow by at most a constant factor per step once the orbit is large, with new errors $O(h^\alpha)$. There are only $O(\log M_h)$ steps.

From here track the displacement about the center positions from §1. Use indices $0,\ldots,m$ and reset at $m$ to zero, repeating as needed. At the first cut after (12) the displacement in $u$ has the form
$$
         h^x B e^{i b'\psi}(1+o(1)),
             \qquad x=s-E,\quad B=1/K,\quad b'=1 .                   \tag{13}
$$
During the continuation $B\ne0$ will be constant on each of finitely many cases, $b'$ a positive power of two including 1, and $0<x<d_i$ at cut $i$. Ignore equality at the finitely many thresholds specified below.

The displacement at the input of the chain of route $i+1$ has exponent
$$
                           y=x+\min(x,t_i).
$$
For $x<t_i$ the leading coefficient is squared and multiplied by $A$, doubling $b'$. For $x>t_i$ it is multiplied by $2A U_i$. This follows from the exact square in (3), comparing with $P_{i+1}(u_{i+1})$ evaluated at the new parameter. The parameter error is $O(h^{2s})$ and $y<d_i+\min(d_i,t_i)\le2s$ by (7).

For each jump in turn, compare with the reference chain obtained by inverse iteration from $u_{i+1}$ at the new parameter. If the current exponent $y>2$, subtract 2 for the jump and leave the exponent unchanged through its regular leg. Multiply the leading coefficient by the reciprocal of the nonzero leading inverse derivative (with the jump power $h^2$ removed). These assertions follow by the local inverse expansions in Words §2. If the whole chain is completed, the new exponent at the next cut is $y_{\rm initial}-e_{i+1}$. It is below $d_{i+1}$, and resetting at $m$ has no effect since $u_m=O(h^s)$. The deficit $d_i-x$ never decreases at completed stages by (5), and at least doubles at cut zero. Thus after boundedly many stages, independently of $h$ and $E\ge\eta$, a jump is reached with input exponent $0<y<2$.

Write the displacement at this final jump as $h^y B e^{i b'\psi}(1+o(1))$ and set $t=-q/T_0$. Its reference input has $Y=O(h)$. There are two possibilities.

* For $0<y<1$, the displacement dominates the reference. One step gives the physical coordinate
$$
              X=\omega(1+\xi),\qquad
              \xi=h^{1-y}(t/B)e^{-i b'\psi}(1+o(1))
$$
  by the formula for $F$ in Blowup §2.
* For $1<y<2$, take the whole jump of length $j$. Its scaled input $Y/\tau$ is still near $(1-\omega^j)^{-1}$, and the derivative there of the limiting $X$ output is $|1-\omega^j|^2$. Hence
$$
              X=1+\xi,\qquad
              \xi=h^{y-1}(|1-\omega^j|^2 B/t)e^{i b'\psi}(1+o(1)).
$$

In either case $h=o(|\xi|)$ and $\xi=o(1)$. To make the estimates uniform remove intervals in $E$ of radius $\epsilon$ around every threshold $x=t_i$, $y=1,2$ and the endpoints. These are finitely many since the number of stages is bounded and each exponent is affine in $E$ with strictly negative slope on each case. Remove also those angles where any final leading expression for $\xi$ has imaginary part less in magnitude than $2\epsilon$ times its modulus. The total removed area is $O(\epsilon)$ per patch by the same interval and periodicity estimates as in Blowup §4. On the remainder (13) and the subsequent estimates hold uniformly, and the escape criterion (6) of Blowup applies. Letting $\epsilon$ and the initial removed patch area tend to zero proves the exterior assertion. This completes the proof of the full area limit in (2).


## 7. Grouping by the first disk return

Call a label **minimal** here if $\ell=1$, so its critical point makes a single disk cycle. Each fixed collapsing label belongs to a unique group indexed by a minimal label $J$. Within the group there is one label for every polynomial component $V$, of original period $N\,\operatorname{per}(V)$ where $N$ is the period of $J$. All have the same $s,K,\beta$. To see this, use the window (2) for the given label. For any chosen polynomial center $\hat c$, continue the critical return equation for its period using (10). The root in $c$ is simple at $h=0$ by polynomial center simplicity. It determines a unique nearby center in this window, with the original polynomial period multiplied by $N$.

For the last assertion, the sampled critical orbit has the prescribed least period under the $N$-step return by convergence and exact polynomial period. No shorter time phase between samples can meet the critical point. The intermediate visits at cuts $0<i<m$ have leading terms $u_i$ since the perturbations are $O(h^{d_i})$ with $d_i>t_i$. Every other phase is separated by its limiting position as in Words §3. These arguments apply at every bounded sample, since the expansions of §4 hold for all bounded input coordinates. In particular the cut displacements have the same leading coefficients through $m-1$, and the displacement at $m$ has order at least $s$. By §3 the first disk return is unchanged. Thus $s,K,\beta$ are unchanged too, and the new reduced center is $\hat c$.

Using that new label as base changes the parameter $c$ in (2) by $o(1)$. Thus continuation from either base gives the same center at every fixed polynomial center, by the same local uniqueness. Taking $\hat c=0$ gives the unique minimal label $J$ in the group. This proves the partition of the fixed labels, including when the tuple has several different center solutions.

For each group one may sum over all polynomial periods **before** taking the leading area limit.
$$
           \lim_{h\downarrow0}h^{-4s}
             \sum_{U\text{ in the group of }J} m(b_U(h,\mathbb D))
                      =|\beta|^2 a .                                 \tag{14}
$$
For the lower bound take any finite number of components and use (1), then polynomial exceptional nullity. For the upper bound put $c_*=0$ using $J$. All these charts stay inside $|c|<8$ for a common interval $0<h<h_0$, independently of polynomial period. In §5 the repulsion estimate at $|c|=8$ is uniform in period. Indeed by (10) on $|Z|\le12$ the return differs from $Z^2+c$ by less than $1/4$ in value and derivative for $h$ small. Any cycle staying there has $|Z|\le\sqrt{12+8+1/4}=4.5$, hence $|Z|\ge\sqrt{8-4.5-1/4}$, so every return derivative has modulus greater than one. The same no-exit argument therefore works on the connected product $(0,h_0)\times\mathbb D$ for each label, starting near its center at any sufficiently small $h$ depending on that label. The fixed-root $b$ charts are disjoint by Root motion. Apply the full area statement on this disk to finish the upper bound.

Two useful consequences are the counting formula and the leading convolution. At each fixed $\omega,T_0$, using the counting series of Words,
$$
               \sum_J\frac{z^{N_J}}{1-2z^{N_J}}
                         =\frac{W_k(z)}{1-2W_k(z)} .
$$
This follows since at time $dN_J$ the group gives $2^{d-1}$ labels counted with period dividing that time.

Let $a_e$ be the sum of the polynomial component areas at exact period $e$, and put
$$
      S_v^*=\sum_{g^v(y)=-1}|(g^v)'(y)|^{-4},\qquad
      g=G_{T_0},\qquad d(j)=|1-\omega^j|^2 .
$$
Then for each fixed exact period $n$, summing only the labels at $\omega,T_0$,
$$
 \boxed{\displaystyle
 \lim_{h\downarrow0}h^{-8}\sum_{\operatorname{per}(U)=n} m(b_U(h,\mathbb D))
   =\frac{4q^8}{|T_0|^6|DL|^2}
       \sum_{\substack{v\ge0,\ 1\le j<q\\N=(k+v)q+j\mid n}}
                          \frac{S_v^*}{d(j)^4}a_{n/N}.}              \tag{15}
$$
Indeed $d_1=2s-e_1\ge s$ forces $s\ge2$. Equality forces $d_1=s$ and $m=1$, and the sole route has one jump. Conversely each such route gives one minimal center by Words and $s=2$. Its derivative coefficient is $q^2/(T_0^2 d(j)(g^v)'(y))$. Equations (1) and (9) give (15).

In contrast, summing (15) over $n$ can already diverge at a single $\omega,T_0$. Take $q=2,T_0=2,k=1$. Reflect the real coordinate $Y=-x$, giving $x\mapsto x-2+1/x$. For $v>0$ the inverse branch on $x>1$ has derivative greater than one at every positive target. Iterating it backwards from 1 gives $S_v^*\ge1$ for every $v$. Thus at each $n=2v+3$ the right side is at least $a_1/16=3/128$. In particular the full area for this endpoint divided by $h^8$ tends to infinity by considering finite subsums. This is a concrete obstruction to a termwise evaluation of the area over all periods by the fixed-label limits.
