# Pruning a binary tree and the radius of the area series

Informal paper proof, December 30, 2026. We start with the [fair return law](ReturnProcess.md), couple it to a binary tree, and change the probability of pruning the tree. The actual quadratic law has probability $1/2$.

* The change preserves an exact positive correction of mass $1/3$ at **every** positive pruning probability. It also preserves the leading square-root law at the tip.
* We can sum the weights of all permutations in the signed inverse formula using only the ordered ranks of the trees.
* The actual probability is **isolated** among probabilities at which this area series is finite. There is a first-order formula for the exponential growth rate in every complex direction there. We prove it using a second quadratic recurrence and the parameter rays at dyadic angles.
* Increasing the pruning probability anywhere above $1/2$ gives divergence. At zero pruning the normalized area is exactly $8/9$. The scalar evaluation at $1/2$ remains open.

Use $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $\Phi$ for the normalized exterior map of the Mandelbrot set $M$, and $\Psi=\Phi^{-1}$. All areas are divided by $\pi$.

## 1. Two operations on the same tree

Write $N=N(T)$ for the number of leaves in a fair full binary Galton–Watson plane tree, with leaf and binary branching probabilities $1/2$ each. Extinction has probability one by the fixed point equation for the extinction probability. A given tree on $n$ leaves has probability $2^{1-2n}$. For an internal tree, let $R$ prune once by removing the leaves and then suppressing unary vertices, including a unary stem at the root. A former cherry becomes a leaf. Given a reduced shape $S$ on $m$ leaves, the preimages are obtained uniquely by reinserting two leaves below each reduced leaf, and inserting an arbitrary chain of unary vertices above each of the $2m-1$ vertices of $S$. Each unary vertex has a left-right choice for one extra leaf. If the total number of unary vertices is $l$, the number of leaves of the original tree is $2m+l$. Thus
$$
   \mathbb E[x^N;\ RT=S]
     =2^{1-4m} x^{2m}(1-x/2)^{-(2m-1)}
     =2^{-2m}\frac{x^{2m}}{(2-x)^{2m-1}} .
$$
In particular conditional on the original tree being internal, $RT$ has the original law. Conditional on $RT=S$, the extra lengths are independent with probabilities $2^{-j-1}$, $j\ge0$. The displayed conditional size transform therefore holds even given the entire reduced shape.

Allow a prune probability $\alpha\in[0,1]$ rather than just $1/2$. On a leaf put $A=0$, on a split use the sum of two independent child costs given the tree, and on a prune use $N(RT)+A(RT)$ with fresh random choices. Always $0\le A\le N-1$, by induction and $2N(RT)\le N(T)$. Write $D=D_\alpha(x,y)=\mathbb E x^N y^A$ and $u=y(x/(2-x))^2$. The conditional split and prune transforms are $D^2$ and $P=(2-x)D(u,y)$. Consequently
$$
            2D=x+(1-\alpha)D^2+\alpha P.                           \tag{1}
$$
Equation (1) determines the series of zero constant term recursively in $x$, with coefficients polynomial in $\alpha,y$. The cost here marks the number of surviving leaves at each successful ancestral prune.

For every fixed internal shape the conditional prune cost dominates the conditional split cost stochastically. Prove this by induction on $N$. For a cherry the difference is one. If just one child is internal the prune law equals the prune law of that child, which dominates its mixed law by induction. If both are internal then $RT=RT_1\vee RT_2$, where the symbol denotes the ordered join. The original prune cost dominates the sum of the two child prune costs: the mixed cost of the reduced join dominates the cost obtained by splitting it, by induction since $N(RT)<N(T)$. The sum of child prune laws in turn dominates the required mixed-child sum. This argument uses stochastic order of finite conditional distributions, so it allows actual monotone couplings without assuming independent costs across the two choices at the root.

Let $\Delta(T)$ be the difference of the two conditional means on an internal tree. For the cherry it is 1. In the one-internal-child case it is $(1-\alpha)\Delta(T_i)$. In the two-internal-child case it is
$$
            (1-\alpha)(\Delta(T_1)+\Delta(T_2))+\alpha\Delta(RT).
$$
Conditioned on both children being internal, $RT$ has the conditional internal law, by the preceding independence. Put $d_K=\mathbb E[\Delta(T)\mathbf1_{N\le K}\mid T\text{ internal}]$. Truncating by size and using nonnegativity gives
$$
                 d_K\le\tfrac14+(1-3\alpha/4)d_K.
$$
For every $\alpha>0$ monotone convergence now permits equality in the untruncated recursion, giving $d=1/(3\alpha)$. This avoids subtraction of infinite means.

Define $V_\alpha=\alpha(D^2-P)/(1-y)$. Its coefficients are nonnegative by stochastic order, with the factor $(1-y)^{-1}$ recording all integer thresholds between the coupled costs. Thus for **every** $0<\alpha\le1$,
$$
 \boxed{\displaystyle
 V_\alpha(1,1)=\frac13,\qquad
 (1-D_\alpha(x,y))^2=1-x+(1-y)V_\alpha(x,y).}                       \tag{2}
$$
At $\alpha=0$ the gap vanishes identically. In particular the total mass does not vary continuously at zero prune probability, despite continuity at every fixed coefficient. The diagonal at $y=x$ and $\alpha=1/2$ will give the Mandelbrot map.

## 2. A positive recursion for the entire gap law

Assume $\alpha>0$. Put $W=3V_\alpha$, $Z=(x+P+2D)/4$ and
$I=\alpha/(1-(1-\alpha)Z)$. Then the exact recurrence is
$$
 \boxed{\displaystyle
          W=I\left(\frac34 x^2+\frac14(2-x)^2 W(u,y)\right).}      \tag{3}
$$
To check it put $C=1-D$, $\kappa=(1-\alpha)/\alpha$. By (1)–(2),
$$
       (2-x)C(u,y)-2C(x,y)=\kappa(1-y)V_\alpha(x,y).
$$
Multiplication by the sum of these two terms and substitution from (2) gives
$$
       \big(4+\kappa[(2-x)C(u,y)+2C(x,y)]\big)V_\alpha(x,y)
                        =x^2+(2-x)^2V_\alpha(u,y),
$$
equivalent to (3). The support of $V_\alpha$ lies in $x^n y^j$ with $n\ge2,\ 0\le j\le n-2$, so the expansion on the right is manifestly nonnegative.

Thus the gap distribution itself has a direct construction without any subtraction. At a step take a geometric number of independent immigrants, with count probabilities $\alpha(1-\alpha)^j$, each immigrant having joint law $Z$. To their totals add either $(2,0)$ with probability $3/4$, or the following transformation with probability $1/4$. Draw an independent recursive pair $(m,j)$ from $W$, and replace it by $(2m+L,j+m)$, with $L$ the sum of $2m-2$ independent zero-based geometric variables with probabilities $2^{-i-1}$. The recursion terminates almost surely. At $y=1$ one has $D=1-\sqrt{1-x}$, $P=D^2$, $Z=D$, and $I=(1+\kappa\sqrt{1-x})^{-1}$. For the fair choice this is $D(x,1)/x$.

Put $B_\alpha=x/(2-D_\alpha)$. Multiplying by $(2-D_\alpha)^2$ gives the second identity
$$
       (1-B_\alpha)^2=1-x+(1-y)\frac{xV_\alpha}{(2-D_\alpha)^2}.
$$
This new correction is again nonnegative and has total mass $1/3$. Setting $y=1-t+tx$ with $0\le t\le1$ now gives
$$
   1-D_\alpha(x,y)\sim 1-B_\alpha(x,y)
       \sim \sqrt{1+t/3}\sqrt{1-x},\qquad x\uparrow1 .
$$

## 3. The deterministic prune tree is the return process, rank by rank

Define the register $r(T)$ as the number of successful prunes down to a leaf, and put $H(T)=\sum_{i=1}^{r(T)}N(R^iT)$. The rank satisfies $r(\mathrm{leaf})=0$. Joining two subtrees keeps the maximum of their ranks when they differ and adds one to the common rank when equal. This follows inductively from the three cases in §1. The same cases show
$$
           H(T)=H(T_1)+H(T_2)+\mathbf1_{\{r(T_1)=r(T_2)\}}
                       \quad\text{for internal }T.                 \tag{4}
$$
Indeed, with two internal children the first-prune counts add, and the equality test on the two pruned children is unchanged. Consequently $H$ counts the internal vertices at which the two child ranks agree. In particular $H\ge A$ on each tree, for every outcome of the random choices. The rank distribution is $\Pr(r=j)=2^{-j-1}$ by pruning invariance.

Put $f_j=\mathbb E[x^N y^H;\ r=j-1]$, $G_j=\sum_{i=1}^j f_i$, with $G_0=0$. Pruning gives
$$
 f_1=x/2,\qquad f_{j+1}(x,y)=(2-x)f_j(u,y)/2,\qquad
      1-G_j(x,y)=(1-x/2)(1-G_{j-1}(u,y)).                         \tag{5}
$$
In particular $D_1=\sum f_j$. On $y=x$, $f_j(x,x)$ gives the joint cost transform on the event of a first return at time $j$ in [the original chain](ReturnProcess.md#1-a-fair-coin-process). Indeed, generate $T$ from a leaf by successively undoing the prunes until stopping, with probability $1/2$ to stop at each step. The leaf count $m$ becomes $2m$ plus $2m-1$ independent geometric lengths. Subtracting one from each leaf count gives exactly the transition on nonreset steps. The total cost through reset equals the sum of the leaf counts $N+H$.

The deficit $H-A$ is integrable even though $H,A$ have infinite means when $\alpha>0$. Indeed at a split the deficits add with an extra equal-rank indicator by (4), and at a prune the deficit is that of the smaller tree. Truncating by size as in §1 gives for its mean
$$
              m=(1-\alpha)(m+1/6)+\alpha m/2,
                    \qquad m=\frac{1-\alpha}{3\alpha}.             \tag{6}
$$
Here $1/6$ is the probability of branching with equal child ranks, since $\sum_j2^{-2j-2}=1/3$. In the fair case the entire deficit has mean $1/3$.

## 4. Cyclic expansion and the exact signed forest product

For independent copies $T_j$ put $N_j=N(T_j), H_j^*=H(T_j), r_j=r(T_j)$. In this section $D=D_{1/2}$, $C=2-D=2e^{-L}$, and $S_j=N_j+H_j^*$. The logarithmic jump admits the cycle representation
$$
 \boxed{\displaystyle
   L(x,y)=\sum_{k\ge1}\frac1k\,
       \mathbb E\left[x^{\sum N_j} y^{\sum H_j^*}
                              2^{-1-\max_{j\le k} r_j}\right].}     \tag{7}
$$
In fact (1) at $\alpha=1/2$ gives $C^2=(2-x)C(u,y)$, so $2L(x,y)=-\log(1-x/2)+L(u,y)$. By (5) this has the unique solution
$$
                     L=-\sum_{j\ge1}2^{-j-1}\log(1-G_j).
$$
To check it, substitute (5) and shift the index. Every fixed coefficient converges absolutely by the geometric weights. Taking $k$ independent factors and summing the permissible ranks proves (7). The last weight may be replaced by the indicator that one independent additional tree has rank strictly larger than those in the cycle.

Order the $k$ registers as $r_{(1)}\ge\cdots\ge r_{(k)}$. For any complex $m$ the full signed generating function is
$$
 \boxed{\displaystyle
 \left(\frac{C(x,y)}{2}\right)^m
   =\sum_{k\ge0}\frac1{k!}\mathbb E\left[
          x^{\sum N_i} y^{\sum H_i^*}
                  \prod_{j=1}^k (j-1-m2^{-r_{(j)}-1})\right].}    \tag{8}
$$
This is a coefficient identity requiring only finite sums for any input coefficient. Exponentiating (7) produces permutations of the $k$ marked trees with weight $-m2^{-1-\max_\gamma r_i}$ on each cycle $\gamma$. Insert the trees in descending register order. At step $j$ a singleton gets the displayed negative weight, while each of the $j-1$ insertions into an earlier cycle leaves its maximum unchanged. This proves the factorization including ties. Define $c_m=-[x^{m+1}]C(x,x)^m/m$ for each integer $m\ge1$. To obtain $c_m$ take the event $\sum S_i=m+1$ in (8), then multiply by $-2^m/m$.

The only tree data required in (8) are the **total cost** and the **histogram of ranks**. In particular the zero factor when $j-1=m/2^{r_{(j)}+1}$ is an exact exclusion. Where all these thresholds are integers, the nonzero terms admit an injection interpretation. There are $m$ places, and tree $j$ may use only places divisible by $2^{r_{(j)}+1}$. The sets of eligible places increase as the ranks decrease. Sequential injection counts the product of the positive residual sizes, times the common sign $(-1)^k$ in (8). When an injection first becomes impossible the factor is zero. One must still sum over the number of trees, and outside this divisibility regime the factors are fractional.


There is a positive probability law behind (8). At $m=1$ just the first factor is negative. Give the ordered forest of $k\ge1$ independent trees density
$$
             \frac{2w_1}{k!}\prod_{j=2}^k (j-1-w_j),
                          \qquad w_j=2^{-1-r_{(j)}}               \tag{9}
$$
relative to product tree probabilities and counting measure on $k$. The sum of all these probabilities is one by (8) and $D(1,1)=1$, using monotone convergence. The pair $(\sum N_i,\sum H_i^*)$ under this law has exactly the same distribution as $(N,A)$ on the fair random prune tree. With this single, $m$-independent law,
$$
         c_m=2^{m-1}\mathbb E_{(9)}
                 \left[\mathbf1_{\sum S_i=m+1}
                         \prod_{j=2}^k\frac{j-1-mw_j}{j-1-w_j}
                 \right].                                         \tag{10}
$$
In particular the cyclic summation has removed every sign *inside* a rank histogram and at all points with $j-1>mw_j$. The remaining weight can exceed one in magnitude.


## 5. Two quadratic recurrences

For the diagonal $x=y=-2/c$, define the germs
$$
 F_\kappa(c)=\frac c2(2-D_\alpha(x,x)),\quad
 Z_\kappa(w)=F_\kappa^{\langle-1\rangle}(w)
             =w+\sum_{n\ge0}b_n(\kappa)w^{-n},\qquad
 \kappa=\frac{1-\alpha}{\alpha}.
$$
The subscripts on $F,Z,b$ refer to $\kappa$. We use $\kappa=\infty$ for zero pruning. Laurent inversion gives, for $n\ge1$,
$$
 b_n(\kappa)=\frac{2(-1)^n}{n}[x^{n+1}](2-D_\alpha(x,x))^n.      \tag{11}
$$
Indeed $F_\kappa=-1/B_\alpha(x,x)$ and $c=-2/x$. Change variables in the residue or apply power series reversion to $B_\alpha(x,x)$. At $\alpha=0$ one has $D_0=1-\sqrt{1-x}$, $B_0=D_0$, so
$$
  Z_\infty(w)=\frac{2w^2}{2w+1},\qquad
                    1-\sum_{n\ge1}n|b_n(\infty)|^2=\frac89.
$$
This map is univalent outside the disk, since equality at distinct points would imply their reciprocals add to $-2$.

For finite $\kappa$ use $J_\kappa=1+\kappa(1-D_\alpha)$. The rearrangement in §2 gives
$$
 J_\kappa(x,y)^2=(2-x)J_\kappa(u,y)+(\kappa^2-1)(1-x).
$$
At the diagonal put $X_j=P_j(c)$, $s_j=-2c/X_j^2$ so $s_0=x$ and $s_{j+1}=x(s_j/(2-s_j))^2$. Put $Y_j=X_j J_\kappa(s_j,x)/2$ and $d=(\kappa^2-1)/4$. We obtain
$$
 \boxed{\begin{aligned}
        X_{j+1}&=X_j^2+c,\qquad X_0=c,\\
        Y_{j+1}&=Y_j^2-d(X_j^2+2c),\\
    \kappa F_\kappa(c)&=Y_0+(\kappa-1)c/2 .
 \end{aligned}}                                                       \tag{12}
$$
All of these identities hold analytically near infinity. For example (1) defines convergent series locally uniformly in $\alpha$ by the finite trees. There are at most $N-1$ choices of split or prune in any evaluation, since each action decreases the sum of the leaf counts minus one per active tree by at least one. Thus bounded complex weights cost at most an exponential in $N$ for bounded $y$.

At $\kappa=1$ the second iteration is pure squaring, with $Y_j/X_j\to1$ near infinity as $j\to\infty$. The germ $Y_0$ therefore equals $\Phi(c)$, by first taking positive real $c$ large. Hence
$$
 F_1=\Phi,\qquad Z_1=\Psi,\qquad
 \boxed{\displaystyle a=\frac{|M|}{\pi}=1-4\sum_{m\ge1}m c_m^2}.     \tag{13}
$$
Here we used (11) and the exterior area theorem. Formula (10) thus sums part of the actual signed diagonal.

## 6. The sharp radius near the fair probability

Let
$$
 R(\kappa)=\limsup_{n\to\infty}|b_n(\kappa)|^{1/n}.
$$
Thus $Z_\kappa$ is holomorphic for $|w|>R(\kappa)$. Define the following bounded analytic function for $|z|>1$, with $c=\Psi(z)$ and $X_j=P_j(c)$,
$$
 h(z)=-1+\frac{c}{2z}
      +\sum_{j\ge0}2^{-j-2}\frac{X_j^2+2c}{z^{2^{j+1}}}.            \tag{14}
$$
We claim, also for complex $\tau\to0$,
$$
 \boxed{\displaystyle
 R(1+\tau)=1+\sup_{|z|>1}\Re(\tau h(z))+o(|\tau|).}                \tag{15}
$$
The supremum is bounded above and below by positive multiples of $|\tau|$. The radius equals one at the physical parameter. Any sufficiently small nonzero change makes the terms in the inverse area series grow exponentially along a subsequence.

### 6.1. Control after the exterior substitution

Let $D_j^*=2^j$. The functions $X_j/z^{D_j^*}$ are uniformly bounded by two. This follows from their value one at infinity and the bound $|P_j(c)|\le2$ on $M$, by the maximum principle for each $j$. All limits of $c$ along $|z|\downarrow1$ are on the boundary. Consequently the quotient inside the sum in (14) is bounded by eight. For $\kappa=1+\tau$ near one the recursion
$$
  U_j=\sqrt{U_{j+1}+d(X_j^2+2c)/z^{2D_j^*}}
$$
has a unique solution uniformly close to one. Use the square root near one on the closed ball $\sup_j|U_j-1|\le1/4$. For sufficiently small $|d|$ this is a strict contraction into the ball. The solution is holomorphic by iteration, and $Y_j=z^{D_j^*}U_j$ agrees with (12) near infinity. To check uniform proximity there, (12) has $J_\kappa(s_j,x)=1+\kappa+O(s_j)$ and $X_j/z^{D_j^*}\to1$ uniformly as $z\to\infty$, by the bound just proved and Schwarz's lemma.

The nonvanishing of $X_j$ for large $z$ and the same estimate ensure $s_j\to0$ uniformly in $j$ as $z\to\infty$. Write
$$
       H_\kappa(z)=\frac{Y_0+(\kappa-1)c/2}{\kappa}.
$$
It extends $F_\kappa(\Psi(z))$ holomorphically to $|z|>1$. The same formulas give radial limits at every angle where $\Psi$ has one, since finitely many steps approximate the contraction uniformly. Differentiating the normalized recurrence at one gives, uniformly in $|z|>1$,
$$
             H_\kappa(z)/z=1+\tau h(z)+O(|\tau|^2).                \tag{16}
$$
The coefficients in (14) result from the factors $1/2$ at successive square roots and $d'(1)=1/2$. The function $h$ is nonconstant with $h(\infty)=0$. In fact $h(z)=-1/(16z^2)+O(z^{-3})$. Use $c=z-1/2+1/(8z)+O(z^{-2})$ and $X_j=z^{2^j}+O(z^{1-2^j})$ for $j\ge1$. For the latter estimate put $a_j=X_j/z^{D_j^*}$ and use Schwarz's lemma as above to get $|a_j+1|\ge3/2$ uniformly at large radius. Iterate $a_j-1=(a_{j+1}-1-c z^{-2D_j^*})/(a_j+1)$ to get $a_j-1=O(|z|^{1-2D_j^*})$. The uniformly convergent sum permits coefficient extraction. The open mapping theorem at zero in reciprocal coordinates proves the positive lower bound on the supremum.

For $|w|>1+\sup\Re(\tau h)+C|\tau|^2$ with $C$ large, $|H_\kappa|<|w|$ on every circle sufficiently close to the inner boundary. Since $H_\kappa(z)\sim z$, the argument principle on an annulus gives exactly one preimage with $|z|>1$, counting multiplicity. Its image by $\Psi$ continues $Z_\kappa$. This proves the upper bound in (15).

### 6.2. The orbit at a dyadic angle

Take $\zeta$ of exact order $2^L$, $L\ge2$. By [Schleicher's rational ray theorem, Theorem 1.1](https://www.numdam.org/item/AST_2000__261__405_0.pdf#page=4), its parameter ray lands at a Misiurewicz point $c_*$ and the dynamical ray of the same angle lands at $c_*$. Thus $P_L(c_*)=\beta$, the repelling fixed point at dynamical angle zero, and $P_{L-1}(c_*)=-\beta$ by oddness of the dynamical exterior map. In particular $c_*\ne-2$ by the Joukowski formula there. Write $\lambda=2\beta$, so $1<|\lambda|<4$. Indeed $|\beta|\le2$, and a fixed point of modulus two requires $c_*=-2$.

Two elementary algebraic facts will be useful.
* The polynomial $(P_L+P_{L-1})/c$ is Eisenstein at two, since $P_j\equiv\sum_{i=0}^j c^{2^i}\pmod2$ and the linear coefficient of the numerator is two. Thus $c_*$ is a simple root. If $\beta(c)$ denotes the fixed point continued near $c_*$, then $P_L(c)-\beta(c)$ has a simple zero at $c_*$. Factor $P_L+P_{L-1}=(P_{L-1}+\beta(c))(P_{L-1}+1-\beta(c))$ and $P_L-\beta(c)=(P_{L-1}+\beta(c))(P_{L-1}-\beta(c))$.
* For **every** integer $k\ge1$, $|\lambda|^k\ne2$. Otherwise $4^{k-1}(\beta\bar\beta)^k=1$, with $\beta,\bar\beta$ algebraic integers. This cannot hold even at $k=1$ because $c_*$, hence $\beta=P_L(c_*)$, vanishes modulo any prime over two by the Eisenstein equation.

For fixed small $b>0$ set $z_n=\zeta\exp(b/2^{L+n})$, $c_n=\Psi(z_n)$. Then
$$
   |c_n-c_*|\asymp |\lambda|^{-n},\qquad
   |P_{L+j}(c_n)-\beta(c_n)|\le C_b|\lambda|^{-(n-j)}
                                      \quad(0\le j\le n).          \tag{17}
$$

Here are details of the scale estimate. The point $\psi_{c_*}(e^b)$ is close to, and different from, $\beta$. For $c$ near $c_*$ it continues as $\psi_c(e^b)$ and the inverse branch of $f_c$ fixing $\beta(c)$ contracts a small disk containing this point. Take $b$ sufficiently small so that this branch at $c_*$ also gives all the pullbacks at heights $b/2^j$ on the zero-angle ray. For $c_n$ the first $n$ pullbacks are $P_{L+n-j}(c_n)$, $0\le j\le n$. To see the agreement, move $c$ from $c_*$ along the parameter ray up to $c_n$. All the dynamical coordinates used here have log radius at least $b/2^n$, greater than the critical height $\log|\Phi(c)|/2$. They vary continuously along that path and the local inverse choices therefore persist.

The distance of the $l$-th pullback from $\beta(c_n)$ is comparable to $|2\beta(c_n)|^{-l}$. Divide the stepwise estimates by the linear factor. The errors are bounded by a constant times the distances, which decay uniformly geometrically, and the starting distance is bounded away from zero for fixed $b$. At $l=n$ transversality therefore first gives exponential decay of $|c_n-c_*|$, and then allows $2\beta(c_n)$ to be replaced by $\lambda$ in all these estimates. This proves (17). In particular we may make the entire finite orbit after step $L$ and up to step $L+n$ as close to $\beta$ as needed by taking $b$ small and $n$ large.

### 6.3. A second scale incompatible with an analytic inverse

Keep $\zeta$ fixed. Write $A(c)$ for the root near one of
$$
   A(c)^2-d(\beta(c)^2+2c)=A(c),\qquad \mu=2A(c_*).
$$
For all $\kappa$ sufficiently close to one we have $|\mu|>|\lambda|^{1/2}$ and $|\mu|\ne|\lambda|^k$ for every $k\ge1$, by §6.2. We prove there is an analytic function $W_*(c)$ near $c_*$ such that
$$
 \begin{aligned}
  W_*(c_*)&=H_\kappa(\zeta),\\
  |H_\kappa(z_n)-W_*(c_n)|&\asymp |\mu|^{-n}.
 \end{aligned}                                                       \tag{18}
$$
At $\kappa=1$ the two scales are simply the parameter and exterior distances. The lower bound in (18) under perturbation is essential.

Choose $K$ with $|\lambda|^{K+1}>3$. There is a polynomial $T_c(X)$ of degree at most $K$ in $X-\beta(c)$ with analytic coefficients in $c,\kappa$ satisfying
$$
 \begin{aligned}
    T_c(\beta(c))&=A(c),\\
    T_c(X)^2-d(X^2+2c)-T_c(f_c(X))
                              &=O(|d|\,|X-\beta(c)|^{K+1}).
 \end{aligned}                                                       \tag{19}
$$
Indeed the equation at degree $j=1,\ldots,K$ has coefficient $2A(c)-(2\beta(c))^j$ for the new unknown, nonzero after shrinking the neighborhood. At $d=0$ the unique polynomial is one, giving the factor $|d|$.

At $z=z_n$, write $x_j=X_{L+j}$, $v_j=Y_{L+j}$ and $e_j=v_j-T_{c_n}(x_j)$ for $0\le j\le n$. Equations (12), (17) and (19) give
$$
      e_{j+1}=p_j e_j+\epsilon_j,\qquad
      p_j=v_j+T_{c_n}(x_j),\qquad
      |\epsilon_j|\le C |d|\,|\lambda|^{-(K+1)(n-j)}.
$$
Since $v_j=\exp(b/2^{n-j})(1+O(|d|))$, for small $b$ and sufficiently small $|d|$ we have $3/2<|p_j|<5/2$. Also $e_n=e^b-1+O(|d|)$ uniformly. Iteration now gives
$$
        e_0\prod_{j=0}^{n-1}p_j=e^b-1+O(|d|).
$$
The errors sum geometrically since $(5/2)|\lambda|^{-K-1}<1$. After fixing $b$, take $|d|$ so small that this is bounded away from zero. Applying the same estimate starting at $j$ gives $|e_j|\le C(3/2)^{-(n-j)}$. Hence $\sum_{j<n}|p_j-\mu|=O(1)$ by (17), the analytic dependence of $T_c$ and $n|c_n-c_*|=O(1)$. The product has modulus comparable to $|\mu|^n$, which proves $|e_0|\asymp|\mu|^{-n}$.

Now start at $Y_L=T_c(P_L(c))$ and solve the first $L$ equations for $Y$ backwards, choosing values near $\zeta^{2^j}$ at step $j$. All are nonzero and the local dependence on the starting value has nonzero derivative. Use the last line of (12) to get $W_*(c)$. At $c_*$ the chosen $A(c_*)$ agrees with the radial value of $Y_L$ by contraction, since the orbit stays on the fixed point thereafter. At $c_n$ each of the finitely many inverse steps preserves comparability of the difference, proving (18).

Suppose $Z_\kappa$ is holomorphic at and along the images by $H_\kappa$ of this closed ray, including its landing end, by convergence of the Laurent series in a neighborhood. Then
$$
      Z_\kappa(H_\kappa(z_n))=c_n,\qquad
                 Z_\kappa(H_\kappa(\zeta))=c_*,
$$
by analytic continuation from infinity. If $Z_\kappa-c_*$ vanishes to order $m\ge2$ there, (17) requires $|H_\kappa(z_n)-H_\kappa(\zeta)|\asymp |\lambda|^{-n/m}$. But (18) and the analyticity of $W_*$ bound it by $O(|\mu|^{-n}+|\lambda|^{-n})$, too small. If $m=1$, a local inverse $W$ of $Z_\kappa$ satisfies $W(c_n)=H_\kappa(z_n)$. Then $W-W_*$ has a finite positive order $k$ at $c_*$, since (18) excludes identical vanishing. Equations (17)–(18) force $|\lambda|^k=|\mu|$, also impossible. We conclude
$$
                 R(\kappa)\ge\inf_{r\ge1}|H_\kappa(r\zeta)|.         \tag{20}
$$
This argument also gives $R(1)=1$ with the known upper bound.

### 6.4. All directions

For fixed $\zeta$, (16) shows that the infimum on the right of (20) is
$$
             1+\Re(\tau h(\zeta))+o_\zeta(|\tau|).
$$
Indeed the minimizing radii must be $1+O(|\tau|)$ and $h$ has a radial limit there. The support function of the dyadic values equals that of all values in (15). To see this, the supremum of the real part of the bounded analytic function $v h$, $|v|=1$, equals its essential supremum on the circle by the Poisson formula. By [Zakeri's full harmonic measure theorem, part (iii)](https://zakerimath.com/papers/mbiacc_new.pdf#page=1), almost every angle has a singleton impression. At such an angle the landing parameters of any sequence of dyadic angles approaching it converge to the same value. This follows by approximating each landing point arbitrarily closely from its open ray. By the uniform tail bound in (14), their $h$ values converge too.

Given any tolerance, finitely many dyadic angles therefore approximate the support function simultaneously in all directions, by compactness and boundedness. Apply (20) at just these points and then send the tolerance to zero. This proves (15), with no assertion of uniform analytic neighborhoods at all dyadic angles.

The directional constants in (15) are suprema of **explicit algebraic values** for algebraic directions, since in (14) the orbit at each of these angles is eventually fixed and the remaining geometric series sums exactly.

## 7. Every increase in pruning creates an exterior critical value

We prove $R(\kappa)>1$ on the entire real interval $0\le\kappa<1$. This direction admits a direct argument on $c>1/4$. Put
$$
       T_{\kappa,j}=X_j(1-D_\alpha(s_j,x)),\qquad
       F_\kappa(c)=(c+T_{\kappa,0})/2 .
$$
Here $X_j,s_j,x$ are as in §5 and $2Y_j=X_j+\kappa T_{\kappa,j}$. Equation (1) gives, also at $\kappa=0$,
$$
   2 X_j T_{\kappa,j}+\kappa(T_{\kappa,j}^2-X_j^2-2c)
                         =2 T_{\kappa,j+1}.                           \tag{21}
$$
These are real analytic germs continued all along $c>1/4$. Indeed $X_j\to+\infty$ and the convergent series defining $D_\alpha(s_j,x)$ works for every sufficiently late $j$, locally uniformly in $c$. The finite backward steps use the unique positive solution of (21), simple at each step. The definitions for different sufficiently late choices agree by (1).

At $\kappa=1$, $T_{1,j}=2\Phi(c)^{2^j}-X_j$. Since $\Phi(c)^{2^j}\ge\sqrt{X_j^2+c}$ by the increasing real orbit roots,
$$
               T_{1,j}^2-X_j^2-2c>0 .
$$
Indeed $4r(r-X_j)>2c$ at $r=\sqrt{X_j^2+c}$. Subtraction gives
$$
 \begin{aligned}
 (2X_j+\kappa(T_{\kappa,j}+T_{1,j}))(T_{\kappa,j}-T_{1,j})
      &=2(T_{\kappa,j+1}-T_{1,j+1})\\
      &\quad+(1-\kappa)(T_{1,j}^2-X_j^2-2c).
 \end{aligned}
$$
Iterate backwards. The last-index difference is $O_c(1/X_j)$, and the product of the inverse factors $1/X_i$ tends to zero, so $T_{\kappa,j}>T_{1,j}$. In particular
$$
                  F_\kappa(c)>\Phi(c)>1,\qquad c>1/4 .               \tag{22}
$$

It remains to show that $F_\kappa$ has an interior minimum. Write $c_*=1/4$, $c=c_*+h$ and $N=\lfloor h^{-1/3}\rfloor$. For $0\le j\le N$,
$$
      0\le X_j(c)-X_j(c_*)\le 2(j+1)h .
$$
The difference at the next step is at most the old difference plus its square plus $h$ since $X_j(c_*)\le1/2$. For $\kappa=0$, (21) gives $T_{0,0}=T_{0,N}/\prod_{j<N}X_j$. The numerator is at least $T_{1,N}\ge 2-X_N$ and the denominator tends to zero. This proves divergence at the left endpoint.

For $0<\kappa<1$, let $a_0=(1-\kappa^2)/4$. The backward step for $Y$ is $u\mapsto \sqrt{u-a_0(X_j^2+2c)}$. At $c_*$ it maps $[3/4,1]$ into itself and has derivative at most $2/3$ there, so there is a unique sequence $Y_j^*$ taking values in that interval. At $c=c_*+h$ the terminal value satisfies
$$
   \kappa+(1-\kappa)X_N/2\le Y_N\le \Phi(c)^{2^N}\le 2
$$
for small $h$. The lower bound follows from $T_{\kappa,N}\ge T_{1,N}$. For the upper bound iterate $Y_j^2\le Y_{j+1}$ and use $Y_j/X_j\to(1+\kappa)/2$. The final inequality follows for example by bounding the future orbit of $X_N\le 0.6$ by $2^{2^l}-1$ after $l$ more steps.

Since $X_N\to1/2$, we have $Y_N\ge1/4+\kappa/2$ for small $h$. Throughout the first $N$ steps, $a_0(X_j^2+2c)\le(3/4+\epsilon)/4$ for any prescribed $\epsilon>0$ and small enough $h$. Choose $\epsilon$ so that the two fixed points of $u\mapsto\sqrt{u-(3/4+\epsilon)/4}$ are respectively below $1/4+\kappa/2$ and above $0.70$. By comparison, $Y_j\ge0.70$ for $j\le N-C_\kappa$, with $C_\kappa$ independent of $h$.

Subtract the squared equations at $c,c_*$ and divide by $Y_j+Y_j^*\ge1.45$ for these steps. The perturbation from $X_j^2+2c$ is $O(Nh)$ and has a nonpositive sign in the expression for $Y_j-Y_j^*$. The initial error for this comparison at step $N-C_\kappa$ is bounded, since $Y_j\le\Phi(c)^{2^j}\le2$ here. It follows that
$$
       Y_0(c)\to Y_0^*,\qquad
       Y_0(c)-Y_0^*\le O_\kappa(0.70^N)=o(h).
$$
Thus the term $(\kappa-1)c/2$ in (12) makes $F_\kappa(c)$ strictly smaller than its limit at the cusp for small positive $h$.

In all cases $F_\kappa$ tends to infinity at the other end and attains an interior minimum $b>1$ by (22). If $R(\kappa)<b$, the identity $Z_\kappa(F_\kappa(c))=c$ would hold by real analytic continuation all along this half-line. Differentiation at the minimum is impossible. This proves the stated global divergence.

## 8. Scope of the checks

The [exact arithmetic tests](check_prune_flow.py) enumerate all plane trees through nine leaves. They check the conditional stochastic order and both transforms $D,V$ against the two recurrences at five probabilities, and compare the signed rank product with direct powers. They also check Laurent inversion, the coupled iteration and the variation in (14) through degree 96 by rational series arithmetic. These tests do not prove the asymptotics or the global estimates.

Changing the pruning probability does change the full tree law. Equations (2)–(3) show how much is preserved even along this divergent perturbation. For a different use of the correction which admits analytic summation across the endpoint, see [the reciprocal coordinate](ReciprocalArea.md). Neither change has supplied an independent evaluation of (13).
