# Recovering the primitive period exponent from finite alphabets

Use the notation and the informal results of [PrimitiveAtlas](PrimitiveAtlas.md). In particular a letter is a maximal proper copy, and a word $v$ has period $n_v$, main component $H_v$ of area $m(v)$, tuning $\tau_v$, center $a_v$ and conformal radius $s_v$ at its center. The empty word has tuning the identity. Let $\mathcal P$ denote **all** words whose last letter is primitive, regardless of the earlier letters. Set
$$
   \Theta_{\mathcal P}
       =\sup\left\{s\ge0:\sum_{v\in\mathcal P} n_v^s m(v)<\infty\right\}.
$$
For any nonempty finite alphabet $A$ let $\beta_A$ be the corresponding critical exponent for all words over $A$. It is the exponent in (7) of PrimitiveAtlas. Indeed all descendants of the period cut are inside its copies, and the cut components alone have total area comparable to the sum of the squared diameters. Thus the area tail on this alphabet has order $T^{-\beta_A}$, which also proves divergence at $\beta_A$.

We claim
$$
              \Theta_{\mathcal P}=\inf_{A\ \mathrm{finite}}\beta_A .       \tag{1}
$$
The right side could be zero. Each finite exponent is positive, with no uniform lower bound proved here. No conclusion about convergence at $\Theta_{\mathcal P}$ is intended. The argument uses the estimates of Sieve Finch linked in [§6 of PrimitiveAtlas](PrimitiveAtlas.md#6-a-period-estimate-with-arbitrary-primitive-restarts), and the results of [Jaswal](https://hexagonmath.org/2612.06496v1) and [Lyubich](https://arxiv.org/pdf/math/9903201) specified below. This is a mathematical argument for review, without a Lean verification.

## 1. A single insertion after any primitive prefix

We first prove that for any $D>1$ there is one primitive letter $P$ such that for **every** $u\in\mathcal P$ and also the empty word,
$$
          \tau_{uP}\text{ has a plane quasiconformal extension
                    of dilatation at most }D.                      \tag{2}
$$
The letter may be chosen with arbitrarily large period. The point is to make the power loss in area distortion arbitrarily small when repeating a fixed set of blocks.

Consider near $c=-2$ the inverse branch $g_c(z)=+\sqrt{z-c}$ and write $x_j(c)=g_c^j(0)$, taking the real positive branches there. The $x_j$ converge locally uniformly to $\beta(c)=(1+\sqrt{1-4c})/2$. Indeed, a fixed initial segment reaches a neighborhood of 2 where $g_c$ contracts uniformly. At $-2$ the function $c^2+c-\beta(c)$ vanishes with derivative $-8/3$. Hence for all large $k$ there is a unique nearby $b_k\to-2$ with
$$
                      b_k^2+b_k=x_k(b_k).
$$
It is real by conjugation. The orbit $0,b_k,x_k(b_k),\ldots,x_1(b_k),0$ has exact period $m=k+2$ since all $x_j(b_k)$ with $j\ge1$ are positive. Keep $k$ with $m$ an odd prime. The associated copy $P_k$ is maximal by primality. It is primitive since a satellite of prime period $m$ would be attached to the main cardioid at a primitive $m$th root of unity in the multiplier coordinate. None of these attachment points is real, while the component of a real center is invariant under conjugation and has real root.

## 2. Keeping track of the last critical returns

First fix $u$ as in (2). Put
$$
    p=n_u,\quad f_c(z)=z^2+c,\quad F_c=f_c^p,\quad
    a_*=\tau_u(-2),\qquad a_k=\tau_u(b_k).
$$
At $a_*$ the central return is hybrid equivalent to $f_{-2}$. Thus $z_*=F_{a_*}^2(0)$ is a repelling fixed point of $F_{a_*}$. Indeed the conjugacy transports a small disk compactly mapped into itself by the local inverse at 2 to a Jordan disk with the same property. Apply Schwarz to that inverse in disk coordinates. Write $z(c),\lambda(c)$ for the local continuation and its multiplier. Use a linearizing coordinate $\phi_c(z(c))=0$ with derivative one there, holomorphic jointly on a fixed neighborhood, as follows by the Koenigs construction on the contracting inverse. Since $F_{a_*}$ has just the one simple critical point in the central restriction and $F_{a_*}(0)\ne0$,
$$
            \phi_c(F_c^2(Z))=b(c)+\alpha(c)Z^2+O(Z^4),
            \qquad b(a_*)=0,\quad\alpha(a_*)\ne0.                  \tag{3}
$$

Let $h_k$ conjugate $f_{b_k}$ to the central return of $F_{a_k}$ with $h_k(0)=0$. We need only the following control:
$$
         h_k(x_{j_k}(b_k))\longrightarrow z_*
              \quad\text{if } j_k\to\infty,\quad j_k\le k.        \tag{4}
$$
For the empty prefix this is immediate. Otherwise by Jaswal Theorem 1.3 and [Lyubich Lemma 3.6](https://arxiv.org/pdf/math/9903201#page=21) use conjugacies of uniformly bounded dilatation between quadratic-like representatives with fundamental annuli of modulus bounded below. In particular on the filled sets they are uniformly quasisymmetric. To see this, uniformize the outer disks at zero. The inner disks lie in compact subdisks by the lower modulus bound, as in Jaswal §8.1. The two Riemann maps there have bounded distortion up to scale by Koebe. Between the unit disks the normalized quasiconformal map fixing zero is uniformly quasisymmetric by reflection, since the plane extension fixes infinity. These facts prove the asserted relative control. Now $x_{j_k}(b_k)$ and $x_k(b_k)$ both tend to 2, while
$$
            h_k(x_k(b_k))=F_{a_k}^2(0)\longrightarrow z_* .
$$
Compare the distance between the two marks with the distance to 0. This proves (4) without choosing a continuous family of conjugacies.

Take $J$ large and fixed. By (4), once $J$ is chosen sufficiently large and $k$ is sufficiently late, every phase from $h_k(x_k(b_k))$ through $h_k(x_J(b_k))$ lies well inside the linearizing neighborhood. This follows by contradiction with $J\to\infty$. On any subsequence pass to a further one with $h_k(x_J(b_k))\to x_*$. Then $F_{a_*}^J(x_*)=0$, so $x_*\ne z_*$. This preimage is simple, since a critical point of $f_{a_*}^{pJ}$ would visit 0 before time $pJ$, making 0 periodic. The critical orbit is strictly preperiodic by the model $-2$. Continue the simple preimage as $x(c)$, so $x(a_k)=h_k(x_J(b_k))$ along this subsequence. Define
$$
     t_0(c)=\phi_c(x(c)),\qquad
     \Theta_c(t)=F_c^J(\phi_c^{-1}(t)),\qquad
     e(c)=\Theta_c'(t_0(c)).
$$
We have $\Theta_c(t_0(c))=0$, $e(a_*)\ne0$ and $t_0(a_*)\ne0$. With $L=k-J$ the orbit gives
$$
                  \lambda(a_k)^L b(a_k)=t_0(a_k).                   \tag{5}
$$
In particular $b$ has finite order $d\ge1$ at $a_*$. No transversality estimate at this parameter is required.

## 3. The two-variable quadratic limit

Set
$$
    h=a_k-a_*,\qquad \Lambda=\lambda(a_k)^L,\qquad
    B(c)=\lambda(c)^L b(c)-t_0(c),\qquad J_k=B'(a_k).
$$
By (5), $|h|^d\asymp|\Lambda|^{-1}$, so $L|h|\to0$. Logarithmic differentiation of the product gives
$$
               J_k=d\,t_0(a_k)/h+O(L+1).
$$
On $|c-a_k|\le |h|/2$ the ratio $\lambda(c)^L/\Lambda$ tends uniformly to one, so $B$ is uniformly bounded there. Define
$$
    A_k=e(a_k)\Lambda\alpha(a_k),\qquad
    \Delta_k=(A_k e(a_k)J_k)^{-1}.
$$
Then $|A_k|\asymp|\Lambda|$ and $|\Delta_k|\asymp|h|/|\Lambda|$. At $c=a_k+\Delta_k w$, for bounded $w$, Cauchy gives
$$
       B(c)=J_k\Delta_k w+O(|\Lambda|^{-2}).
$$
For bounded $w,Z$ the linearizing coordinate after the initial two and the middle $L$ returns from $Z/A_k$ is
$$
     t_0(c)+B(c)+\lambda(c)^L
                  \left(\alpha(c)Z^2/A_k^2+O(|A_k|^{-4})\right).
$$
Indeed this lies near $t_0(a_*)$ well inside the linearizing disk, and earlier arguments in the middle segment are smaller by successive powers of $|\lambda(c)|$. Taylor expansion of the remaining $\Theta_c$ at $t_0(c)$ now gives
$$
       Q_k(w,Z)=A_k f_{a_k+\Delta_k w}^{pm}(Z/A_k)
                  \longrightarrow w+Z^2                          \tag{6}
$$
locally uniformly on $\mathbb C^2$.

At $(w,Z)=(0,0)$ the coefficients of $w$ and $Z^2$ are exactly one by construction. In the $w$ coordinate the fixed point through zero has derivative 1 in the parameter, and its multiplier has derivative 2, since $Q_k$ is even in $Z$. Therefore
$$
                  \tau_{uP_k}'(0)=\Delta_k,\qquad
                  |\Delta_k|=2s_{uP_k}.                           \tag{7}
$$
This also follows by comparing the multiplier with the main cardioid coordinate $c=\mu/2-\mu^2/4$. In particular these scalings are intrinsic. The same holds for $A_k$, the quadratic coefficient of $f_{a_k}^{pm}$. The subsequence extraction in §2 therefore proves (6) for the full sequence under consideration.

## 4. From returns to plane maps

Set $W_k(y)=(\tau_{uP_k}(y)-a_k)/\Delta_k$. To use normalized slices, let $r_k(w)$ be the coefficient of $Z^2$ in (6). It tends to 1 locally uniformly. Replace $Q_k(w,Z)$ on bounded parameter disks for late $k$ by
$$
            R_k(w,Z)=r_k(w)Q_k(w,Z/r_k(w)).
$$
These maps still converge to $w+Z^2$ and now have the exact normalization of Jaswal §8. Whenever $w=W_k(y)$ is in the bounded parameter region, both disks of the physical central frame in this coordinate are contained in an absolute disk by (8.2) there, including $y=0$ by the frame construction of §8.1(a).

Interpolate $(1-t)(w+Z^2)+tR_k(w,Z)$ for any fixed $|t|<T$, $T>1$. Use the plaque boxes of PrimitiveAtlas §3 at the polynomials $Z^2+y$, this time including $y=0$. They are the local hybrid foliation boxes of [Lyubich Lemma 4.17](https://arxiv.org/pdf/math/9903201#page=36), where the polynomial line is transverse. Here no path chart excluding 0 is needed. Take the polynomial family as vertical line, with coordinate $w-y$. In particular a plaque for class $y'$ meets that line exactly at $w=y'$. On a small fixed circle around $y$, the plaque equation at $t=0$ is $w-y'=0$, for labels $y'$ in a smaller disk. By (6), the graph slope bound and Rouché the interpolant has one simple zero inside for every such $y'$ and every $|t|<T$ once $k$ is large. Take a finite cover.

For injectivity, take a fixed large round target disk of radius $R$ in the dynamical plane. Uniformly over all the patches and $|t|<T$, the circle of radius $\sqrt R/2$ maps inside, and that of radius $2\sqrt R<R$ outside its closure, by (6) for late $k$. The latter circle encloses exactly two preimages counting multiplicities of every point of the target, by Rouché against $Z^2$. Since zero is a simple critical point with critical value inside, this gives a single degree-two restriction containing the smaller disk in its source. Choose $R$ so large that this smaller disk contains all local continued targets and the absolute disk bounding the physical frames. At any collision both connected local restrictions are nested in this one large restriction of the same degree. By [McMullen Theorem 5.11](https://abel.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=80) they have the same filled set and class. Thus the zeros give a single holomorphic motion on $M$.

The time-one zero for $y'$ equals $W_k(y')$. Take $\rho>0$ less than half the smallest margin between the label disks and their parameter circles. At any zero the distance $|w-y'|$ is bounded by the uniform error in the plaque equation relative to $w-y'$, hence is $<\rho/2$ for late $k$. If $|W_k(y')-y'|<\rho$, the physical frame and the local restriction there both lie in the large restriction. They have the same filled set and class by Theorem 5.11. The local plaque is the one for $y'$ since its intersection with the polynomial line is determined by the class. Consequently $W_k(y')$ is the unique zero, so $|W_k(y')-y'|<\rho/2$. The set of labels satisfying the first strict inequality is now both open and closed relative to $M$ by continuity. It contains 0 and thus equals $M$. This also gives uniform convergence $W_k\to\mathrm{id}$.

Include infinity as a stationary point. By the holomorphic motion theorem $W_k$, hence also $\tau_{uP_k}$, extends to the plane with dilatation at most $(T+1)/(T-1)$. This proves the limit of the infimal dilatations is one for each fixed $u$.

Finally choose the finite list in PrimitiveAtlas §5 for transition dilatation $\sqrt D$, adding the empty prefix. Take $k$ large enough to give the same bound for $\tau_{u_jP_k}$ at **every** representative $u_j$. The transition from $\tau_{u_j}$ to $\tau_u$ is defined on the whole copy, so it carries $\tau_{u_jP_k}(y)$ to $\tau_{uP_k}(y)$ for all $y$ by composition of tunings. Composing the plane extensions, undoing any similarity normalizations, proves (2).

## 5. Repeating a band of periods

For any tuning $\tau_v$ with plane dilatation bound $D$ used below,
$$
       c_D |E|^D\le |\tau_v(E)|/m(v)\le C_D |E|^{1/D}
                         \qquad(E\subset M\text{ Borel}).        \tag{8}
$$
Here $v$ is primitive-ending or empty. This follows by two applications of the area distortion theorem in the normalized disks, exactly as in PrimitiveAtlas §6. Use $m(v)\asymp s_v^2$, since the component contains a disk of radius $s_v/4$ and the full copy has diameter $O(s_v)$.

Write $\beta_*=\inf_A\beta_A$. Appending one fixed primitive letter to every word on $A$ gives distinct words in $\mathcal P$. By the bounded-alphabet comparisons, applied to the enlarged alphabet, this changes each area by a factor bounded above and away from zero depending on $A$ and that letter. Thus $\Theta_{\mathcal P}\le\beta_*$.

Suppose instead that the inequality is strict. Choose
$$
                \Theta_{\mathcal P}<s<r<t<\beta_* .
$$
For arbitrarily large dyadic $Y$ the finite set $\mathcal W_Y=\{w\in\mathcal P:Y\le n_w<2Y\}$ satisfies
$$
                        \sum_{w\in\mathcal W_Y}m(w)\ge Y^{-r}.    \tag{9}
$$
Otherwise the moment at $s$ would converge by a geometric sum. In each such band no word properly extends another since every new letter at least doubles the period.

Fix $D>1$ so close to 1 that $rD<t$, and fix $P$ by (2) before choosing the band. For every $u\in\mathcal P$ or empty $u$, apply (8) to the disjoint union in (9), and use $\tau_{uP}(H_w)=H_{uPw}$. It gives
$$
     \sum_{w\in\mathcal W_Y}m(uPw)
              \ \ge\ c_D\, m(uP) Y^{-rD}
              \ \ge\ c_P\, m(u)Y^{-rD}.
$$
For the last inequality, use (8) with the original common bound on $\tau_u$ and with $E=H_P$, of fixed positive area. Choose one sufficiently large $Y$ satisfying (9). Since $t-rD>0$, simultaneously for **all** these $u$,
$$
            \sum_{w\in\mathcal W_Y} n_{Pw}^{\,t} m(uPw)
                                 \ge 2m(u).                       \tag{10}
$$
Starting at the empty word, concatenate blocks $Pw$ in all ways. All nonempty concatenations end in a primitive letter. The blocks form a prefix code, so at each depth the concatenations are distinct. By (10) and multiplicativity of periods, the sum of $n_v^t m(v)$ over depth $j$ is at least $2^j m(\varnothing)$. All the letters used belong to just one finite alphabet, that of $P$ and the words of the chosen band. Its moment at $t$ must converge by $t<\beta_*$. This contradiction proves (1).

## 6. Uniform tail exponent

The critical exponent determines the logarithmic decay rate. For $u\in\mathcal P$ or empty $u$ put
$$
         R_u(T)=\frac1{m(u)}
               \sum_{\substack{w\in\mathcal P\\ n_w>T}}m(uw).
$$
Then for every $\epsilon>0$ and all $T\ge1$,
$$
       c_\epsilon T^{-\beta_*-\epsilon}
         \le R_u(T)\le C_\epsilon T^{-\beta_*+\epsilon}.          \tag{11}
$$
For the lower bound, choose a fixed finite alphabet with $\beta_A<\beta_*+\epsilon/2$, use its period cut, and append a fixed primitive letter to each cut word. For any fixed $u$ this gives at least $c_{u,A}T^{-\beta_A}$ by the bounded-alphabet comparisons, adding the letters of $u$ and the appended letter when comparing sizes. For the upper bound at fixed $u$ use the global moment at any $0\le r<\beta_*$ and $n_{uw}=n_u n_w$. If $\beta_*=0$, simply bound $R_u$ by $|N_u|/m(u)\le C$.

Use a finite transition list as in PrimitiveAtlas §5. Apply the fixed-prefix bounds at all its members. Then apply area distortion to the transition on the entire disjoint union defining $R_u$, using the normalized scale control of PrimitiveAtlas §6. A transition dilatation $D'$ changes the lower exponent to $\beta_A D'$ and the upper exponent to $r/D'$. Choose $r$ and $D'$ sufficiently close to $\beta_*$ and 1 respectively when $\beta_*>0$, or just $D'$ close to 1 in the zero case. This gives (11), hence
$$
          \lim_{T\to\infty}\frac{\log R_u(T)}{\log T}=-\beta_*
                       \qquad\text{uniformly in }u.
$$
The empty prefix includes the entire primitive-ending tail. The upper bound also gives a uniform relative moment at every $0<s<\beta_*$ by integration.

Even if $\beta_*=0$, $R_u(T)\to0$ uniformly. Apply (8) with the common dilatation bound to the union for the empty prefix. Its area tends to zero by disjointness and bounded total area.

No finite alphabet attains the infimum. Indeed adjoining any new letter $B$ strictly decreases $\beta_A$. By divergence at $\beta_A$ and bounded-alphabet comparison on $A\cup\{B\}$, the blocks $wB$ for $w$ on $A$ have infinite total weight $n_{wB}^{\beta_A}m(wB)$. The same comparison gives $m(xy)\ge c\,m(x)m(y)$ for the enlarged alphabet, with $c>0$ fixed. Choose finitely many blocks with weight sum $>2/c$, then an $s<\beta_A$ sufficiently close that the sum at $s$ still exceeds $1/c$. The blocks form a prefix code since $B$ is new. Iteration as in (10) forces divergence at $s$ on the enlarged alphabet. In particular, by (11), each fixed finite alphabet contributes a fraction tending to zero of the global primitive-ending tail.

The final letter condition is important. The blocks in (10) must be admissible prefixes for (2) at the next step. The [additional comparison in FinalLetter](FinalLetter.md) handles the satellite endings and yields exact-period peaks. This leaves the value of the infimum and the finite evaluation of the area open.
