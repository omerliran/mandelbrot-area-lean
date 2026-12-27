# The period exponent for all components

Let $m(x)$ be the area of the hyperbolic component with address $x$, and $n_x$ its period. As in [PrimitiveAtlas](PrimitiveAtlas.md), the letters are maximal proper copies. A primitive-ending word has a primitive last letter, with no condition on the earlier letters. In [Exhaustion](Exhaustion.md) we obtain the period exponent for the family $\mathcal P$ of all primitive-ending words. Here we remove that last-letter condition.

**Claim under the inputs below.** For the entire family of words,
$$
   \sup\left\{s\ge0:\sum_x n_x^s m(x)<\infty\right\}
      =\Theta_{\mathcal P}=\beta_*:=\inf_{A\ \mathrm{finite}}\beta_A . \tag{1}
$$
Here $\beta_A$ is the critical exponent for a nonempty finite alphabet $A$. More precisely, if $0<h(T)\le1$ with $\log(1/h(T))=o(\log T)$, then
$$
  \sum_{T<n_x<(1+h(T))T}m(x)
                =T^{-\beta_*+o(1)},\qquad
  \sum_{n_x>T}m(x)=T^{-\beta_*+o(1)}.                             \tag{2}
$$
Both estimates hold also with the sums restricted to $\mathcal P$. In particular the logarithmic decay rate exists even in these shrinking relative windows. The statements include the possibility $\beta_*=0$. Neither an explicit exponent nor a finite expression for the total area follows.

This is an informal proof for review. Besides the finite-menu and primitive inputs to [Exhaustion](Exhaustion.md), we need the **local** estimates in §§2–3a of [Fading](Fading.md). They use [Jaswal's satellite preprint](https://hexagonmath.org/2612.06501v1), denoted by S below. In particular we use the adaptation to decaying dependence on earlier denominators. A bound depending on the largest denominator in the entire history would not give the result. We do not need the sibling estimate in §3b for this argument.

## 1. The extension we need

On a pure satellite word $v$ run the recursion
$$
    L(\varnothing)=L_0,\qquad
    L(v i)=\max(L_0,\log(10q_i),\rho L(v)),
      \qquad \rho=17/20,                                         \tag{3}
$$
where $q_i$ is the relative period of the new satellite letter and $L_0$ is the large fixed floor of Fading. Write $s_v$ for the conformal radius at the center of the main component $H_v$ of a copy $N_v$. We use $m(v)\asymp s_v^2$, the inner disk of radius $s_v/4$ and a uniform upper diameter bound. Use the inverse multiplier charts in S §2 for satellite components, and [Jaswal's primitive Theorem 1.1](https://hexagonmath.org/2612.06496v1) for primitive ones.

We will find **one fixed word** $d$ ending primitive with
$$
        m(vd)\ge c\,m(v),\qquad
        \operatorname{diam}(H_v\cup H_{vd})\le C s_v               \tag{4}
$$
for every nonempty pure satellite word with $L(v)=L_0$. We prove this at the actual center of $H_{vd}$. Only bounded control of one return map near the relevant orbit is required.

Let $H=H_v$ have period $n$. Write $g$ for its inverse multiplier chart, $z_i=f_c^i(0)$, $f_c(z)=z^2+c$, $F=f_c^n$. In the critical-value phase let $K$ be the little filled set of S Proposition 3.1(a). The key input is that there are absolute $r>0$ and $B<\infty$ such that
$$
      c=g(\mu)\in N_v,\quad |\mu+1|<r,\quad c\ne\operatorname{root}(H)
       \quad\Longrightarrow\quad \mathcal L(c)\le B.            \tag{5}
$$
Here $\mathcal L$ is the infimum of the hyperbolic lengths in
$Y=\mathbb C\setminus(K\cup\{z_2,\ldots,z_n\})$
of loops in the class surrounding $K$ alone, as in S Definition 3.2. This is [Fading (8)](Fading.md#3-two-uses-of-the-local-estimates) with $\zeta=-1$ and separation parameter 1. For its exact quantifiers, consider the auxiliary next step $1/p_0$ for a sufficiently large **fixed** $p_0$ above the threshold in Fading, $\log(10p_0)>L_0$. It is selected there by (3). Use $P=\lceil(10p_0)^{1/\rho^2}\rceil$ in Fading §3 and apply (8) at its parent $H$. The loop estimate at this parent is on all of $N_v$ in the indicated disk, independently of membership in the auxiliary child. Only the local argument at $H$ is needed. Shrink $r$ to lie well inside the univalent disk of S Theorem 2.1, and so S Lemma 4.1 holds with three turns on $|\mu+1|<2r$.

Choose a fixed odd $q$ sufficiently large and the satellite letter $i$ at turn $(q-1)/(2q)$. Write $\xi=\exp(2\pi i(q-1)/(2q))$, so $|\xi+1|<r/4$. On the component of $|\mu-\xi|\le r/4$ containing the root in $N_{vi}$, S Lemma 2.7 gives $c=g(\mu)$, with $\mu$ the continued multiplier of $H$. The root of $H$ is absent from this child copy. By (5) and S Proposition 3.8,
$$
                 |\mu-\xi|\le \exp(C(1+B)/q)-1<r/8.
$$
S Lemma 2.7(c) gives the conclusion throughout the child copy. This uses a large denominator near a half turn, avoiding any estimate close to multiplier 1.

Take $d=iP'$ where $P'$ is a fixed primitive letter, for instance the real period-three one. Let $c_0=g(\mu_0)$ be the center of $H_{vd}$, of exact period $np$ with $p=n_d$ **fixed**. We have $|\mu_0+1|<r/2$. The second bound in (4) follows already by the chart bounds on $g$ over this disk and $H$. To prove the first we bound the derivative of the final multiplier at $\mu_0$.

## 2. From the loop to one analytic return

Work first at $c_0$, rescaling by a similarity so that $K$ has diameter one, with $z_1$ at zero. By S Proposition 3.1(a), $K$ is a full continuum with $F(K)=K$, and contains the simple critical point $\chi$ of the degree-two restriction. Its critical value is $z_1$, since the critical values of $F$ belong to $z_1,\ldots,z_n$ and the others are outside $K$.

There is a bounded simply connected domain $U$ of uniformly bounded diameter containing $K$ with uniform positive clearance, such that $z_2,\ldots,z_n$ are outside $U$ with uniform positive clearance. Here is a direct proof from (5). Take a representative loop $\gamma$ of length at most $B+1$, winding once around $K$ and zero times around each other mark. For $z\in Y$ at distance $a\le 1/4$ from $K$ the hyperbolic density satisfies
$$
                         \lambda_Y(z)\ge c/a .
$$
Indeed $K$ contains points at distances $a$ and $2a$ by connectedness. After sending those to $0,1$ by a similarity, $z$ ranges over a compact subset of the twice punctured plane. Use monotonicity of density. Thus $\gamma$ has a uniform positive distance from $K$. Otherwise, starting at distance $a\to0$, integrating the bound along the curve gives maximum distance at most $a\exp((B+1)/c)$ before it could reach $1/4$, and then Euclidean length $O_B(a)$. Such a loop cannot wind around a set of diameter one.

Choose $a_0>0$ uniform with $\gamma$ outside the closed $3a_0$-neighborhood of $K$. Fill the bounded holes of the closed $a_0$-neighborhood and take the interior component containing $K$ as $U$. To check the outer clearance, the same filling at $2a_0$ contains no other mark. The loop lies entirely in the unbounded complement of the larger neighborhood. Indeed it meets the horizontal ray to the right from a rightmost point of $K$, by winding, and from that intersection the ray stays outside the neighborhood. Thus the entire larger fill is connected, disjoint from $\gamma$ and of winding number one. The smaller fill is separated from the exterior of the larger by at least $a_0$, since a segment leaving a filled hole must first cross the closed neighborhood. This proves the assertions about $U$.

The component $V$ of $F^{-1}U$ containing $K$ maps properly with degree two onto $U$. Indeed the only possible branch value is $z_1$. Removing its fiber gives a connected finite cover of a punctured disk, so the degree equals the local degree at $\chi$. In particular $V$ is a disk in the conformal sense. Write
$$
    \phi:\mathbb D\to V,\quad \psi:\mathbb D\to U,\qquad
    \phi(0)=\chi,\quad\psi(0)=z_1,\quad F(\phi(z))=\psi(z^2).
$$

We have $|\psi'(0)|\asymp1$. By the clearance, connectedness and bounded diameter, $K$ has uniformly bounded hyperbolic diameter in $U$ (cover by a fixed fine mesh of disks). Thus $\psi^{-1}(K)$ and also $\phi^{-1}(K)$ lie in common compact subdisks. Koebe and $\operatorname{diam}K=1$ imply $|\phi'(0)|\gtrsim1$. For the other direction choose $x\in K$ with $|F(x)-z_1|\ge1/2$ by surjectivity. Then $|\phi^{-1}(x)|$ is bounded below by the square relation. Since $|x-\chi|\le1$, Koebe gives $|\phi'(0)|\lesssim1$. In particular $K$ has uniform clearance in $V$, and $F$ is uniformly bounded on a fixed neighborhood of $K$.

Moreover
$$
                         |F(z_1)-z_1|\ge c>0.                     \tag{6}
$$
Otherwise along a sequence the square relation gives $\phi^{-1}(z_1)\to0$, hence $z_1-\chi\to0$. By the uniform second derivative bound and $F'(\chi)=0$, a fixed small closed disk about $z_1$ then maps strictly contractively into itself. This contradicts the exact period $p>1$ of $z_1$ under $F$.

## 3. Varying the multiplier

In the original dynamical plane use the moving affine coordinate
$$
           z\longmapsto\frac{z-z_1(\mu)}{z_{n+1}(\mu)-z_1(\mu)}
                   \qquad(c=g(\mu)).
$$
Write $b_j(\mu)$ for the normalized $z_j$ and $F_\mu$ for the conjugated $n$th iterate. By (6) the change from the last normalization at $\mu_0$ has scale bounded above and below. Keep $U,V,K$ for the corresponding fixed sets at $\mu_0$ in the new coordinate. By S Lemma 4.1 with three turns, the denominator is nonzero for $|\mu+1|<2r$. On this disk all the holomorphic functions $b_j$ for $2\le j\le n$ and $j=2n+1$ omit 0 and 1. Montel gives uniform spherical equicontinuity, independently of $n,j$ and the component. Thus on a common smaller disk about $\mu_0$ the critical values of $F_\mu$ miss $\partial U$, and so do $F_\mu(0)=1$ and $F_\mu(1)=b_{2n+1}(\mu)$. Indeed the latter are in $K$ at $\mu_0$, and all clearances transfer to the spherical metric since $\partial U$ stays bounded.

For each $y\in\partial U$, every preimage of $y$ continues holomorphically on that disk. The roots are simple and the polynomial degree is constant for each family, so continuation follows from unbranched lifting. All these functions again omit 0 and 1. Montel and the clearance of $K$ in $V$ now give a uniform multiplier disk on which no such preimage enters a fixed neighborhood of $K$. Therefore by continuity $F_\mu$ maps that neighborhood into $U$, after shrinking the neighborhood inside $V$ at $\mu_0$. This gives joint bounds and hence uniform bounds on partial derivatives up to second order by Cauchy.

At $\mu_0$ the $p$ input points along the orbit of 0 in these coordinates all lie in $K$. Put $G(\mu,z)=F_\mu^p(z)$. Its derivatives up to order two at $(\mu_0,0)$ are uniformly bounded by the chain rule since $p$ is fixed. We have $G(\mu_0,0)=G_z(\mu_0,0)=0$ by the center condition. The fixed point branch through 0 therefore has derivative $G_\mu$ there, so its multiplier $\lambda$ satisfies
$$
       \lambda'(\mu_0)=G_{z\mu}+G_{zz}G_\mu,\qquad
       |\lambda'(\mu_0)|\le C .
$$
Here $\lambda$ is the actual multiplier of the $np$-cycle, since changing the dynamical coordinate by a similarity at each parameter preserves multipliers. Thus $g=g_{vd}\circ\lambda$ locally, where $g_{vd}$ is the inverse multiplier in the final component. S Lemma 2.2 gives
$$
         c s_v\le|g'(\mu_0)|=s_{vd}|\lambda'(\mu_0)|\le C s_{vd}.
$$
This proves (4).

## 4. Passing to all endings

Write $b$ for the period-two letter and $a$ for the satellite letter at $1/3$. For any satellite-ending word $x=u v$ with $v$ its nonempty terminal satellite run and $u$ empty or ending primitive, form the extension
$$
                   J(x)=x a b^k d .
$$
Choose $k\ge0$ least such that $L(v a b^k)=L_0$. Since $L(v)\le\max(L_0,\log(10n_x))$, we have $k=O(1+\log(1+\log n_x))$. The map $J$ is injective. Strip $d$, then the trailing $b$'s and the marker $a$.

If the parent is satellite, S Lemma 2.2 gives $s_{\rm child}\asymp s_{\rm parent}/q^2$ for any satellite child of denominator $q$, with absolute constants. Thus
$$
                    m(x a b^k)\ge c^{k+1}m(x)
$$
for some $0<c<1$. Apply (4) first to the pure satellite word $v'=v a b^k$. The conclusion $m(uv'd)\gtrsim m(uv')$ follows by the uniform quasiconformal extension of $\tau_u$ from PrimitiveAtlas. Indeed the two model components have comparable diameters, with their union of size comparable to either. Such a comparison persists under a uniformly quasisymmetric plane map, and squared diameters of the resulting components are comparable to their areas. This uses diameter control for the **components**, without requiring it for satellite copies.

Consequently for absolute constants $c_1>0$ and $C$,
$$
    m(J(x))\ge c_1(1+\log n_x)^{-C}m(x),\qquad
    n_x\le n_{J(x)}\le C n_x(1+\log n_x)^C .                     \tag{7}
$$
For $s<r'<\Theta_{\mathcal P}$ the moment at $s\ge0$ on all satellite endings is bounded by a constant times the moment at $r'$ on $\mathcal P$, by injectivity and (7). The converse inequality of critical exponents follows by inclusion, proving (1), also when $\Theta_{\mathcal P}=0$. The total tail in (2) now follows by Markov's inequality at each $0<s<\beta_*$, or bounded area if $\beta_*=0$, and by the lower bound in Exhaustion (11).

## 5. A single exact period in a short interval

In fact there is a stronger lower estimate than the first one in (2). Let $e=e(T)$ be a positive integer with
$$
            e\big(1+\log e+\log(1/h(T))\big)=o(\log T).
$$
Then
$$
   \max_{\substack{T<j^e<(1+h(T))T\\ j\in\mathbb N}}
      \ \sum_{\substack{x\in\mathcal P\\ n_x=j^e}}m(x)
                   =T^{-\beta_*+o(1)} .                          \tag{8}
$$
Thus one may prescribe, for example, the square or cube condition and still recover the global logarithmic rate. Taking $e=1$ gives the window assertion in (2).

Fix a finite alphabet $A$ with $C_A=\max_{i\in A} n_i$ and $D_A=\prod_{i\in A} n_i$. Write $p'=n_{P'}$, $p=n_d$ as before. Choose
$$
        M=\lceil 8e/h(T)\rceil,\qquad Q=C_A D_A M+2.
$$
Choose $k\ge0$ the least multiple of $e$ such that $\rho^k\log(10Q)\le L_0$. Thus $k=O_A(e+\log(1+\log Q))$. Put
$$
         B=(2p'p)^e\,2^k,\qquad
         S=\frac{T}{C_A (D_A M)^e B}=T^{1-o(1)}.
$$
Take the cut of words on $A$ first exceeding period $S$. Each such word $w$ has $S<n_w\le C_A S$. Keep one vector of letter counts carrying maximal total component area. There are at most $O_A((1+\log T)^{|A|})$ possible vectors, so by the finite cut estimate we keep mass at least $T^{-\beta_A-o(1)}$ and the retained $n_w$ are identical. Append a common word $U$ adding fewer than $e$ copies of each letter so that all counts are multiples of $e$. Then $n_U\le D_A^e$. When $e=1$ take $U$ empty.

Let
$$
        X=\left(\frac{T}{n_w n_U B}\right)^{1/e},
        \qquad q=\lfloor X\rfloor+1 .
$$
By the choice of $S$, $M\le X\le C_A D_A M$. In particular $q\le Q$, and $1<(q/X)^e\le\exp(e/M)<1+h(T)$. Write $i_q$ for the satellite at $1/q$. Use the words
$$
                   w U (P')^e b^e i_q^e b^k d^e .
$$
They all have the same period $n_w n_U B q^e$, an $e$th power in the required open interval. They are distinct by the cut property. Their total area is at least $T^{-\beta_A-o(1)}$, as follows.

* The section through $b^e$ costs a factor at most $\exp(O_A(e))$ in area loss, by the multiplicative estimates in the fixed enlarged alphabet.
* Every step of $i_q^e b^k$ has satellite parent. By S Lemma 2.2 the total loss factor is at most $\exp(O(e(1+\log Q)+k))=T^{o(1)}$.
* The satellite run after the last $P'$ has reached $L_0$ by (3). Thus the first $d$ costs a bounded factor by (4) and its transfer in §4. For each remaining $d$ apply the common area distortion bound of Exhaustion (8) after a primitive-ending prefix, with the fixed positive model area $m(d)$. This costs at most $\exp(O(e))$ in total.

Let $\beta_A$ approach $\beta_*$ through fixed choices of $A$. The opposite bound follows from the full tail, proving (8).

## 6. What the peaks imply

Write $A_n=\sum_{n_x=n}m(x)$. For each fixed real $r\ge1$,
$$
          \sum_{T<n\le2T} A_n^r=T^{-r\beta_*+o(1)}
$$
by the single-period lower bound and the total-area upper bound. Also, if $P_T=\max_{T<n\le 2T} A_n$, then the number of $n$ in this band with $A_n\ge cP_T$, for fixed $0<c<1$, is at most $T^{o(1)}$. In particular the total cannot be described by a single power law $A_n\asymp n^{-\gamma}$ valid at every large integer. These are statements about the distribution of component areas. They give no formula for the value of $\sum_n A_n$.

### No polynomial recurrence for the exact-period areas

In particular $\sum_{n\ge1} A_n z^n$ is not D-finite. This concerns ordinary exact-period coefficients, distinct from the [exterior Laurent weights](Research.md) and from the Lambert transform.

Here is the obstruction. Take a nonzero polynomial $P$ of degree $d$ with complex coefficients and the shift $(Ea)_n=a_{n+1}$. For any $\delta>0$ we cannot have
$$
    \sum_{T/2\le n\le 3T}|(P(E)A)_n|
       \ \le C T^{-\delta} S_T ,\qquad
       S_T=\sum_{T/3\le n\le 4T} A_n
$$
even along an unbounded sequence of $T$. Indeed put $B_n=\chi(n/T)A_n$ for a Lipschitz cutoff supported in $[1/2,3]$, equal to one on $[1,2]$, extending sequences by zero for nonpositive indices. The commutator with each fixed shift costs $O(S_T/T)$ in $\ell^1$. Thus with $\eta=\min(1,\delta)$,
$$
    |\widehat B(\theta)|\le C' S_T\min\left(1,
                   T^{-\eta}/|P(e^{i\theta})|\right),
           \qquad\widehat B(\theta)=\sum_n B_n e^{-in\theta}.
$$
Off arcs of radius $T^{-\eta/(d+1)}$ about the finitely many unit roots of $P$, its modulus is bounded below by a constant times $T^{-d\eta/(d+1)}$ by factorization. Fourier inversion gives
$$
                     P_T\le C'' S_T T^{-\eta/(d+1)},
$$
contradicting (2) and (8). This also covers a nonzero constant polynomial.

A recurrence $\sum_{j=0}^m p_j(n)A_{n+j}=0$ with polynomial coefficients, valid for all large $n$, would give precisely the excluded estimate with $\delta=1$. Divide by $n^D$, where $D$ is the largest degree, and take $P$ to have coefficients $[n^D]p_j$. A linear differential equation with polynomial coefficients gives such a recurrence by extracting coefficients, as distinct derivative orders on each shift give falling factorials of distinct degrees. This proves the assertion. It does not constrain the value at $z=1$ by itself.

## 7. Comparing areas on a whole range of periods

Here is a refinement of (7). There are constants $C,D$ such that for $1\le T<Z$,
$$
       \sum_{T<n_x\le Z}m(x)
              \le C\sum_{\substack{x\in\mathcal P\\ T<n_x\le DZ}}m(x).
                                                                    \tag{9}
$$
It holds also on replacing $m(x)$ throughout by $m(ux)$ for any fixed primitive-ending prefix $u$, with the same constants. Letting $Z\to\infty$ removes enlargement at the upper end. In particular all nonnegative nondecreasing functions of the period have the same integrability for all words and for primitive endings, including at a critical exponent.

For this refinement use also the uniform upper chart derivative bound in [Fading §1](Fading.md) at a primitive parent. Along **any** satellite step $i$,
$$
       m(xi)\le C q_i^{-4}m(x).
$$
Indeed the multiplier derivative at the child root is given by the parent derivative times a factor of modulus $q_i^{-2}$ by [Jaswal's multiplier paper, Proposition 10.9](https://hexagonmath.org/2612.06494v1), and S Lemma 2.2 compares the child derivative there with $s_{xi}$. At satellite parents the lower bound also holds, as above.

Choose $\alpha<2$ and a fixed finite satellite menu of orders $\le Q$ such that
$$
              \sum_{i:q_i\le Q} q_i^\alpha m(xi)\ge 2m(x)
$$
at every satellite parent $x$. This is possible by the lower bound since $\sum_{q\ge2}\varphi(q)q^{-2}$ diverges, already on primes. First take $Q$, then $0<\alpha<2$ sufficiently close to 2. For a primitive or empty starting prefix $u$ and $Y\ge1$, this gives
$$
     \sum_{\substack{v\in\mathcal P\\Y<n_v\le D_0Y}}m(uv)
                      \ge c Y^{-\alpha}m(u).                    \tag{10}
$$
First append $b$ at bounded cost by Exhaustion (8). From this satellite parent take the finite menu cut first exceeding relative period $Y$. The total mass weighted by relative period to the power $\alpha$ cannot decrease, with overshoot at most $Q$. The terminal history is bounded by $\max(L_0,\log(10Q))$. Append a fixed number of doublings to reach $L_0$, followed by $d$, at bounded cost by (4) and §4. This proves (10), also showing $\beta_*<2$ by (1), or directly by the finite alphabet just used.

Fix $\alpha<s<2$, $0<\epsilon<2-s$, and put
$$
       W(x)=m(ux)\min(1,(n_x/T)^s),\qquad
       V(x)=W(x)e^{\epsilon L(x)},
$$
where $L(x)$ is (3) on the final satellite run and equals $L_0$ on primitive or empty endings.

For the sum over satellite children only,
$$
         \sum_i V(xi)\le C V(x)e^{-\epsilon(1-\rho)L(x)}.
$$
Indeed $L(xi)\le\rho L(x)+\log(10q_i)+L_0$ and $\sum_q\varphi(q)q^{s+\epsilon-4}<\infty$. Take $B'$ large so the factor is at most $1/2$ when $L(x)>B'$. Sum on the finite tree $n_x\le Z$, counting primitive endings and the root separately and absorbing the half. This gives
$$
      \sum_{n_x\le Z} V(x)
         \lesssim \sum_{\substack{n_x\le Z\\ L(x)\le B'}}W(x)
         \lesssim W(\varnothing)+
                   \sum_{\substack{x\in\mathcal P\\n_x\le D_1Z}} W(x).
$$
The last step maps each bounded-history satellite ending to an extension by a fixed string of doublings followed by $d$ as above. This map is injective among the extended words, and the cutoff weight is nondecreasing.

For the root and primitive endings with $T/2^{j+1}<n_x\le T/2^j$, apply (10) at the prefix $ux$ with $Y=T/n_x$. This pays for $W(x)$ by the mass of its primitive-ending extensions in $(T,D_0T]$ times $C 2^{-(s-\alpha)j}$. At fixed $j$ each extension has at most one such prefix, since periods at least double. Sum the geometric series and keep the terms above $T$ directly. This proves (9).

Finally one can replace the family on the right by words with any prescribed fixed suffix, allowing the constants to depend on that suffix. Append it after each primitive ending in (9) and use Exhaustion (8) with its fixed model component. This gives distinct words of comparable mass. For example at each cutoff, the part of the area tail on periods divisible by any one fixed integer carries a positive fraction of that tail. For an integer at least two take a satellite letter of that denominator.
