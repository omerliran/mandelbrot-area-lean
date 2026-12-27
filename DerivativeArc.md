# Where differentiation removes the conjugate pairing

Informal argument, December 27. Put $J(Q)=\sum_{Q(x)=0}|x|^2$ with multiplicities. The [collision-root limit](CollisionRoots.md) is $a=|M|/\pi$. We recover this same scalar as the initial logarithmic coefficient in a sequence of ordinary differentiations. At the other end a fixed positive fraction of the whole sequence has an exact rational formula. The two ends cannot be joined by analytic continuation of this formula.

Use $P_0(z)=z$, $P_{m+1}(z)=P_m(z)^2+z$, $D=2^m\ge8$ and
$$
 R_D(z)=\sum_{j=0}^{D/2}(z/8)^j,\qquad
 Q_{m,t}(z)=P_m(z)+tR_D(z),\qquad
 J_k=\frac1{D^2}\sum_{j=1}^{D^2} J\left(Q_{m,j/D^2}^{(k)}\right).
$$
All the inputs are rational polynomials. This small auxiliary polynomial supplies a lower bound inside $M$ in the mean. It disappears exactly once $k>D/2$. With $n=D-k$, let
$$
             S_n=\frac n4+\frac{n(n-1)}{4(D-1)},\qquad
             W_k=J_k-S_n .
$$
Here are the results.

1. $W_k$ is twice the mean sum of squared imaginary parts. The sequence $W_k/(n(n-1))$ is nonincreasing in $k$ as long as $n\ge2$.
2. For **every** $1\le k=o(D)$, including $k=1$,
$$
        \boxed{\qquad
      \lim_{m\to\infty}\frac{J_0-J_k}{2k\log(D/k)}
       =\lim_{m\to\infty}\frac{W_0-W_k}{2k\log(D/k)}
       =a .\qquad}                                                  \tag{1}
$$
3. There is an absolute $c>0$ such that for every $1\le n\le cD$,
$$
       \boxed{\qquad J_{D-n}=J(P_m^{(D-n)})=S_n,\qquad W_{D-n}=0 .\qquad}   \tag{2}
$$
In fact those derivatives have only simple real roots. The proof in §4 works for **all** real polynomials with uniformly bounded complex roots and uniformly positive second centered holomorphic moment. No hypothesis on the proportion of real roots of the input is needed. For the present sequence §7 verifies $c=1/10000$ for large $D$ and proves that with at least $D/729$ degrees left the nonreal contribution is of order $D$.

The limit in (1) also holds for a single fixed $t$ in place of the grid for Lebesgue-almost every $t\in[0,1]$, simultaneously for every indicated sequence of $k$. The assertion in (1) for $t=0$ alone is not being inferred from this. In (2) there is no averaging or generic qualification.

## 1. The real polynomial part and monotonicity

The centroid of $P_m$ is $-1/2$ and the second centered moment without conjugation is $1/4$. For $P_1$ this is immediate and from then on squaring repeats the roots and addition of $z$ leaves the two relevant coefficients unchanged. The perturbation leaves them unchanged too. For a centered monic polynomial of degree $D$ with roots $x_i$ put $s^2=D^{-1}\sum x_i^2$. Its coefficient at degree $D-2$ is $-Ds^2/2$. Passing to the monic derivative of degree $n$ multiplies this coefficient by $n(n-1)/(D(D-1))$. Thus the sum of squares without conjugation is $S_n$ after translating back. This proves the first description of $W_k$ since $|x|^2-\Re(x^2)=2(\Im x)^2$.

For a real polynomial of degree $n$ compress the diagonal matrix of its roots to the orthogonal complement of the unit constant vector $u$. The characteristic polynomial of the compression is the monic derivative, by the cofactor formula applied to the resolvent in the direction $u$. In a unitary triangularization of this compression the diagonal of its Hermitian imaginary part consists of the imaginary parts of the new roots. The squared sum of this diagonal is bounded by the squared Frobenius norm. If $Y$ is the diagonal of the original imaginary parts, that norm squared is
$$
      \operatorname{Tr}Y^2-2\|Yu\|^2+|u^*Yu|^2
           =(1-2/n)\operatorname{Tr}Y^2 .
$$
The last scalar vanishes by reality. This proves the stated monotonicity for each polynomial and hence also after averaging.

## 2. Sublinear orders in the exterior

Write $dm=dA/\pi$, $G$ for the exterior Green function extended by zero, and
$$
              H_k=P_m^{(k)}/k!,\quad T_k=R_D^{(k)}/k!,\quad
              N_k=\binom Dk .
$$
All roots involved lie in $|z|<3$. For $|z|\ge3$ we have $|P_m(z)|\ge(3/2)(2|z|/3)^D$ by induction, strictly larger than $|R_D(z)|$ since the latter is at most $(1+D/2)\max(1,(|z|/8)^{D/2})$. Apply Gauss–Lucas to derivatives. All integrals in §§2–3 are on $|z|\le4$ unless specified otherwise.

We prove for $1\le k=o(D)$ that
$$
       \int\big(\log^+|H_k|-DG\big)\,dm
                 =(16-a+o(1))\,k\log(D/k).                          \tag{3}
$$
For $k=0$ the integral is $O(1)$ since $\log^+|P_m|=DG+O(1)$ uniformly on fixed disks. The latter follows by telescoping the recurrence. It also gives a fixed Hölder exponent $\beta>0$ for $G$ on these disks. Indeed $\log^+|P_j|$ has Lipschitz constant at most $C^{j+1}$, by bounding $|P_j'|/\max(1,|P_j|)$ recursively. In this bound use $|P_{j+1}|\ge|P_j|^2-|z|$ for large $|P_j|$. Balance this Lipschitz estimate for $2^{-j}\log^+|P_j|$ against the uniform error $O(2^{-j})$ in approximating $G$.

Cauchy's bound at radius $(k/D)^{1/\beta}$ now gives
$$
          \log^+|H_k|\le DG+C k\log(D/k)
$$
for $k/D$ small. At every point of $M^\circ$, Cauchy's bound on a fixed interior disk instead gives $\log^+|H_k|=O_z(k+1)$.

For a lower bound we use a coefficient estimate for an exponential. Suppose
$$
             \exp\left(v+\sum_{j\ge2}d_jv^j\right)=\sum_{i\ge0}a_i v^i,
        \qquad |d_j|\le C_0^j B^{1-j}.
$$
If $k\le c_0 B$ for a sufficiently small constant depending on $C_0$, then
$$
             \log|a_k|=-\log k!+O(k^2/B).                           \tag{4}
$$
Indeed $i a_i=a_{i-1}+\sum_{j=2}^i j d_j a_{i-j}$. Assuming $|a_{l-1}|\le2l|a_l|$ through $l=i-1$ bounds the absolute error divided by $|a_{i-1}|$ by $\sum_{j\ge2} j C_0^j(2i/B)^{j-1}\le C_1 i/B\le1/2$. This proves the next inequality and summation of the log errors proves (4).

Let $g=G(z)>0$, $B=Dg$, and first assume $B\ge C_2 k$ for a large absolute constant. Use a local logarithm $f$ of $P_m$ at $z$. There are constants independent of $m,z$ for which
$$
 \begin{aligned}
      |f'(z)|&\ge c B,\\
      f(z+v/f'(z))-f(z)&=v+\sum_{j\ge2}d_jv^j,\qquad
                     |d_j|\le C_0^j B^{1-j}.
 \end{aligned}                                                      \tag{5}
$$
Here are details. Write $\Phi$ for the exterior map and $\Psi$ for its inverse, $w=\Phi(z)$. In the coordinate $\xi$ given by $Z(\xi)=\Psi(w e^\xi)$, work on $|\xi|\le c_1g$ with fixed $c_1>0$ small enough for injectivity and $c_1\le1/2$. This is possible since $g$ is bounded here. The images stay in a fixed disk. The [exterior orbit estimate](OrbitSamples.md) gives
$$
         f(Z(\xi))=\mathrm{const}+D\xi+O(e^{-B/2})
$$
with an analytic error, by taking a log of $P_m(Z(\xi))/(we^\xi)^D$. Hence $|f'(z)Z'(0)|\asymp D$ by Cauchy, and $|Z'(0)|\le C/g$. The image contains a disk of radius $c g|Z'(0)|$ by Koebe quarter. On it $|f-f(z)|\le C B$, so Cauchy's bound in the $v$ coordinate proves (5).

Consequently
$$
     \log|H_k(z)|=DG(z)+k\log|f'(z)|-\log k!+O(1+k^2/B).
$$
In this region it is at least $DG-O(k)$ by (5) and $B\ge C_2 k$. At a fixed exterior point $|f'|\asymp_z D$, so $(\log^+|H_k|-DG)/(k\log(D/k))\to1$. On the remaining region $DG<C_2 k$ the lower bound for $\log^+|H_k|-DG$ is automatic. These estimates and [nullity of the boundary](swarm/exceptional/ZeroExceptional.lean) prove (3) by dominated convergence.

## 3. Taking out the log cutoff

For $0\le k=o(D)$, uniformly on the disk,
$$
              e^{-C(k+1)}\le |T_k|\le 2 .
$$
Indeed for the infinite geometric series the answer is $8^{-k}(1-z/8)^{-k-1}$. In the binomial sum the omitted tail is bounded by $8^{-k}(2/3)^{D/2-k}4^{k+1}$, by comparing $|z|/8\le1/2$ with $3/4$. In particular the lower bound holds for large $D$.

Let $L=D^2$, $t_j=j/L$ and define
$$
                 I_k=\frac1L\sum_{j=1}^L\int\log|H_k+t_j T_k|\,dm .
$$
We claim
$$
                     I_k=\int\log^+|H_k|\,dm+O(k+1).                \tag{6}
$$
The upper bound is immediate, and both bounds hold pointwise with error $O(1)$ when $|H_k|\ge4$. Else factor out $T_k$ and order the grid by distance to $-H_k/T_k$. The $i$th closest point for $i\ge2$ has distance at least $(i-1)/(2L)$. The mean of the negative logs from these distances is bounded by a constant. It remains to control the exceptional integral at the closest point.

Partition the region in question into measurable sets $E_j$ according to this closest point with ties broken in order. Each $H_k+t_jT_k$ has degree at most $D$ and leading coefficient $N_k\ge1$. Its integrated negative log on $E_j$ is therefore at most
$$
                 C D\,m(E_j)\log(16e/m(E_j)),
$$
by integrating the negative log of each linear factor first over a centered disk of the same area. Summing and dividing by $L$ costs $O(D\log(2L)/L)=o(1)$ by concavity. This proves (6).

For a single $t$ chosen uniformly from $[0,1]$, the term replacing the grid-distance loss is at most
$$
                 Z_{m,k}(t)=\int\log^-|t+H_k/T_k|\,dm .
$$
Here $\log^- x=\max(0,-\log x)$. Jensen's inequality gives $\mathbb E e^{Z_{m,k}/32}\le C$ by integrating $|t-b|^{-1/2}$ over the unit interval. One may always define the quotient away from the isolated zeros of $T_k$ and use this last estimate for all $0\le k\le D/2$. The union bound and Borel–Cantelli give $Z_{m,k}(t)=O(\log(m+2)+\log(k+2))$ simultaneously for all such indices and almost every fixed $t$. These extra errors at orders 0 and $k$ are $o(k\log(D/k))$ for every $1\le k=o(D)$.

Lastly the disk integral of $\log|z-x|$ for $|x|\le4$ is $16(\log4-1/2)+|x|^2/2$. Thus
$$
             I_k=16\log N_k+16n(\log4-1/2)+J_k/2 .
$$
Subtract the order-zero formula, using $\log N_k=k\log(D/k)+O(k)$, (3) and (6). This proves (1) since $S_D-S_{D-k}=O(k)$. The same proof works with the almost-everywhere estimates just given.

## 4. A linear range of entirely real roots

We give a self-contained argument because bounds for each fixed remaining degree would not suffice here. Let a monic **real** polynomial of degree $D$ have roots $x_1,\ldots,x_D$ after translating their mean to zero. Suppose
$$
           |x_i|\le R,\qquad s^2=D^{-1}\sum x_i^2\ge b>0
$$
with fixed $R,b$. Write $h_n$ for its monic derivative of remaining degree $n$, including $h_0=1$. We prove that $h_n$ has simple real roots whenever $1\le n\le cD$ for a constant $c=c(R,b)>0$.

Use the falling factorial $(D)_j$ and elementary symmetric polynomials $e_j$. With
$$
       A(t)=\sum_{j=0}^D \frac{(-1)^j e_j(x_1,\ldots,x_D)}{(D)_j}t^j,
               \qquad h_n(x)=n![t^n]e^{xt}A(t),
$$
the second identity follows by differentiation. There is a constant $\rho>0$ depending only on $R$ such that $A(t)\ne0$ on $|t|\le\rho D$. Indeed, setting all arguments equal to $y$ gives $\sum_{j=0}^D(-yt)^j/j!$, nonzero on $|y|<2R$ by comparison with the exponential. For $|yt|\le D/20$ the tail is at most $2(e/20)^{D+1}<e^{-D/20}$.

Here is the polarization step. For a symmetric polynomial affine in each variable, if the diagonal specialization $p(y)$ in the $l$ remaining variables has no zero in a disk, then after fixing one variable at any point $a$ in that disk the new diagonal $p(y)+(a-y)p'(y)/l$ also has no zero there. Otherwise $y\ne a$ and $1/(y-a)$ is the average of the reciprocals $1/(y-\xi)$ over the roots of $p$, padding with zeros to length $l$. These reciprocals lie in a closed disk, the image of the exterior including infinity under this fractional linear map. It excludes $1/(y-a)$, a contradiction. Induction proves the assertion about $A$.

Write $A'/A=\sum_{j\ge0}d_j t^j$. Then
$$
       d_0=0,\qquad d_1=-\omega,\quad
       \omega=s^2/(D-1),\qquad |d_j|\le C^{j+1}D^{-j}\quad(j\ge1).
$$
Indeed $|A(t)|\le e^{R|t|}$ by expansion. On $|t|=\rho D$, the real part of the analytic log starting at zero has mean zero and upper bound $R\rho D$. Its absolute mean is at most $2R\rho D$, giving the coefficient bounds by Fourier extraction and differentiation. The first two values follow directly. Consequently
$$
        h_{l+1}=x h_l-\omega l h_{l-1}
                  +\sum_{j=2}^l d_j (l)_j h_{l-j}.                   \tag{7}
$$
In particular all zeros of $h_n$ have modulus $\le C_1\sqrt{n/D}$ for $n/D$ sufficiently small. Put $u=\sqrt{n/D}$ and evaluate (7) for $0\le l<n$ at a zero $\lambda$, dividing by $u^l$. Pick $l$ at which $|h_l(\lambda)|/u^l$ is largest among these indices. The omitted terminal value is zero. This gives
$$
           |\lambda|\le u+\sum_{j\ge1} C^{j+1}u^j\le C_1u .
$$

To get interlacing we need a bound in the opposite direction down the recurrence. At a zero $\lambda$ of $h_n$, put $T=B\sqrt{nD}$ for a fixed large $B$, and define
$$
           Z_i=\frac{(n-1)_i}{T^i}|h_{n-1-i}(\lambda)|
                       \quad (0\le i\le n-1),\qquad Z_*=\max_i Z_i.
$$
For $1\le i\le n-1$ solve (7) with $l=n-i$ for the term $\omega l h_{l-1}$. Multiplying by $(n-1)_i/(\omega l T^i)$ gives
$$
       Z_i\le
       \left(\frac{|\lambda|}{\omega T}+\frac n{\omega T^2}
                    +\sum_{j\ge2}\frac{|d_j|T^{j-1}}\omega\right)Z_* .
$$
Here the term with $h_n$ is zero for $i=1$. The first two terms are at most $C_1/(bB)+1/(b B^2)$. The series is bounded by $b^{-1}\sum_{j\ge2} C^{j+1}(B\sqrt{n/D})^{j-1}$. Fix $B$ large and then $c$ small so the whole parenthesis is below $1/2$. Thus $Z_*=Z_0>0$, since the last entry involves $h_0=1$. Now at $l=n$ in (7),
$$
     |h_{n+1}(\lambda)+\omega n h_{n-1}(\lambda)|
             \le\omega n |h_{n-1}(\lambda)|
                   \sum_{j\ge2}|d_j|T^{j-1}/\omega
             <\tfrac12\omega n|h_{n-1}(\lambda)|.
$$
For real $\lambda$ this fixes the sign. Starting with $h_1=x$, the signs alternate at the simple roots of $h_n$ and give a root of $h_{n+1}$ in each gap and one beyond each end by monicity. This proves strict interlacing and the claim by induction.

For the polynomials here take $R=4$, $b=1/4$ and decrease $c$ below $1/2$. This proves (2).

## 5. Two different forms of the continuation problem

First pass to a macroscopic curve. Write $B=\int |z|^2\,d\mu$ where $\mu$ is harmonic measure at infinity. Then $J_0/D\to B$ by (6) at order zero and disk integration of $G$. Here $B=1+\sum_{j\ge0}|b_j|^2\ge5/4$ by the circular mean for the inverse exterior map, since $b_0=-1/2$. There are subsequences along which $J_{\lfloor xD\rfloor}/D$ converges at every $0\le x\le1$ to a nonincreasing function $j(x)$, by §1 and monotone compactness. Take $J_D=0$. Every such function satisfies
$$
 \begin{aligned}
         j(x)&=\frac{1-x}4+\frac{(1-x)^2}4 &&(1-c<x<1),\\
         j(x)&=B-2a x\log(1/x)+o(x\log(1/x)) &&(x\downarrow0).
 \end{aligned}
$$
For the second claim, if it failed along $x_i\downarrow0$, choose successively large $D$ in the subsequence approximating $j(x_i)$ and $B$ to $o(x_i\log(1/x_i))$, with $x_iD\to\infty$. This contradicts (1). Hence there is no real analytic continuation on the connected interval $(0,1)$ giving this curve from its polynomial part. In fact the limiting polynomial gives $1/2$ at zero, strictly less than $B$.

There is a stronger issue in going from positive fractions of the degree to the first few derivatives. Let $L\to\infty$, $L=o(D)$, and modify the input to
$$
             P_m(z)+tR_D(z)+s(4z)^L .
$$
Use the grid of §3 independently for $s$ and $t$, and denote the resulting mean statistic by $\widetilde J_k$. For large $m$ all roots remain in $|z|<3$ as before, since $(4|z|)^L=o((2|z|/3)^D)$ uniformly for $|z|\ge3$. Then
$$
            \widetilde J_k=J_k\qquad(k>L)
$$
exactly, including **all** derivative polynomials themselves with the coupling by $t$. But for $1\le k=o(D)$,
$$
 \boxed{\quad
       \frac{\widetilde J_0-\widetilde J_k}{2k\log(D/k)}
       =a-\left(a-\frac1{16}\right)
                  \frac{\log^+(L/k)}{\log(D/k)}+o(1).
       \quad}                                                       \tag{8}
$$
For instance $L=\lfloor D/\log D\rfloor$ gives **$1/16$** at the first derivative. Every fixed positive fraction of the differentiation sequence is eventually unchanged. Even the value at zero of the macroscopic curve is unchanged.

To prove (8), put $U_k=\binom Lk4^L z^{L-k}$ if $k\le L$ and zero otherwise. For each $s$ the averaging in $t$ in (6) gives the integral of $\log^+|H_k+sU_k|$ to error $O(k+1)$. Averaging this over $s$ gives the integral of
$$
                M_k=\log\max(1,|H_k|,|U_k|)
$$
to additional error $O(1+L\log(D)/D^2)$. Indeed if $|H_k|>2|U_k|$ the loss is bounded. Otherwise order the grid by distance to $-H_k/U_k$, when $U_k\ne0$. The loss is bounded in the mean except possibly for one point, which costs at most $(\log 2+\log^+|U_k|)/D^2=O((1+L)/D^2)$ by the cutoff. This reasoning also covers $k=0$.

Write $p_k=\log^+|H_k|$ and $q_k=\log^+|U_k|$, with $\log^+0=0$. We have
$$
      |p_k-p_0|+|q_k-q_0|\le Ck\log(D/k)
$$
for $k\ge1$, $k=o(D)$. For $p$ use §2. For $q$ with $k\le L$, on $|z|\ge1/4$ the log change before cutoff is $\log\binom Lk-k\log|z|$. On the smaller disk $|U_k|\le4^k\binom Lk$. For $k>L$ use $q_0\le L\log16$.

At each fixed exterior point, both maxima are eventually attained by $p$ since $L=o(D)$, and $(M_k-M_0)/(k\log(D/k))\to1$. For $|z|<1/4$ the perturbation cannot produce a nonvanishing limiting ratio. If $L/k\to\infty$, its negative term $L\log|4z|$ dominates, and if $L/k$ stays bounded, $q_k=O(k)$, with $z=0$ immaterial. For an interior point with $|z|>1/4$, $p_k=O_z(k+1)$ and $p_0=O(1)$, while
$$
          q_k-q_0=k\log^+(L/k)+O_z(k)
$$
by the binomial estimate, including a possible cutoff. These assertions suffice along every subsequence by passing to further subsequences if needed. The small disk has mass $1/16$, and the boundary and the circle are null. Integrating and subtracting the leading coefficient contribution as in §3 proves (8). The order-zero change is $O(1+L)$ by the same bounds.

Thus the complete real-rooted part can be calculated, and even the full list of polynomials after any fixed positive fraction of the differentiations can miss the change in (8). A solution through this method still has to control the transition to sublinear orders for the exact input.

## 6. Where the real formula is already impossible

We can locate a substantial interval on which (2) **must** fail. If $n/D\to q>1/29$, then
$$
          \liminf\frac{W_{D-n}}D
                \ \ge\ \frac{q^3(29q-1)}{8(7+3q)^2}>0 .             \tag{9}
$$
This works even without the perturbation, and also for the modified input in §5. Thus disappearance of the nonreal contribution requires differentiating away asymptotically at least $28/29$ of the degree.

Indeed for the centered variable $y=z+1/2$ the starting quartic is $y^4-y^2/2+y-7/16$. Hence the second through fourth holomorphic moments of the centered roots are $1/4,-3/4,9/16$, unchanged at every subsequent squaring and addition. All auxiliary terms here leave the first four moments unchanged for large $D$. Passing to the monic derivative of degree $n$ multiplies each coefficient at offset $j$ by $(n)_j/(D)_j$. Thus its centered moments (normalized by $n$) tend to
$$
            m_1=0,\quad m_2=q/4,\quad m_3=-3q^2/4,\quad
                           m_4=q^2/8+7q^3/16.
$$
For the fourth moment the finite expression before passing to the limit is
$$
     \frac{n(n-1)^2}{32(D-1)^2}
       -\frac{(n-1)(n-2)(n-3)(D-18)}{32(D-1)(D-2)(D-3)} .
$$
Take $Y=y^2+3qy-q/4$. Its mean square **without** conjugation tends to $q^2(1-29q)/16$. But $\Re Y^2\ge-(\Im Y)^2$ and $|\Im Y|\le(7+3q)|\Im z|$ by the root bound. This gives (9) directly.

In particular this obstruction already uses only the top four coefficients. At the other end, (8) shows how much a single term far down the polynomial can still change.

## 7. Two explicit fractions

Here is a sharper separation, using only [exact rational checks](check_derivative_arc.py) in the finite parts. For all sufficiently large $m$,
$$
 \begin{aligned}
    n\le D/10000 &\quad\Longrightarrow\quad W_{D-n}=0,\\
    n\ge D/729   &\quad\Longrightarrow\quad W_{D-n}\ge c_2D
                                  \quad\text{for some }c_2>0.
 \end{aligned}                                                       \tag{10}
$$
These assertions are also valid without the perturbation. The second is uniform even over individual polynomials in the grids.

### The real side

Use §4 for the original polynomial, since all the perturbations have disappeared at these orders. Its centered roots have modulus at most $5/2$. In the polarization argument use the disk of radius $2.6$ and $|t|\le D/10$. For large $D$ the same tail comparison holds, since $0.26e^{1.26}<1$. Thus
$$
              |D^j d_j|\le12(j+1)10^j .
$$
Indeed the real part of $\log A$ has upper bound $D/4$ on this circle. Write $c_j=\lim D^j d_j$ for $j<40$. These finite limits are obtained as follows, with $h=1/D$ and $m_l$ now denoting the centered moments of the input. For each $l\le40$ the moment is constant from $D=128$ onwards by the squaring rule. Set $w_0=1$ and form
$$
     j w_j=-\sum_{l=1}^j m_l h^{l-1} w_{j-l},\qquad
     [t^j]A=w_j \Big/\prod_{i=1}^{j-1}(1-ih)\quad(j\ge1).
$$
These are Newton sums. The script checks the vanishing through degree $j-1$ in $h$ of $[t^j](A'/A)$ and takes its coefficient of $h^j$.

Put $q=1/10000$, $u=1/200$, $y=1/16$. For $0<v<1/10$ let
$$
       E(v)=\sum_{j=2}^{39}|c_j|v^j+
                     12(10v)^{40}\frac{41-40(10v)}{(1-10v)^2}.
$$
This bounds the limiting upper sum of the absolute scaled terms starting at $j=2$. Use the constant $u$ instead of $\sqrt{n/D}$ for the root bound in §4. With $n\le qD$ it gives a bound uniform over these degrees of
$$
          |\lambda|\le r+o(1),\qquad r=u+q/(4u)+E(q/u).
$$
Now set $T=yD$ in the estimate on $Z_i$. The parenthesis in that estimate is at most
$$
             4\left(r/y+q/y^2+E(y)/y\right)+o(1).
$$
The script verifies $r<11/1000$ and that the expression inside the large parentheses is below $49/200$. Hence the bound is strictly less than one, sufficient for both the maximum argument and the strict sign at a root. This proves the first line of (10).

### The obstruction from a single real ray

For the second line it suffices by §1 to treat $n=\lceil D/729\rceil$, since the normalized imaginary energy increases with remaining degree. We show that no subsequence at that degree can have $W_{D-n}/D\to0$, even allowing a choice of one grid polynomial at every step. If there were such a subsequence, take a weak limit of its root measures with each root given mass $1/D$. The limit would be a positive **real-line** measure of mass $q=1/729$ supported in $[-3,3]$.

Here use the original coordinate before centering. Write $C_n(z)$ for the logarithmic derivative of the polynomial of remaining degree $n$, divided by $D$, and $K_n$ for its inverse at infinity, so $K_n(s)=(n/D)/s+O(1)$ at zero. Differentiation gives
$$
       C_{n-1}=C_n+D^{-1}C_n'/C_n,\qquad
       K_{n-1}=K_n-\frac1{Ds}+O(D^{-2}) .                           \tag{11}
$$
The second estimate is coefficientwise in Laurent series. Inverting the first formula to first order gives the displayed term by cancellation of $C_n'$. The errors are uniform for each fixed order while $n/D\ge q/2$, since inverse coefficients are polynomials in finitely many bounded moments and the reciprocal of the mass. Initially $C_D$ converges as a germ at infinity to $L=\Phi'/\Phi$ by the exterior estimate and the root bound, with the auxiliary terms immaterial because the same top coefficients agree to every fixed order. Summing (11), the Cauchy transform $C$ of the putative real-line measure therefore satisfies as analytic germs
$$
       C\left(x-\frac{1-q}{L(x)}\right)=L(x)\qquad\text{at infinity}.   \tag{12}
$$

We show that $x\mapsto x-(1-q)/L(x)$ is a real analytic increasing bijection of $(1/4,\infty)$ onto the **entire** real line, with positive derivative. For $x>1/4$ write
$$
       U_j=2^j P_j/P_j',\qquad U=1/L=1/G'(x),\qquad
       U_{j+1}-U_j=\frac{2^{j+1}x-U_j}{1+2P_jP_j'} .
$$
All values and derivatives here are on the positive ray. The sequence increases to $U$ since $P_j$ has positive nonzero coefficients, minimum degree one, and the exterior asymptotic is locally analytic there. Also $U(x)\to\infty$ as $x\downarrow1/4$, since $U_j(1/4)\ge 2^j/(4(j+1))$ by the recursion.

For $j\ge2$ the increments are nonincreasing in $x$. To see this, abbreviate $P=P_j$, let $I=xP'/P$, $V=xI'\ge0$ (mean and variance of the exponents weighted by the terms), and $b=2PP'/(1+2PP')$. The log derivative of the increment with respect to $\log x$ is
$$
            1+\frac{V}{I(2I-1)}-b\left(2I-1+\frac VI\right).
$$
It is nonpositive if $4P'(xP'-P)\ge1$. This holds already at $j=2$, $x=1/4$, and both factors can only increase in $x$ and $j$, since the successive polynomials increase coefficientwise. It follows that $U'\le U_4'$. The required strict bound $(728/729)U_4'<1$ reduces, writing $P=P_4$ and $d=728/729$, to
$$
            16d\,P P''-(16d-1)(P')^2>0
                                      \qquad(x\ge1/4).
$$
The script verifies positivity by Bernstein coefficients on successive intervals with endpoints $1/4,1,4,6,7,8,9,10,12$, then by ordinary positive coefficients in $x-12$. This proves the derivative assertion and the left limit. At $+\infty$ the map is asymptotic to $qx$.

Consequently (12) continues $C$ across each real point with **real** values there. More explicitly, invert the real analytic bijection on local complex disks along any compact subinterval starting at a sufficiently large real point. These continuation germs agree with the upper half-plane Cauchy transform by uniqueness on overlapping upper half-disks. Stieltjes inversion would now give zero measure on every real interval, contradicting the mass $q$. This proves (10).

These rational tests determine intervals of equality and strict inequality in the trace comparison. They do not evaluate the initial coefficient (1).
