# A linear trace bound for the repelling fixed points of an iterate

31 December 2026. Informal proof. The new estimate is uniform even when critical values are very close. Its proof combines a trace of the pushforward of quadratic differentials with a finite interpolation on the set of critical values and attracting fixed points. It yields a [single-target area limit](SingleTarget.md) without taking powers of the multiplier or averaging over lengths.

Let $f(z)=z^2+c$, $F=f^n$, $\lambda_x=F'(x)$. We exclude parameters with finite critical orbit or a neutral periodic point, a null set by the polynomial equations and multiplier charts. For an absolute constant $C$ we claim
$$
  \boxed{\displaystyle
       \left|\sum_{\substack{F(x)=x\\|\lambda_x|>1}}
                      \frac1{\lambda_x}\right|\le Cn.}              \tag{1}
$$
This is a bound on the signed sum. Each point is included, even if its least period is smaller than $n$.

## 1. A finite norm and an extension

For a finite subset $X\subset\mathbb C$ of size $N\ge2$ set $\phi_a(z)=1/(z-a)$ and
$$
    Q_X=\left\{\sum_{a\in X}r_a\phi_a:\ \sum r_a=\sum a r_a=0\right\},
          \qquad \|\phi\|_1=\int_{\mathbb C}|\phi|\,dA/\pi .
$$
These conditions are exactly integrability at infinity for such sums. For $w:X\to\mathbb C$ put
$$
       \|w\|_X=\sup_{\phi\in Q_X,\ \|\phi\|_1\le1}
                            \left|\sum r_a w(a)\right|.
$$
This is a norm modulo affine functions $u+vz$. Write $r(z)=\operatorname{dist}(z,X)$.

We construct a complex-linear extension $w\mapsto Ew$ reproducing affine functions. It is smooth, affine near each mark and off a large disk, with
$$
                     \|\partial_{\bar z}Ew\|_\infty\le C\|w\|_X.   \tag{2}
$$
We also require control of its coefficients. There is a family $\mathcal C$ of at most $2N$ subsets of $X$, each with a fixed diameter pair $A_C,B_C$ of distance $d_C>0$, such that
$$
      Ew(z)=\sum_{a\in X} l_a(z)w(a)
           +\sum_{C\in\mathcal C} U_C(z)
                         \frac{w(B_C)-w(A_C)}{B_C-A_C},            \tag{3}
$$
where, off $X$,
$$
    |l_a(z)|\le C\frac{r(z)}{|z-a|},\qquad
    |U_C(z)|\le C r(z),\qquad \|D U_C(z)\|\le C.                    \tag{4}
$$
In particular $U_C=0$ at all marks. Below, constants denoted by $C$ in inequalities are absolute.

### Two elementary comparisons

Write $P_{AB}$ for the complex affine function fitting $w$ at distinct $A,B\in X$, and $s_{AB}$ for its slope. For $D\in X$ distinct from both and $0<d=|A-B|\le R=|A-D|$,
$$
            |s_{AB}-s_{AD}|\le C(1+\log(R/d))\|w\|_X .             \tag{5}
$$
Indeed, the rational function with residues the coefficients of this difference of slopes is, up to sign,
$$
                  \frac{B-D}{(z-A)(z-B)(z-D)} .
$$
It belongs to $Q_X$. If $R\ge4d$, the integral on $|z-A|\le2d$ is bounded by scaling, since the first two poles have separation $d$ and the third is far away. On $2d\le|z-A|\le R/2$ use $O(|z-A|^{-2})$. On the remainder use scale $R$, integrating a single simple pole up to $2R$ and a cubic tail beyond. If $R<4d$, scale $R$ and use
$$
 \frac{|B-D|}{|z-B||z-D|}\le\frac1{|z-B|}+\frac1{|z-D|}
$$
on the bounded region, with $A$ separated from the other two. This proves (5).

Consequently if $|A-B|\asymp r_0$ and $|D-A|=O(r_0)$, then
$$
                       |P_{AB}(D)-w(D)|\le C r_0\|w\|_X.           \tag{6}
$$
Multiply the slope bound by $|D-A|$, using $t\log(1/t)=O(1)$, and allow equality with either anchor. Two affine fits at pairs separated within each pair by distances comparable to $r_0$, all in a common disk of radius $O(r_0)$, therefore differ by $O(r_0\|w\|_X)$ throughout that disk. Indeed compare at both anchors of the second fit and interpolate.

### A partition off the marks

Cover $\mathbb C\setminus X$ by a smooth locally finite partition of unity $\theta_i\ge0$ with centers $z_i$, $r_i=r(z_i)$, supports in $D(z_i,r_i/100)$, bounded overlap and gradients $O(1/r_i)$. For example take a maximal disjoint family of disks of radii $r_i/1000$. Their fourfold enlargements cover by the Lipschitz bound on $r$. Use smooth bumps equal to one there and supported on eightfold enlargements, then divide by the sum. At intersecting supports radii are comparable with ratio below $1.03$, giving bounded overlap by disjointness and the gradient bound after division.

Choose a nearest mark $a$ to $z_i$. If some $b\in X$ satisfies $r_i/8\le |b-a|\le8r_i$, take $P_i=P_{ab}$. Otherwise define the cluster
$$
              C=X\cap D(a,r_i/8),\quad d=\operatorname{diam} C,
                    \quad D=\operatorname{dist}(C,X\setminus C).
$$
Here $d\le r_i/4$ and $D\ge7r_i$, taking $D=\infty$ for $C=X$. These clusters are nested or disjoint. Indeed if two intersect and $d_1\le d_2$, all points of the first are within $d_2$ of a common point and hence belong to the second. Adding $X$ and all singletons gives a finite rooted tree in which every nonsingleton node has at least two children, so there are at most $2N-1$ nodes.

Make choices depending only on $C$. Let $A,B$ be a diameter pair if $d>0$, else $A$ the singleton. Let $P_-=P_{AB}$ when defined. Let $P_+=P_{AJ}$ if $C\ne X$, with $J$ a nearest external mark to $A$, so $D\le|A-J|\le D+d$. Put
$$
                P_i=\tau_iP_-+(1-\tau_i)P_+,\qquad
                \tau_i=\frac{\log(D/r_i)}{\log(D/d)}.              \tag{7}
$$
When only one line is defined, use just that line with weight one. Define $Ew=\sum_i\theta_i P_i$ off $X$. Near each mark the singleton rule gives one fixed affine fit, so $Ew$ extends smoothly with the required values. Far away the full set rule likewise gives a single affine fit.

At intersecting supports $i,j$ we claim $|P_i(z)-P_j(z)|\le C r_i\|w\|_X$ on the overlap. For two ordinary fits this follows from (6). For two cluster rules the clusters coincide. Indeed the nearest marks are at distance at most $3r_i$, so neither is external to the other cluster. The diameter and separation bounds then give equality of the clusters. When both lines are present the change of weight in (7) is at most $C/\log(D/d)$, canceling the loss in (5), and both lines agree at $A$. If the rule at $j$ is ordinary and that at $i$ uses a cluster, the ordinary anchor nearest $z_j$ lies in that cluster. The second anchor is either in the cluster, so $d\asymp r_i$, or outside, so $D\asymp r_i$. In the first case replace $P_i$ by $P_-$ and in the second by $P_+$. The change costs $O(r_i\|w\|_X)$ since the discarded weight is $O(1/\log(D/d))$ when both lines exist. Now use (6). This proves the claim in every case. Differentiating the partition, subtracting one active fit by $\sum_i\partial_{\bar z}\theta_i=0$, gives (2).

Finally extract the inner slope terms in (7) for each cluster with $d>0$,
$$
             U_C(z)=(z-A_C)\sum_{i:C_i=C}\tau_i\theta_i(z).
$$
On these supports $|z-A_C|\le2r_i$, giving (4) for $U_C$ by the gradient estimate. The other coefficients are ordinary affine weights of bounded size at marks within $O(r_i)$, anchor terms of bounded size there, or outer slope weights $O(r_i/|A-J|)$ at $J$ and $A$. Bounded overlap proves the remaining estimate in (4). This completes the proof of (2)–(4).

## 2. The finite trace

Return to $F=f^n$ and let
$$
       V=\{f(0),\ldots,f^n(0)\},\quad
       Y=\{x:F(x)=x,\ |\lambda_x|<1\},\quad X=V\cup Y .
$$
Here $V$ contains all finite critical values of $F$, $F(V)\cap X=\varnothing$, and $F'$ is nonzero on $X$ because the critical orbit is infinite. The polynomial $f$ has at most one finite attracting cycle, so $N=|X|\le 2n$. The case $N=1$ has $n=1$ and both finite fixed points repelling. Their inverse multipliers sum to $1/(2c)$, bounded since $|c|\ge1/4$. Hence assume $N\ge2$.

The pushforward of a quadratic differential has coefficient
$$
             T\phi(z)=\sum_{F(y)=z}\frac{\phi(y)}{F'(y)^2}.
$$
By change of variables $\|T\phi\|_1\le\|\phi\|_1$. On simple fractions
$$
           T\phi_a=\frac{\phi_{F(a)}}{F'(a)}
                         +\sum_{v\in V}t_{v,a}\phi_v
                           \qquad(a\in X).                        \tag{8}
$$
Indeed a single pushforward by $f$ sends $\phi_a$ to $(\phi_{f(a)}-\phi_c)/(2a)$, and none of the relevant forward points is zero. In particular the coefficients on the right of (8) sum to zero, and their first moment is $a/2^n$, by iteration of this rule.

Define on all values on $X$ the linear map
$$
          (Rw)(a)=\frac{Ew(F(a))}{F'(a)}+\sum_{v\in V}t_{v,a}w(v).
$$
On the affine subspace $R1=0$ and $Rz=2^{-n}z$. Its norm on the quotient is bounded by an absolute constant. Indeed for $\phi=\sum r_a\phi_a\in Q_X$,
$$
       \sum r_a (Rw)(a)=\sum_b\operatorname{Res}_b(T\phi)\,Ew(b)
                    =-\int_{\mathbb C}(T\phi)(z)\,
                                      \partial_{\bar z}Ew(z)\,dm(z),
                  \qquad dm=dA/\pi .
$$
This follows by Cauchy–Green since $T\phi$ has only simple finite poles and is $O(z^{-3})$ at infinity, where $Ew$ grows at most linearly. Apply (2) and the contraction estimate. Taking the trace on the quotient and adding the affine trace gives
$$
                             |\operatorname{tr}R|\le C N .         \tag{9}
$$
For the diagonal terms of (8) the [simple pole trace calculation](OrbitOrders.md#3-deriving-the-fixed-point-formula) gives
$$
        \sum_{v\in V} t_{v,v}
                    =\sum_{F(x)=x}\frac1{\lambda_x(\lambda_x-1)}.
$$
Indeed the rational function $\sum_{F(y)=z}(y-z)^{-1}F'(y)^{-2}$ is $O(z^{-2})$ at infinity. At a fixed point its residue is $-1/(\lambda_x(\lambda_x-1))$. At $v\in V$ the forward term in (8) evaluated at $a=z$ is regular near $z=v$. The other coefficients are holomorphic in $a$ near $v$ by the one-step formula, so the residue is $t_{v,v}$. The residue theorem proves the equality.

Let $e_a$ be the data equal to one at $a$ and zero elsewhere. At $a\in Y$ the forward diagonal term in $R$ is exactly $1/\lambda_a$. Using the polynomial index identity $\sum_{F(x)=x}1/(\lambda_x-1)=0$ gives
$$
    \operatorname{tr}R
        =-\sum_{\substack{F(x)=x\\|\lambda_x|>1}}\frac1{\lambda_x}
          +\sum_{a\in V}\frac{Ee_a(F(a))}{F'(a)} .                 \tag{10}
$$
Thus an attracting multiplier close to zero makes no direct contribution. We still have to estimate the second sum. An arbitrary bounded projection would not justify dropping it.

## 3. The diagonal cost of the projection

For $a\in V$ write $b=F(a)$ and $\ell_a=r(b)/|F'(a)|$. We have
$$
                            \ell_a\le 8|b-a|.                     \tag{11}
$$
Indeed an inverse of $F$ taking $b$ to $a$ is univalent on $D(b,r(b))$, which misses the critical values. Its image contains $D(a,\ell_a/4)$ by Koebe quarter. If (11) failed, this would contain the closed disk of center $b$ and radius $r(b)$, since $r(b)\le|b-a|$. Then $F$ would map that closed disk strictly inside itself, giving an attracting fixed point in $D(b,r(b))$, impossible by the inclusion of $Y$ among the marks. Equations (4) and (11) give
$$
                 \left|\frac{l_a(F(a))}{F'(a)}\right|\le C .
$$
The other terms in (3) can be large at individual marks. For each cluster $C$ write $A=A_C$, $B=B_C$, $d=|A-B|$ and $U=U_C$. Its entire contribution to (10) is
$$
             \frac1{B-A}\left(\frac{U(F(B))}{F'(B)}
                              -\frac{U(F(A))}{F'(A)}\right).       \tag{12}
$$
This includes the case of an endpoint in $Y$, whose term is zero since $U$ vanishes on $X$.

Set $\ell_a=0$ for $a\in Y$. If both endpoints have $\ell_a\le64d$, (4) bounds (12) by an absolute constant. Otherwise choose an endpoint $a$ with $\ell_a>64d$. Write $b=F(a)$ and $r_0=r(b)$. The inverse on $D(b,r_0/2)$ covers $D(a,\ell_a/8)$. Thus $F$ is univalent there and maps it into $D(b,r_0/2)$. On the entire segment $[A,B]$ distortion and the logarithmic derivative bound for univalent functions give
$$
       |F'(z)|\asymp |F'(a)|,\qquad
       |F''(z)/F'(z)|\le C/\ell_a,\qquad r(F(z))\le 3r_0/2 .
$$
The real derivative of $U(F(z))/F'(z)$ along this segment has norm bounded by
$$
      \|D U(F(z))\|+
       \frac{|U(F(z))|}{|F'(z)|}\left|\frac{F''(z)}{F'(z)}\right|
                 \le C+C\frac{r_0}{|F'(a)|\ell_a}\le C'.
$$
This proves the bound for (12). There are at most $2N$ clusters. Together (9)–(12) prove (1).

The argument does not give the same bound for the sum of the **absolute values** of the inverse multipliers. The opposite signs in (12) and the cancellation of the attracting terms in (10) are both used.

### A shorter verification of the cluster estimate

In fact for any smooth Lipschitz $U$ vanishing on $V$ one has
$$
            \operatorname{Lip}\left(\frac{U\circ F}{F'}\right)
                         \le 5\operatorname{Lip}(U)
$$
after extending by zero at the critical points. Indeed wherever $F(z)\notin V$, the inverse $h$ through $z$ is univalent on the disk of radius $\operatorname{dist}(F(z),V)$ centered at $F(z)$. The univalent second coefficient bound gives
$$
    \left|\frac{F''(z)}{F'(z)^2}\right|=
       \left|\frac{h''(F(z))}{h'(F(z))}\right|
                         \le\frac4{\operatorname{dist}(F(z),V)}.
$$
Use $|U(F(z))|\le\operatorname{Lip}(U)\operatorname{dist}(F(z),V)$ when differentiating the quotient. At a critical point of local degree $k$ the numerator is $O(|z-z_0|^k)$ and the denominator has order $k-1$, so the extension is continuous. Each segment meets the finite exceptional set only finitely often. This proves the bound and gives (12) directly.
