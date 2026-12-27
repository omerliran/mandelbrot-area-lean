# Derivatives along finite prefixes of the critical orbit

Write $f=f_c$, where $f_c(z)=z^2+c$. Starting at the critical value, put
$$
 x_j=f^j(c),\qquad D_j=|(f^j)'(c)|,\qquad x_0=c,\quad D_0=1 .
$$
Primes denote spatial derivatives. A time $n\ge1$ is admissible if every periodic orbit of least period at most $n$ is repelling. Equivalently every fixed point of $f^q$ repels for $1\le q\le n$. Define
$$
 r_n=\min\big(\{1\}\cup\{|x_j|:0\le j<n\}\big),\qquad
 d_n=\min_{0\le j\le n}D_j .
$$
The different endpoints matter. For admissible $n$, both minima are positive, since $x_j=0$ would give a superattracting cycle of period dividing $j+1$. We allow $x_n=0$.

Fix the absolute cutoff $0<\epsilon<1$ of [WeakCycles](WeakCycles.md). For a finite periodic orbit $X$ write $h_X$ for its least period and $\lambda_X$ for the multiplier at that period. Use the multipliers of the **actual parameter** $c$ and put
$$
 \begin{aligned}
 W(c)&=\sum_{X:\,1<|\lambda_X|<1+\epsilon}
                  \log\frac{2\epsilon}{|\lambda_X|-1},\\
 w_h(c)&=\max\left(\{0\}\cup
        \left\{\log\frac{2\epsilon}{|\lambda_X|-1}:
           h_X=h,\ 1<|\lambda_X|<1+\epsilon\right\}\right).
 \end{aligned}
$$
Each orbit occurs once in the sum, which may be infinite. For a finite set of periods the sum of their $w_h$ is always finite.

**Theorem.** There are absolute constants $a_*>0$, $C>0$ and $K\ge1$ with the following property. For every complex $c$ and every admissible $n$, put
$$
 V_n(c)=\max\left\{\sum_{h\in I}w_h(c):
      I\subset\{1,\ldots,n\},\quad |I|\le K(1+\log(1/r_n))\right\}.
$$
Then
$$
 \boxed{\displaystyle
       d_n\ \ge\ a_*\,r_n^C\exp\!\left(-\frac32 V_n(c)\right)
             \ \ge\ a_*\,r_n^C\exp\!\left(-\frac32 W(c)\right).}     \tag{1}
$$
In particular the bound applies when $|c|\le2$ and $|x_j|\le3$ for $j<n$. It requires no boundedness assumption on the orbit, even before the cutoff. This permits its use at escaping parameters.

Two related estimates will be useful. Every fixed point of $f^q$, $1\le q\le n$, has multiplier modulus at least $1+\epsilon e^{-V_n(c)}$. This follows by taking its least period and using the maximum for that period. Also, for some absolute $\nu>0$,
$$
                       \int_{|c|\le3} e^{\nu W(c)}\,dA(c)<\infty . \tag{2}
$$
Here $dA$ is planar area. The proof of (1) is independent of (2). We derive (2) for the full parameter disk in §7 and give an application at superattracting centers in §8.

### Proof outline

At a new strict minimum of the derivative modulus along the orbit, pull back a disk until a square root encounters the critical value. The last such obstruction gives a time difference $q$ and a scale $\rho$. There is a preimage of zero near $c$ whose inverse branch excludes the chosen preimages for smaller time differences. Packing these points bounds the number of distinct $q$ by $O(1+\log(1/r_n))$.

At the same scale we obtain inverse disks at every fixed point of $f^q$. A small value of $|f^q(y)-y|$ at a point with $|(f^q)'(y)|\le1$ then forces a loss controlled by a periodic multiplier. To avoid counting the same least period at several multiples we use the inverse disk at the **smallest** relevant multiple, and pass directly to the derivative minimum preceding that multiple.

This is a paper proof. The obstruction and orbit estimates build on the [derivative-record construction](RimReturn.md#derivation-from-a-derivative-record) and its linked Lean results. We give the details on a single choice of inverse branch throughout. The comparisons $\lesssim$ and $\asymp$ have absolute constants, with the cutoff $\epsilon$ fixed.

## 1. Stopping an inverse branch

Write $B(y,R)$ for the open disk and $\mathbb D=B(0,1)$. Suppose that $f^i(z)=y$ and $(f^i)'(z)\ne0$. Start with a target disk $B(y,R)$ and pull back along this orbit. Either an inverse of $f^i$ taking $y$ to $z$ exists on the whole disk, or there are $0\le m<i$ and $0<b<R$ such that

* the inverse of $f^i$ through $z$ exists on $B(y,b)$,
* an inverse $T$ of $f^m$ exists on a strictly larger disk about $y$, and
$$
            T(y)=f^{i-m}(z),\qquad T(x_m)=c,\qquad |x_m-y|=b .    \tag{3}
$$

To see this, start with the identity. After $j<i$ inverse steps, the branch $T_j$ of $f^j$ takes $y$ to $f^{i-j}(z)$. If its image contains $c$, the unique preimage of $c$ is $x_j$. Its distance to $y$ is positive, since $f^{i-j}(z)=c$ would give $f^{i-j-1}(z)=0$. Reduce the radius to $|x_j-y|$ in this case. On the resulting open disk $T_j-c$ has no zeros, so a holomorphic square root with the required value at $y$ gives the next inverse. Every branch is univalent by the inverse identity. If any reduction occurred, take the **last** one and use the branch just before that reduction as $T$. This proves (3), including the possibility $m=0$. See also [Gap.first_circle](MandelbrotArea/RimReturnGapCircle.lean#L59-L94).

We use Koebe quarter, growth and distortion. In particular, for a univalent map $P$ on $\mathbb D$, with $t=|v|$,
$$
 \begin{gathered}
 B(P(0),|P'(0)|/4)\subset P(\mathbb D),\qquad
 |P(v)-P(0)|\le |P'(0)|\,\frac{t}{(1-t)^2},\\
 \frac{1-t}{(1+t)^3}
 \le \frac{|P'(v)|}{|P'(0)|}
 \le \frac{1+t}{(1-t)^3}.
 \end{gathered}
$$
We will also use these inequalities after translation and rescaling.

## 2. The scale at a derivative record

If $|c|\ge2$, then $|x_{j+1}|\ge |x_j|^2-|c|\ge |x_j|$ inductively and $d_n=1$. Henceforth assume $|c|<2$. Fix an admissible $n$ and an index $1\le i\le n$ with
$$
                         D_i<D_j\quad(0\le j<i).
$$
Apply §1 with $z=c$, $y=x_i$ and $R=8D_i$. The full inverse would have image containing $B(c,2)$ by quarter. It must omit 0 because $(f^i)'(0)=0$. Thus there is a reduction. Use $m,b,T$ from (3), and set
$$
 q=i-m,\qquad H(0)=c,\qquad f^i H(v)=x_i+bv\quad(v\in\mathbb D),
 \qquad \rho=|H'(0)|=b/D_i\le8 .
$$
Here and below juxtaposition of a map with $H$ denotes composition. Call $q$ the lag of this record. Write $H_j=f^j H$ for $0\le j\le i$. All these maps are univalent, since their final composition with $f^{i-j}$ is univalent. For $j<i$ the map $H_j$ omits 0 and $H_{j+1}$ omits $c$. Consequently
$$
        H_j(0)=x_j,\qquad |H_j'(0)|=\rho D_j,\qquad
        \rho D_{j+1}\le4|x_j|^2\quad(j<i).                         \tag{4}
$$

We claim that
$$
               D_i\le D_m\le 8D_i .                                \tag{5}
$$
The first inequality is the record property. If $D_m>8D_i$ then $H_m(\mathbb D)$ contains $B(x_m,\rho D_m/4)$, hence contains $\overline{B(x_i,b)}$ since $|x_i-x_m|=b$. As $f^q$ takes $H_m(\mathbb D)$ onto $B(x_i,b)$, it takes that closed disk strictly inside itself. This forces an attracting fixed point of $f^q$, by Rouché in disk coordinates followed by Schwarz's lemma at the fixed point. This contradicts admissibility.

### Earlier visits

There is an absolute $a_0>0$ such that
$$
                         |x_j|\ge a_0\sqrt\rho\quad(0\le j<q-1).  \tag{6}
$$
Indeed, if $|x_j|^2<\rho/8$, then $x_{j+1}\in H(\tfrac12\mathbb D)$ by quarter. At its preimage the distortion bounds for $H_m$ and $H$ give
$$
 |(f^m)'(x_{j+1})|\le256D_m .
$$
Since $j+1+m<i$, we have $D_i\le D_{j+1+m}\le256 D_m D_{j+1}$. By (5), $D_{j+1}\ge1/2048$. Now (4) gives $\rho\le8192|x_j|^2$, which also holds in the complementary case. This proves (6) with $a_0=1/\sqrt{8192}$. Compare [Gap.copy_clear](MandelbrotArea/RimReturnGapCopy.lean#L99-L112).

### The last visit before the lag

The two inverse branches in (3) agree with the appropriate parts of this same chart. First,
$$
                        H_q(v)=T(x_i+bv)
$$
by local inverse uniqueness at $x_i$ and analytic continuation. Second, the map $G=H\circ H_m^{-1}$ is an inverse of $f^m$ on $B(x_m,\rho D_m/4)$, with $G(x_m)=c$ and $|G'(x_m)|=1/D_m$. It agrees with $T$ on the intersection with the larger disk of (3), since that intersection is connected and contains $x_m$.

Take a small absolute $0<\theta\le1/16$ and put $v=(1-\theta)(x_m-x_i)/b$. The point $x_i+bv$ has distance $\theta b$ from $x_m$, at most $4\theta$ times the radius of the disk of $G$. By growth, distortion and (5),
$$
       |H_q(v)-c|\le2\theta b/D_m\le2\theta\rho,\qquad
       |H_q'(v)|\asymp b/D_m\asymp\rho .
$$
Fix $\theta$ so that $\sqrt{2\theta}\le a_0/8$. Thus $\xi=H_{q-1}(v)$ satisfies $|\xi|\le a_0\sqrt\rho/8$. Distortion from this fixed $|v|=1-\theta$ back to 0 gives $D_q\asymp1$. Since $H_q$ omits $c$, quarter gives $|x_q-c|\ge\rho D_q/4$, and growth from 0 to $v$ gives $|x_q-c|\lesssim\rho$. We have proved
$$
        |x_{q-1}|\asymp\sqrt\rho,\qquad
        D_q\asymp1,\qquad D_{q-1}\asymp 1/\sqrt\rho .              \tag{7}
$$
The last assertion uses $D_q=2|x_{q-1}|D_{q-1}$. The approach to the obstruction is also used in [Gap.guided](MandelbrotArea/RimReturnGapGuided.lean#L66-L96).

## 3. Packing the possible lags

Consider any list of records as above with distinct lags. Denote the scale of the record with lag $q$ by $\rho_q$. We show
$$
                \#\{q\}\le K(1+\log(1/r_n)).                       \tag{8}
$$

Fix a record and again abbreviate $\rho_q$ by $\rho$. The critical values of $f^{q-1}$ lie among $x_j$ for $j<q-1$, by the chain rule. In view of (6) there is an inverse $S_q$ on $B(0,a_0\sqrt\rho)$ taking $\xi$ to $H(v)$. Indeed a polynomial is a covering away from its critical values, and the disk is simply connected. For $q=1$ use the identity. At $\xi$, by the chain rule, distortion at the fixed modulus $|v|$ and (7),
$$
       |S_q'(\xi)|=\frac{|H'(v)|}{|H_{q-1}'(v)|}
                         \asymp 1/D_{q-1}\asymp\sqrt\rho .
$$
As $|\xi|\le a_0\sqrt\rho/8$, distortion on this new disk gives $|S_q'(0)|\asymp\sqrt\rho$ and $|S_q(0)-H(v)|\lesssim\rho$. Growth for $H$ gives $|H(v)-c|\lesssim\rho$. Thus $y_q=S_q(0)$ satisfies
$$
        f^{q-1}(y_q)=0,\qquad |y_q-c|\lesssim\rho_q,\qquad
                         |S_q'(0)|\asymp\sqrt{\rho_q}.             \tag{9}
$$

In a band $l\le\sqrt{\rho_q}<2l$, take $s<q$ from that band. Then
$$
                 f^{q-1}(y_s)=f^{q-s}(0)=x_{q-s-1}
$$
has modulus at least $a_0 l$ by (6) at the record with lag $q$, since $q-s-1<q-1$. Hence $y_s$ is outside $S_q(B(0,a_0 l))$. By quarter and (9), $|y_q-y_s|\gtrsim l^2$. All the points in the band are within $O(l^2)$ of $c$, so comparison of disk areas bounds their number by an absolute constant. Finally $r_n\le |x_{q-1}|\lesssim\sqrt{\rho_q}$ by (7), while $\sqrt{\rho_q}\le\sqrt8$. There are $O(1+\log(1/r_n))$ dyadic bands, proving (8).

## 4. Inverse disks at all fixed points of a lag

For any lag $q$ let
$$
                          E_q=\min_{0\le j<q}D_j .
$$
There is an absolute $\alpha>0$ such that at **each** fixed point $\zeta$ of $f^q$ the inverse of $f^q$ fixing $\zeta$ exists on
$$
                   B(\zeta,\alpha\rho_q E_q).                      \tag{10}
$$

To prove this, $H(\mathbb D)$ contains $B(c,\rho_q/4)$, and all $f^j$, $0\le j\le i$, are univalent there. By (7),
$$
                   |f^q(c)-c|\asymp\rho_q,\qquad D_q\lesssim1 .
$$
Growth on $B(c,\rho_q/4)$ therefore shows that $f^q$ has no fixed point in $B(c,\tau\rho_q)$ for a sufficiently small absolute $\tau>0$. Indeed the image of that smaller disk lies within $C\tau\rho_q$ of $x_q$ for $\tau\le1/8$. By quarter, each $f^j$ with $0\le j<q$ has an inverse taking $x_j$ to $c$ on $B(x_j,\tau\rho_q D_j/4)$ with image in $B(c,\tau\rho_q)$.

Apply §1 along the fixed orbit from $\zeta$ to $\zeta$ in $q$ iterates with trial radius $\tau\rho_q E_q/8$. If a reduction occurs, (3) supplies some $j<q$ and an inverse $T$ of $f^j$ on a disk about $\zeta$ containing $x_j$, with
$$
                 T(x_j)=c,\qquad T(\zeta)=f^{q-j}(\zeta),\qquad
                 |x_j-\zeta|<\tau\rho_q E_q/8 .
$$
The inverse through $c$ from the previous paragraph agrees with $T$ on the connected overlap by equality at $x_j$. Both disks contain $\zeta$. Thus $f^{q-j}(\zeta)$ lies in $B(c,\tau\rho_q)$ although it is fixed by $f^q$. This contradiction proves (10) with $\alpha=\tau/8$. The case $j=0$ uses the identity. The argument uses an obstruction on the chosen branch, since a nearby critical value on a different branch need not prevent inversion.

## 5. Displacement near repelling fixed points

We give a local estimate that will be used for $F=f^q$. Let $F$ be any polynomial of degree at least two with all fixed points repelling. Suppose that for each fixed point $\zeta$ the inverse fixing $\zeta$ exists on $B(\zeta,R_\zeta)$. Write
$$
           u_\zeta=\min(1,|F'(\zeta)|-1),\qquad
           u_*=\min_{F(\zeta)=\zeta} u_\zeta .
$$
Then for an absolute $\gamma>0$,
$$
 |F'(y)|\le1+u_*/4
       \quad\Longrightarrow\quad
 |F(y)-y|\ge\gamma\min_{F(\zeta)=\zeta} u_\zeta^{3/2} R_\zeta .       \tag{11}
$$

### A bound on the quadratic coefficient

Fix $\zeta$ and conjugate both maps by $z\mapsto \zeta+R_\zeta z$ to work on the unit disk at 0. Write the normalized inverse as
$$
       g(z)=\beta z+b z^2+O(|z|^3),\qquad
       u=u_\zeta,\qquad \Delta=|1-\beta|\ge1-|\beta|\ge u/2 .
$$
The remainder and its derivative are bounded by absolute constants times $|z|^3$ and $|z|^2$ on $|z|\le1/4$, by Koebe growth on the half disk and Cauchy's estimates, since $|\beta|<1$. We claim
$$
                             |b|\le C\Delta/\sqrt u .                \tag{12}
$$
Otherwise take $C$ large and $t=2\Delta/|b|<2\sqrt u/C$. On $|z|=t$, $|(\beta-1)+bz|\ge\Delta$, while the remainder in $(g(z)-z)/z$ is $O(t^2)<\Delta/2$. Rouché gives a nonzero fixed point $z_1$ in that disk. Since $b z_1=1-\beta+O(t^2)$,
$$
              g'(z_1)=2-\beta+O(t^2),\qquad \Re g'(z_1)>1 .
$$
The strict inequality follows from $1-\Re\beta\ge u/2$ by choosing $C$ large. The inverse identity would make this an attracting fixed point of the normalized polynomial. This proves (12).

### A contour around each fixed point

Take $t=\delta u^{3/2}/\Delta\le2\delta\sqrt u$ with $\delta>0$ a sufficiently small absolute constant. By (12), throughout the closed disk of radius $t$,
$$
             |g'-\beta|\le2|b|t+O(t^2)\le u/8,\qquad
             |g'|\le1-3u/8 .
$$
On the boundary we have $|z-g(z)|\ge t(\Delta-u/8)\ge(3\delta/4)u^{3/2}$ by integrating the first derivative estimate. Undo the normalization and denote the image of this open disk under the inverse by $U_\zeta$ in the original plane. Univalence on a neighborhood of the closed disk gives
$$
 \begin{aligned}
     |F'|&\ge (1-3u_\zeta/8)^{-1}>1+u_\zeta/4
                                  &&\text{on }U_\zeta,\\
     |F(y)-y|&\ge (3\delta/4)u_\zeta^{3/2}R_\zeta
                                  &&\text{on }\partial U_\zeta .
 \end{aligned}
$$

Every component of $\{|F(y)-y|<T\}$ contains a fixed point, for any $T>0$. Indeed the polynomial $F-\mathrm{id}$ is proper, and its restriction to each such component maps properly and openly onto the target disk. To see closedness of its image in that disk, preimages of a converging sequence have a convergent subsequence by properness, and the limit stays in the component since components are relatively closed in the preimage. Take $T$ equal to the minimum of the displayed boundary bounds. A component containing $\zeta$ cannot cross $\partial U_\zeta$, hence is contained in $U_\zeta$. This proves (11) without requiring disjoint contours.

The exponent $3/2$ in (11) is sharp for these local assumptions. Take $F(z)=z+z^2+t^2$ for small $t>0$. The fixed points $\pm it$ have $u_\zeta\asymp t^2$ and inverse radii $1/4+t^2$ by the single critical value. At $y=-2t^2+it$ one has $|F'(y)|^2=1-4t^2+16t^4\le1$ and $|F(y)-y|=4t^3\sqrt{1+t^2}$. This example concerns the displacement lemma alone.

### A test at a prescribed derivative

There is also a version using a single inverse at the point under test. Suppose every fixed point of $F$ has multiplier modulus at least $1+u$, with $0<u\le1$, and $|F'(y)|=1+u/2$. If the inverse taking $F(y)$ to $y$ exists on $B(F(y),R)$, then
$$
                          |F(y)-y|\ge c_3 R u^{3/2}                 \tag{12a}
$$
for an absolute $c_3>0$. This version is useful for excluding a crossing of a specified derivative level when no radii at the fixed points have been given.

Translate the center $F(y)$ to 0 and scale by $R$ in both planes. The normalized inverse is
$$
      g(z)=A+\beta z+b z^2+O(|z|^3),\qquad
      |A|=|F(y)-y|/R,\quad |\beta|=(1+u/2)^{-1}.
$$
The third derivative is uniformly bounded on the quarter disk as before, by applying growth to $g-g(0)$. Every fixed point of $g$ has derivative modulus at most $(1+u)^{-1}$. Put $\Delta=|1-\beta|\ge u/3$, and suppose $|A|<c_3u^{3/2}$.

First $|b|\le C\Delta/\sqrt u$ with $C$ absolute. Otherwise on $|z|=\sigma\sqrt u$, the quadratic term dominates $A+(\beta-1)z+O(|z|^3)$ in $g(z)-z$. Indeed choose $\sigma>0$ small, then $C$ large and then $c_3$ small, using $\Delta\ge u/3$. There are two fixed points $z_1,z_2$ in this disk by Rouché, distinct since neither can have derivative 1. Taylor expansion at their midpoint with the third derivative bound gives
$$
 \frac{g'(z_1)+g'(z_2)}{2}
        =\frac{g(z_1)-g(z_2)}{z_1-z_2}+O(|z_1-z_2|^2)
        =1+O(\sigma^2 u).
$$
This contradicts the fixed point derivative bound for small $\sigma$.

Now on $|z|\le t=\delta u^{3/2}/\Delta$ we have $|g'-\beta|\le u/10$ by the coefficient bound with $\delta>0$ sufficiently small. On $|z|=t$ the linear term $(\beta-1)z$ dominates the remaining terms in $g(z)-z$, since their sum has modulus at most $|A|+tu/10<\Delta t$ after reducing $c_3$ once more. The fixed point supplied by Rouché would have derivative modulus at least $(1+u/2)^{-1}-u/10>(1+u)^{-1}$, a contradiction. This proves (12a).

## 6. Counting each least period only once

Start at the first index attaining $d_n$. Stop if this is 0. Otherwise it is a strict record $i$. Choose its lag $q$ by §2 and move to the first index attaining $E_q$ among $0\le j<q$. If that index is positive it is again a strict record. Repeat down to 0. Since $q\le i$ at each step, the positive lags strictly decrease. Fix this entire finite list $\mathcal Q$ and its choices of scales before using any weak multiplier estimate. Its length satisfies (8).

For each positive integer $h$ dividing at least one lag put
$$
                     Q(h)=\min\{Q\in\mathcal Q:h\mid Q\}.
$$
Consider a record $i$ on the list with lag $q=i-m$. For every fixed point $\zeta$ of $f^q$ let $X$ be its orbit, $h=h_X$, $Q=Q(h)$ and $u=\min(1,|\lambda_X|-1)$. We have $Q\le q$ and $h$ divides both $q$ and $Q$. We do not need $Q$ to divide $q$. By (6) and (7) at the respective records,
$$
                 \sqrt{\rho_q}\lesssim |x_{Q-1}|
                                \lesssim\sqrt{\rho_Q}.              \tag{13}
$$
When $Q=q$ use (7) for both inequalities.

### Taking a multiple of a period

As $f^Q$ fixes $\zeta$, (10) gives its inverse through $\zeta$ on the disk of radius $R=\alpha\rho_Q E_Q$ at $\zeta$. Postcomposing this inverse with $f^{Q-h}$ gives an inverse of $f^h$ fixing the same point on the same disk. Write $g$ for this last inverse in coordinates centered at $\zeta$ and scaled by $R$. Then $g(0)=0$ and $|g'(0)|=1/|\lambda_X|\le1-u/2$.

Put $k=q/h$. The iterate $g^k$ is defined on a disk of radius at least $c_1\max(1/k,u)$ for an absolute $c_1>0$. Indeed on $|z|\le c_1u$ Koebe distortion gives $|g'(z)|\le1-u/4$ for small $c_1$, so that disk maps into itself. Also, for $0<|z|<1$, Koebe growth gives
$$
              \frac{1}{|g(z)|}\ge\frac{(1-|z|)^2}{|z|}
                                      \ge\frac{1}{|z|}-2 .
$$
Starting at $|z|<1/(4k)$, every step through $k$ stays in the unit disk. The two disks are concentric, proving the stated radius.

In original coordinates $g^k$ supplies an inverse of $f^q$ at $\zeta$ with radius
$$
             R_\zeta=c_1 R\max(1/k,u).
$$
For $F=f^q$ the defect in (11) is $u_\zeta=\min(1,|\lambda_X|^k-1)\ge\min(1,ku)$. Hence
$$
             u_\zeta^{3/2}R_\zeta
                  \ge c_1 R\,u^{3/2}.                              \tag{14}
$$
If $ku\le1$ use $(ku)^{3/2}/k\ge u^{3/2}$. Otherwise use $u\ge u^{3/2}$.

### Skipping repeated multiples

At $y=x_m$ we have $f^q(y)=x_i$ and $|(f^q)'(y)|=D_i/D_m\le1$. Apply (11) with the radii just constructed at **all** fixed points of $f^q$. Take a minimizing $\zeta$ and its corresponding $h,Q,u$. By (14) and (13),
$$
             \rho_q D_i=|x_i-x_m|
                  \gtrsim u^{3/2}\rho_Q E_Q,\qquad
             D_i\ge c_2 u^{3/2}E_Q                                \tag{15}
$$
for an absolute $0<c_2\le1$. In particular, the earlier minimum $E_Q$ occurs to the first power.

Now use (15) starting at the original minimum and pass directly to the first attainment of $E_Q$. This is the index chosen immediately after using the lag $Q$ in the original recursion. It is already on our list of record indices or is the stopping index 0. All remaining lags are smaller than $Q$. By the choice of $Q(h)$ none of them is divisible by $h$. Thus a least period used in (15) can never be used again, even for a different orbit of that period.

There are at most $K(1+\log(1/r_n))$ applications by (8), increasing $K$ to at least 1. Each has $\log(1/u)\le\log(1/\epsilon)+w_h(c)$. Taking logarithms in (15) and adding through the last minimum $D_0=1$ gives
$$
       \log(1/d_n)\le
       K\big(\log(1/c_2)+\tfrac32\log(1/\epsilon)\big)
                      (1+\log(1/r_n))+\tfrac32 V_n(c).
$$
This proves (1), including the case of an empty list.

## 7. Weak multipliers at the actual parameter

For clarity, the exponential estimate for area at a variable parameter uses the continuous bound in [WeakCycles §2](WeakCycles.md#2-the-sum-of-logarithmic-distances). For each hyperbolic component $U$ denote its inverse multiplier chart by $\psi_U$, its center by $a_U=\psi_U(0)$ and its conformal radius there by $s_U=|\psi_U'(0)|$. That bound states that for each fixed $C_0>0$ the function
$$
              P(c)=\sum_U\log^+
                       \frac{C_0s_U}{\operatorname{dist}(c,\partial U)}
$$
has a positive exponential moment on $|c|\le3$. All components are included. We explain why the comparison with $W(c)$ holds even when $c$ lies outside the Mandelbrot set.

By the [uniform multiplier sheets](MultiplierSheets.md), the charts extend to a common disk $|w|<R$, $R>1+\epsilon$, with $|\psi_U(w)-a_U|\le C s_U$. Each weak orbit $X$ at $c$ gives an exact marked solution over $\lambda_X$. Continue the marking in the multiplier disk avoiding 1 to the attracting region. This yields a component $U$ of its least period, and the projection of the marking is $\psi_U$ by analytic uniqueness back along the path. In particular $\psi_U(\lambda_X)=c$. The converse for marked solutions used here imposes no condition on membership in the Mandelbrot set. One pair $(U,\lambda_X)$ determines at most one orbit. Two such markings continued on the same path into the unit disk would coincide up to a cyclic shift by uniqueness of the attracting cycle. Uniqueness of the lifts gives the same conclusion back at $\lambda_X$.

The number of possible multiplier values per $U$ is uniformly bounded. Otherwise normalize $\psi_U$ by subtracting $a_U$ and dividing by $\psi_U'(0)$. Along a sequence with unbounded valence in $|w|\le1+\epsilon$, the normalized maps have a locally uniformly converging subsequence, and the normalized targets are bounded since they are hit. Pass to a convergent subsequence of the targets as well. The limit map has derivative 1 at zero. Choose a circle of radius between $1+\epsilon$ and $R$ avoiding the preimages of the limiting target. Rouché gives bounded valence inside that circle, a contradiction.

Cauchy's estimate gives $|\psi_U'|\le C_1 s_U$ on $|w|\le1+\epsilon$. Since the unit circle maps to the boundary of $U$, radial integration gives
$$
              \operatorname{dist}(c,\partial U)
                   \le C_1 s_U (|\lambda_X|-1).
$$
Taking $C_0\ge 2C_1\epsilon$ yields $W(c)\le C_2P(c)$ by the valence bound. The function $W$ is measurable, since any finite selection of the weak orbits persists locally with continuous contributions by the implicit function theorem, giving lower semicontinuity. This proves (2).

Consequently for some $\eta>0$ the derivative bound has the simultaneous form
$$
       \int_{|c|\le3}
       \left(\sup_{n\ {\rm admissible}}\frac{r_n^C}{d_n}\right)^\eta
                              dA(c)<\infty ,
$$
with an empty supremum taken to be zero. Indeed take $3\eta/2\le\nu$ and apply (1) pointwise with the same $W(c)$ for every $n$. Admissibility for fixed $n$ is open by persistence of the simple repelling roots of all $f_c^q-\mathrm{id}$ for $q\le n$.

## 8. A period bound at centers

At a center $c=a$ of least critical period $p$, put $A=D_{p-1}$ as in [BasinScale](BasinScale.md). For absolute $C_3,L>0$ we have
$$
                       p\le C_3(2+A)^L e^{3W(a)} .                \tag{16}
$$
For $p=1$ this is immediate. Otherwise $n=p-1$ is admissible. Indeed, writing $P$ for the critical cycle, $\Omega=\mathbb C\setminus P$ is hyperbolic. The map $f:f^{-1}\Omega\to\Omega$ is a covering, and $f^{-1}\Omega$ is a proper subdomain of $\Omega$ since $f^{-1}P$ has $2p-1>p$ points. Thus $f$ strictly expands the hyperbolic metric of $\Omega$ on $f^{-1}\Omega$ by Schwarz–Pick and the covering identity. Every other periodic orbit repels.

The immediate basin at 0 has conformal radius $1/A$. As in [CascadeTime §6](CascadeTime.md#6-time-from-one-derivative-product), these immediate basins are simply connected by the maximum principle applied to the return iterates on Jordan curves. The polynomial maps them properly around the cycle. In centered disk coordinates the map from the basin at 0 is a rotation times squaring, and all the other maps are conformal isomorphisms. Thus the radius at the critical value $a$ is the square of the one at 0, while the subsequent radii multiply by the absolute derivatives, with product $A$ back to 0. This gives the formula. In particular
$$
                r_{p-1}\ge\min(1,1/(4A))
$$
by quarter and disjointness from the other phases. The conformal radii at $x_j$, $0\le j<p$, are $D_j/A^2$, including $x_{p-1}=0$. The corresponding quarter disks are disjoint inside $|z|\le2$, whence
$$
                 p\, d_{p-1}^2\le \sum_{j=0}^{p-1}D_j^2\le64 A^4 .
$$
Substitute (1) to obtain (16), for example with $L=4+2C$.

Finally [WeakCycles (1)](WeakCycles.md) at centers gives, for some $\beta>0$,
$$
            \sum_H |H|
              \left(\frac{p_H}{(2+A(a_H))^L}\right)^\beta<\infty ,
$$
where $H$ ranges over hyperbolic components with centers $a_H$ and periods $p_H$. This controls the period relative to the derivative around the cycle. This leaves open the existence of an unrestricted positive moment of the period.

## 9. Why strict repulsion matters

The condition that there be no attracting orbit through time $n$ would not suffice. At $c=1/4$ the fixed point $1/2$ is parabolic. The change of coordinates $Z=2z$ gives $T(Z)=(Z^2+1)/2$. For every other periodic orbit, telescoping $T(Z)-1=(Z-1)(Z+1)/2$ and the reciprocal identity gives
$$
              \prod_j\frac{|Z_j+1|}{2}=1,\qquad
              \sum_j\frac{1}{Z_j+1}=0 .
$$
All $|Z_j|>1$, since otherwise the invariant closed unit disk would contain the whole cycle and the product would force every $Z_j=1$. The sum gives $\Re Z_j\le-1$ at some phase, where $|Z_j+1|<|Z_j|$. At every other phase $|Z_j+1|/2\le |Z_j|$. Thus the multiplier modulus $\prod_j|Z_j|$ exceeds 2 and $W(1/4)=0$.

Yet $r_n=1/4$ for all $n$. Indeed $e_j=1/2-x_j$ decreases from $1/4$ to 0 by $e_{j+1}=e_j(1-e_j)$, and
$$
                 D_n=\prod_{j<n}(1-2e_j)
                       \le (e_n/e_0)^2\longrightarrow0 .
$$
