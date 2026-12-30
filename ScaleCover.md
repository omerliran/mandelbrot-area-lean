# A logarithmic covering threshold from successive first entries

Informal proof for review, 30 December 2026. This proves the covering of centers used in [ReturnDomains](ReturnDomains.md). It uses [FirstEntry](FirstEntry.md) and the [local cubic estimate](Cubic.md).

Let $x_i=f_a^i(0)$ at an exact period $q$ center $a$, $2\le q\le n$. Write $y_i=|x_i|$, $D_i=\prod_{j=1}^i2x_j$, $D_0=1$, $d_i=|D_{i-1}|$ and $L=\log d_q$. We use the cubic lower bound $d_i y_i\ge c n^{-3}$ for $i<q$, and the good dyadic scales and collision estimates in FirstEntry, with $N=q-1$ and fixed $K=2^{48}$.

Put $\lambda=\log(2n)$. There are absolute $C_0,C_1$ with the following property. If
$$
                       g\ge C_0\lambda,\qquad L\ge 2 C_1 g\lambda                           \tag{1}
$$
there is a $p$ dividing $q$, $2\le p\le q$, with
$$
   \boxed{\displaystyle
         \log d_p\ge L-C_1 g\lambda,\qquad d_p\min_{1\le i<p}y_i\ge e^g,
                \qquad d_p y_{jp}\le 100\quad(1\le j\le q/p).}        \tag{2}
$$
In particular for $g=C_g\lambda^2$ this gives a threshold $O(\lambda^3)$. The last inequalities put the orbit inside one region of repeated returns. The first inequality controls the loss in the derivative **additively on the log scale**, even at centers far beyond the threshold.

## 1. Good scales and the induction

Write $r_k=4\,2^{-k}$. At most $B=O(\log(2n))$ indices are bad by FirstEntry §§1–4. If $r$ is good, for any positive length first entrance from the bounded orbit to $|z|\le r$, the inverse of the entering iterate is univalent on the disk of radius $Kr/8$ about the endpoint. Its direct derivative has modulus at least $Kr/(8|z_{\rm start}|)$ by (16). We only use lengths at most $q-1$.

For a good radius $r$ put $p=p(r)=\min\{i\ge1:y_i\le r\}$. Work with $r\le r_{\max}=\exp(-L+C_1g\lambda/2)$. Thus $p>1$ and $\log d_p\ge L-C_1g\lambda$ by the cubic estimate (or $p=q$). Write $D=d_p$, $\gamma=D y_p$. When $p<q$ also write $\Delta=\log(r/y_p)$. Let $\rho$ be the largest good radius at most $2^{-16}r$, so $\rho=2^{-16-b}r$ and the $b$ dyadic indices skipped starting at $2^{-16}r$ are bad. For an interval $r\ge s$ of good radii write $B(r,s)$ for its number of bad intervening indices.

For the telescope put $\widehat r=\min(2r,\min_{1\le i<p}y_i)$. Thus $r\le\widehat r\le2r$. Write $\widehat r'$ for this construction at the next selected radius. We select strictly decreasing good radii, with strictly increasing first entry times. The terminal case $p=q$ gives (2) if $D r\ge e^g$. Assume for contradiction that (2) fails. A transition starting at $r$ will then always be possible if $p<q$. It goes to $r'$ with first time $p'>p$ and obeys, with $H(r)=\log(D\widehat r)$,
$$
 \begin{aligned}
  H(r)&\le\max\{C g,\ H(r')+C B(r,r')+
                     C(1+\log(p'/p))\mathbf1_{\gamma<100}\},\\
  \log(d_{p'}r')&\ge \log(r/r')
       -C(\log(2n)+g+B(r,r')).                                      \tag{3}
 \end{aligned}
$$
For the first inequality it matters that there is **no fixed loss** when $\gamma\ge100$ and no bad scale.

If a disk of good radius $s_0$ contains a mark at time $j$ and the first hit of a good radius $s_1\le s_0$ occurs at $j'\ge j$, then
$$
                   d_{j'}\ge 2^{-B(s_0,s_1)} d_j .                    \tag{4}
$$
Record successive first entrance times after or at $j$ as in FirstEntry §5. From a mark in radius $s$ to the next good radius $s'=2^{-1-h}s$, (16) gives at least $K2^{-4-h}$ for a positive time gap, and an empty segment has derivative one.

The map $f_a^{p-1}$ is univalent on $B(a,c r/D)$, by inversion at $x_p$ using the good entrance from $x_1=a$ and Koebe quarter. Once $D r\le e^H$ with $H\ge1$, this gives univalence on $B(a,c e^{-H}r^2)$. For any three selected radii with log spacing at least $C(1+H)$ and times $p_1<p_2<p_3$, if $p_3-p_2\le p_1-1$ the iterate of this difference is univalent on the first disk and carries $a+x_{p_2}^2$ to $a+x_{p_3}^2$. Both are in its concentric $1/256$ disk. This violates the collision estimate of FirstEntry, so $p_3\ge p_2+p_1$.

The count of steps with $\gamma<100$ is $O(\log(2n))$ even without a uniform bound on $D r$. The univalence radius is at least $c' y_p^2$, so one can group by $y_p$ instead of $r$. Indeed $r'<y_p$ by strict increase of the entry times. Each sufficiently large fixed number of steps in this list decreases $y_p$ by a sufficiently large fixed factor. Taking residue classes of the list positions with this fixed modulus gives Fibonacci growth as above.

Assuming (3), start with the largest good $r\le r_{\max}$ and continue until $p=q$. The initial log radius differs from $\log r_{\max}$ by $O(1+B)$. At termination $H(r)<g$. Read the first line of (3) backwards. The total bad count is $O(\lambda)$, the number of low-$\gamma$ steps is $O(\lambda)$, and the logarithms of the ratios of times sum to at most $\log n$. Hence
$$
                     H(r)\le C_2g
$$
at every selected radius. The second line gives $\log(r/r')\le C_3g$ at each step. Divide the range of log radii into bins of width $C_4g$, larger than the largest step and than the spacing required for the collision test with $H=C_2g$. Every bin fully between the endpoints contains a selected radius. Taking one in each third bin gives Fibonacci growth as above. Thus the total length traversed is $O(g\lambda)$. Yet the last log radius is below $g-L$, impossible for $C_1$ sufficiently large. All costs in this argument are independent of $C_1$. It remains to prove (3).

## 2. Selection and a noncentral return

If $y_p>\rho$, take $r'$ largest good strictly below $y_p$. Then $r'\ge 2^{-1-h}y_p$ with $h=B(r,r')$, and $r'\ge\rho$. The estimate $r/r'\le 2^{16+h}$ follows directly from the choice of $\rho$, since all indices skipped from $2^{-16}r$ down to but excluding $r'$ are bad when $r'<2^{-16}r$. By (16) from $x_p$,
$$
                  d_{p'}\ge K2^{-4-h} D .
$$
This gives both lines of (3), using $D r\gtrsim n^{-3}$.

When $\gamma<100$ and $D\rho<e^g$ we can also take this same next radius strictly below $y_p$, even if $y_p\le\rho$. In this case $H(r)\le g+(17+b)\log 2\le Cg$ already. Also $\log(r/y_p)\le g+C\log(2n)+C b$ by the cubic bound. The second line of (3) follows from $d_{p'}r'\gtrsim n^{-3}2^{-2h}$ and $b\le B=O(\lambda)$.

In all other cases $y_p\le\rho$ and either $\gamma\ge100$ or $D\rho\ge e^g$. List all visits to $|z|\le\rho$ from $p$ through $q$. Let $G_0$ be the inverse of $f_a^{p-1}$ taking $x_p$ to $a$, univalent on $B(x_p,Kr/8)$ by the good entrance. A step between consecutive visits $i$ and $i+l$ is central if $l=p$ and $G_0(x_{i+p})=a+x_i^2$. Consider the initial run of central steps, ending at $t$ (possibly $p$ itself). If $t<q$ let $j=t+l$ be the next visit. Define $Y=\min_{p\le i\le t} y_i$, attained at a central visit. Then
$$
               \frac{d_j}{d_t}\ \ge\
         \begin{cases}
              r/y_t & b=0,\ Y=y_p,\\
              c2^{-b}(r/y_t)\min(1,y_t^2/y_p^2)&\text{always}.
          \end{cases}                                              \tag{5}
$$

Indeed $l>1$ since $|a|\ge1/4$ and $\rho$ is tiny. The first entrance from $x_{t+1}=a+x_t^2$ gives an inverse $G$ of $f_a^{l-1}$ on $B(x_j,R)$, $R=K\rho/8$, with $G(x_j)=x_{t+1}$. Thus $d_j/d_t=2y_t/|G'(x_j)|$.

* If $l<p$, $y_l>r$, so $G$ omits $a$ on the concentric disk of radius $\min(R,r-\rho)$. Koebe quarter gives the second line. If $b=0$, use instead the growth lower bound on the circle of radius $r-\rho$ in the disk of radius $R$. This gives $y_t^2\ge |G'(x_j)|(r-\rho)/(1+(r-\rho)/R)^2$, proving the first line.
* If $l=p$ but the step is not central, $G$ omits $a$ on its entire disk. Otherwise it takes $x_p$ to $a$ and agrees with $G_0$ on the overlap by uniqueness. Quarter gives $d_j/d_t\ge R/(2y_t)$.
* If $l>p$, Koebe quarter gives a disk of radius $R|G'(x_j)|/4$ centered at $a+x_t^2$ on which $f_a^p$ is univalent. That radius is at most $y_t^2+256 y_p^2$, since otherwise the disk contains a disk about $a$ of radius strictly greater than $256y_p^2$, contradicting (4) of FirstEntry. Thus
$$
                 d_j/d_t\ge R y_t/(2(y_t^2+256y_p^2)).
$$
This implies (5) since $R/r=2^{29-b}$ and $Y=y_p$ implies $y_t\ge y_p$.

## 3. Comparing all central steps at once

Throughout $|z|\le 4\rho$ the difference quotients based at $x_p$ and the derivatives of $G_0$ have moduli between $0.99/D$ and $1.01/D$ by Koebe. Thus every central step satisfies
$$
   0.98D y_i^2\le |x_{i+p}-x_p|\le1.02D y_i^2,\qquad
           d_{i+p}/d_i\ge 1.9D y_i .                                \tag{6}
$$
If $\gamma\ge100$, successive moduli increase by factors at least $50$ and $d_{i+p}/d_i\ge y_{i+p}/y_i$. Thus $t<q$, $Y=y_p$, $d_t/D\ge y_t/y_p$. By (5) we get
$$
                d_j\ge 2^{-C b} D\, r/Y .                            \tag{7}
$$
Here $b=0$ incurs no fixed loss.

Suppose instead $\gamma<100$ and $D\rho\ge e^g$. If $t=q$ then the last zero and (6) imply $D y_i\le100$ throughout the central run by backward induction. This gives (2). If $t<q$ we have
$$
                           D y_t>1000 .                              \tag{8}
$$
Indeed if $D y_t\le1000$, then $x_{t+1}$ belongs to the image by $G_0$ of $B(x_p,\rho/4)$ by quarter. The next $p$ steps give a visit to $|z|\le\rho$ at $t+p$ since $y_p\le100/D$. There is no earlier such visit after $t$. To see this, $G_0(B(x_p,Kr/8))$ contains $B(a,Kr/(32D))$. For $1\le h<p$, the function $f_a^{h-1}$ is univalent and omits zero on this disk, since the entire iterate through $p-1$ is univalent. Distortion and quarter imply $|x_{t+h}-x_h|<y_h/2$ since $|x_t|^2/(Kr/(32D))\ll1$. But $y_h>r$. This also rules out $q<t+p$. This proves (8) since the step at $t$ would be central. In particular $y_t\ge y_p$, and the second line of (5) loses only an absolute factor and $2^{-b}$ here.

Choose $i$ in the central run with $y_i=Y$. By (6) and (8), $i<t$ and all earlier visits in this run have modulus $\le y_t/4$. Indeed work backwards from $t$, using $D y_t>1000$ and $D y_p<100$ to bound each preceding $D y_h$ by $\sqrt{(D y_t+100)/0.98}$. I claim
$$
            d_t/d_i\gtrsim y_t/Y,\qquad
            d_j\gtrsim 2^{-b} d_i\,r/Y.                             \tag{9}
$$
Start on the disk $B(x_t,y_t/4)$. Pull back through the central branches, stopping at $x_{i+1}$. At a full step the inverse has the form $\pm\sqrt{G_0(z)-a}$ with the prescribed sign. It continues provided the current disk image stays in $|z|\le 4\rho$ and avoids $x_p$. The last, partial step uses just $G_0$. Each full step stays in $|z|\le 4\rho$, since the output has modulus at most $\sqrt{1.01(4\rho+y_p)/D}<4\rho$. The successive images are simply connected. If any contains $x_p$, pushing forward to the original disk shows that it contains a mark of index a positive multiple of $p$ at most $t-i$, a contradiction. The last image likewise omits $a$ for the same reason. Koebe quarter at $x_t$ therefore gives
$$
                        d_t/(2Y d_i)\ge c y_t/Y^2.
$$
This proves (9) using (5). The inverse construction tests only the central visits for obstructions. It does not assume the disk avoids all the other critical values of the full iterate.

Take $r'$ the largest good radius strictly below $Y$. Then $p'\ge j$ since all visits to $\rho$ up through $t$ are central and there is no intervening visit before $j$. We have $r'/Y\ge 2^{-1-h}$ where $h=B(r,r')\ge b$, and by (4) applied from $x_j$,
$$
                            d_{p'}\ge 2^{-h}d_j .
$$
In the low-$\gamma$ case every mark before $p$ has modulus $>r\ge 2^{16}Y$. Hence $d_i Y\ge c(p/i)^3\ge c(p/p')^3$ by the local cubic estimate at time $i$ with initial length $p$. Also $D Y\le100$. Thus (9) gives
$$
          d_{p'}r'\gtrsim 2^{-C h}d_i r
                   \gtrsim 2^{-C h} (p/p')^3\max(D r,r/Y).
$$
This proves (3) there. For high $\gamma$ the same second line of (3) follows from (7) using $D Y\ge100$.

For high $\gamma$ the first line also follows for $h\ge1$. Finally let $\gamma\ge100$ and $h=0$. Then $b=0$ and the first line of (5) holds even with $\widehat r$ replacing $r$. For $l<p$ use $y_l\ge\widehat r$ and the growth lower bound on the circle of radius $\widehat r-\rho$, giving $2(\widehat r-\rho)/(1+(\widehat r-\rho)/R)^2\ge\widehat r$. The other cases have ample slack. Thus $d_j\ge D\widehat r/Y$. If $j=p'$, the earlier minimum is $Y$ and $\widehat r'=Y$ since $2r'\ge Y$. If $j<p'$, at least one positive step in (4) from $x_j$ gives a factor $K/16$ or more. Thus even $\widehat r'\ge r'\ge Y/2$ suffices. This proves (3) without loss and completes the argument.
