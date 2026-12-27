# A finite escape estimate with polynomial dependence on recurrence

This is an informal proof. When a critical orbit avoids zero, the controls for all its earlier derivatives and for the repelling multipliers give inverse disks of a common size. To obtain expansion, we look at a component where an iterate nearly fixes its input. Moving the start of that almost closed orbit to its phase nearest zero rules out one way of leaving the component. The other is ruled out by a true weak fixed point. This gives a rate for the loss of area in parameter space.

Fix $H\ge3$. Write $f_c(z)=z^2+c$, $P_i(c)=x_i=f_c^i(c)$, $D_i=(f_c^i)'(c)$ in the dynamical variable and $d_i=|D_i|$, so $x_0=c$, $D_0=1$. Let $\mathcal S_n(r,d,u)$ consist of $|c|\le2$ such that

* $r\le|x_i|\le H$ and $d_i\ge d$ for $0\le i<n$,
* all periodic orbits of least period $\le n$ repel, with multiplier modulus $\ge1+u$.

Here $0<r,d,u\le1$. Positive constants below can depend on $H$. For some $C,c_*>0$ we obtain
$$
 \boxed{\quad |\mathcal S_n(r,d,u)|\le C\exp(-c_* n r^8d^4u^8).\quad}     \tag{1}
$$
For fixed $r,d,u$, the same proof bounds the upper box dimension of the infinite survivor set strictly below two. The area bound also applies when the test omits a terminal portion of the orbit by simply using the available prefix length. No straightening or hypothesis about the distribution of finite cascades is used. See [the comparison of moments](MinimumTime.md) for the application.

## 1. Uniform inverse disks and displacement

Put $m=r/100$, $R=2^{-10}dm^2$. Any length $q\le n$ orbit $y_i=f^i y$, $|y_i|\ge m$ for $0\le i<q$, admits the univalent inverse through $y$ on $B(y_q,R)$. No bound on the terminal point is required.

Prove this for all starting points by induction on $q$. Given the partial inverse $T$ of the last $l<q$ steps on that disk, if its image contains $c$ then $T(x_l)=c$. By the induction hypothesis for the orbit starting at $c$, the inverse $S$ through $c$ on $B(x_l,R)$ exists, with $|S'(x_l)|=1/d_l\le1/d$. This includes $l=0$ with the identity branch. The maps agree near $x_l$, hence on the connected lens. At the midpoint $p$ of $x_l,y_q$, growth gives $|T(p)-c|\le2R/d$ and distortion gives $|T'(p)|\le12/d$. Lower distortion for $T$ yields $|T'(y_q)|\le (27/4)12/d=81/d$. Therefore
$$
 |T(y_q)-c|\le(2+162)R/d<m^2.
$$
But $T(y_q)-c=y_{q-l-1}^2$. The image thus omits $c$ and the next square root lifts. This completes the induction. In particular the final inverse omits 0, so
$$
                         |(f^q)'(y)|\ge R/(4|y|).                \tag{2}
$$

Take $1\le q\le n$, $F=f^q$ and $t=c_2 R u^{3/2}$ with $0<c_2<\min(2^{-12},c_3)$ an absolute constant as below. Consider a component of $\{|F(z)-z|<t\}$ meeting the open region
$$
  |F'(z)|<1+u/2,\qquad |f^j z|>m\quad(0\le j<q).
$$
It cannot meet this region's boundary.

* At $|F'(y)|=1+u/2$ with all inputs $\ge m$, there is an inverse on $B(Fy,R)$ through $y$. Every fixed point of $F$ has multiplier modulus at least $1+u$, since its least period divides $q$. The single-inverse displacement bound [DerivativeFloor (12a)](DerivativeFloor.md) gives $|Fy-y|\ge c_3 R u^{3/2}$, a contradiction.
* At $w=f^j y$, $|w|=m$ with the other inputs $\ge m$ and $|F'(y)|\le1+u/2$, let $G$ invert the last $q-j$ steps through $w$ over $B(Fy,R)$ and set $b=G(y)$. Then $F(b)=w$. The image of $G$ omits 0, so $|G'(Fy)|\le4m/R$ and growth gives $|b-w|\le 8mt/R$. By chain rule and distortion
$$
   |F'(b)|=|F'(y)|\,|G'(Fy)/G'(y)|<2.
$$
The critical values of $F$ all belong to $\{x_l:0\le l<q\}$ and hence miss $B(w,r/2)$. The inverse through $b$ exists on that disk and omits 0. Quarter gives $|b|\ge r/(8|F'(b)|)>r/16$, contrary to $|b|<2m$. This also works at $j=0$.

The component would stay in the region by connectedness. It must contain a fixed point since $F-\mathrm{id}$ maps each such component properly onto the radius-$t$ disk. That contradicts repulsion with the stated gap. Thus every near pair with inputs strictly above $m$ has multiplier modulus **at least $1+u/2$**. If one needs the conclusion for weak inequalities at the avoidance threshold, simply halve $m$ before starting.

## 2. Uniform expansion for every segment

Cover $\overline B(0,H)$ by $M\asymp (H/t)^2$ boxes of diameter strictly below $t$, with any fixed tie breaking. For an orbit with $h$ consecutive inputs satisfying $m<|y_i|\le H$, some box occurs at least $h/M$ times. Consecutive visits to this one box supply at least $h/M-1$ expanding segments. The initial and terminal incomplete segments cost at most $(4H/R)^2$ in reciprocal derivative by (2), including empty segments. For every $c\in\mathcal S_n$ this gives
$$
 \frac{d_j}{d_i}\ge L^{-1} e^{\chi(j-i)}
 \quad(0\le i\le j\le n),\qquad
 L=2(4H/R)^2,\qquad \chi=M^{-1}\log(1+u/2)\asymp_H R^2u^4.  \tag{3}
$$
In particular, writing $B=2L/\chi$,
$$
             \sum_{i\le j}d_i^{-1}\le B,\qquad
             \sum_{i\le j}d_i\le B d_j .                          \tag{4}
$$
All these positive lower bounds have reciprocal at most a fixed power of $(rdu)^{-1}$, up to absolute constants.

## 3. Transversality with polynomial constants

Here is a useful elementary doubling observation. On a disk of radius $\rho$, let a nonnegative subharmonic function have supremum at most $C_H 2^k$ and supremum at least one on the concentric quarter disk. In the half disk the area where it is at least $1/2$ is $\gtrsim \rho^2/(1+k)^2$. For the continuous functions used below, divide the range of radii $[\rho/4,\rho/2]$ into $k+C'_H$ equal steps. Some consecutive suprema have ratio at most two. At a maximizer of the smaller disk use the disk of one step radius. The mean is at least the preceding maximum, and the next maximum is at most twice this, so at least a third of the disk has values at least half the preceding maximum.

Put $\mathcal R=H^2+H+10$, $D=B(0,\mathcal R)$, $\delta=r^2/(16B)$, using the constant $B$ in (4). Choose $k\ge1$ with
$$
                  L^{-1} e^{\chi k}\delta/4\ge 2e\mathcal R.
$$
One can take $k\lesssim\chi^{-1}\log(C L/\delta)$. Assume $n\ge k$. By Cauchy at $c$ for the **dynamical** iterate $f^k$, its modulus somewhere in $B(c,\delta/4)$ exceeds $e\mathcal R$. On $B(c,\delta)$, $\log^+(|f^k|/\mathcal R)\le C_H 2^k$ by iteration. Thus an area $\gtrsim\delta^2/(1+k)^2$ in that disk escapes $D$ within $k$ steps.

For any $k\le j\le n$ put
$$
 Q_j(z)=\sum_{i=0}^{j-1}\frac{1}{D_i(z-x_i)},\qquad
 S_j=\sum_{i=0}^j D_i^{-1},\qquad P'_j(c)=D_j S_j.
$$
The last equality is the direct parameter chain rule. On $B(c,\delta)$ the pole with residue one is separated from all others by $|x_i-c|=|x_{i-1}|^2\ge r^2$. The other terms together have modulus at most $2B/r^2$. Hence $|Q_j|\ge1/(2\delta)$ there a.e. On the other hand the quadratic differential pushforward satisfies the exact identity
$$
               f_*Q_j=Q_j+\frac{1}{D_j(z-x_j)}-\frac{S_j}{z-c}.
$$
Indeed $f_*[(z-x)^{-1}]=(2x)^{-1}((z-f(x))^{-1}-(z-c)^{-1})$. For every measurable $E\subset D$, the area formula gives
$$
 \int_{f^{-1}E}|Q_j|\ge\int_E |f_*Q_j|
              \ge\int_E |Q_j|-C_H(d_j^{-1}+|S_j|).
$$
The nested domains $f^{-l}D$ lie in $D$, and their complements include the escaped portion found above. Sum the last bound for $l=0,\ldots,k-1$ to obtain
$$
                  d_j^{-1}+|S_j|\gtrsim \delta/(1+k)^3 .           \tag{5}
$$
The error is charged $k$ times only, regardless of how large $j$ is. No bound on an infinite series past the prefix has been used.

Take $\sigma=c_H\delta/(1+k)^3$ small enough that (5) has right side $\ge 2\sigma$, and $k_1\ge k$ with $L e^{-\chi k_1}\le\sigma/2$. Then
$$
                  \sigma\le |S_j|\le B\qquad(k_1\le j\le n).      \tag{6}
$$
All of $k_1$, $B$, $1/\sigma$ are polynomially bounded in $(rdu)^{-1}$. This also gives a corresponding bound at infinity for an escaping orbit when the prefix ends at the first exit from radius $H$ and $n\ge k_1$. The remaining reciprocal derivative sum is at most $d_n^{-1}$ by uniform growth after that exit.

## 4. From expansion to area and dimension

We use the uniform neighborhood estimate [ParameterTube (1)](ParameterTube.md). Take $k,k_1$ above just large enough to meet their displayed thresholds. Then
$$
        k_1\lesssim_H\chi^{-1}\log(C_H/(rdu)),\qquad
        \log(L/\sigma)\lesssim_H\log(C_H/(rdu)).
$$
Indeed $B,L,\delta^{-1},k,\sigma^{-1}$ cost at most fixed powers of $(rdu)^{-1}$ up to constants. For $n\ge k_1$ and $\chi n\ge2\log(L/\sigma)$, (3),(6) give
$$
            \log|P_n'(c)|\ge \chi n-\log(L/\sigma)\ge\chi n/2 .
$$
Thus for $U=\chi n/2$ we obtain
$$
       |\{y:\operatorname{dist}(y,\mathcal S_n)<e^{-U}\}|
                   \le C_H e^{-c_H n\chi^2}.                      \tag{7}
$$
In the other cases $n\chi^2\lesssim_H\chi\log(C_H/(rdu))\lesssim_H1$, so (7) follows by increasing the constant. Since $\chi\asymp_H d^2r^4u^4$, this proves (1).

For fixed $r,d,u$, the infinite survivor set lies in all the $\mathcal S_n$. The radii $e^{-\chi n/2}$ have bounded successive ratios. Thus its upper Minkowski dimension is at most $2-c_H\chi$, by the area bound on these neighborhoods. This is a bound at each fixed triple. No single positive dimension gap is asserted for their union.
