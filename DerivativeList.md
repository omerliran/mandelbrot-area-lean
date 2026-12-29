# A decreasing sum at one derivative level

Informal proof for review, 29 December 2026. Put $P_0(c)=c$, $P_{m+1}(c)=P_m(c)^2+c$, $a=|M|/\pi$ and $b(E)=|E|/\pi$. For each $m\ge12$ let
$$
      d=2^m,\qquad l=d-1,\qquad P=P_m,\qquad d^{36}\le R\le d^{44}.
$$
One real polynomial of degree $l$ suffices. Take all its complex roots and form
$$
 \boxed{\displaystyle
       T_m(R)=\frac1R\sum_{P'(\xi)=R} \bar\xi P(\xi).}               \tag{1}
$$
The roots are simple and the sum is real by conjugation. In particular $R=d^{40}$ gives an algebraic answer at each step. We have
$$
       T_m(R)-T_{m+1}(\widetilde R)>\frac{4\log d}{d},
            \qquad \lim_{m\to\infty}T_m(R)=a                          \tag{2}
$$
for **any** choices in the prescribed ranges at the two indices. No area-zero hypothesis on the boundary is used.

There is also a finite sum of rational numbers with the same properties. Write
$$
 \begin{gathered}
  r=(R/d)^{1/l},\quad
  D(x)=x^l P'(1/x)/d,\qquad D(0)=1,\\
  L_m(r)=\frac{l}{l+1}r^2-
       \sum_{k=1}^{l-1}\frac{l\,r^{-2k}}{k(l-k)}
                  \left([x^{k+1}]D(x)^{k/l}\right)^2 .
 \end{gathered}                                                       \tag{3}
$$
Use the formal expansion with constant term one. We prove
$$
                |T_m(R)-L_m(r)|\le d^{-16}.                          \tag{4}
$$
Equation (2) holds with either or both terms replaced by their counterparts (3). One can take the rational radius $r=1+28m/d$, with $R=d r^l$. Indeed $m/d\le12/4096$, $\log(1+x)\ge x-x^2/2$ for $x\ge0$ and $2/3<\log2<3/4$ give the stated range.

Inequality (4) bounds the cost of replacing the mixed trace at the same depth. It gives no upper bound of that order for $T_m(R)-a$. The finite value of the limit remains open.

## 1. Two exterior coordinates

We recall the connected-sublevel argument used in [UnitLogs §1](UnitLogs.md#1-geometry-of-the-two-root-lists) and [AngularError](AngularError.md). All critical values of $P$ have modulus at most two. In fact for $t>2$ every component of $\{|P|<t\}$ maps properly onto the target disk and contains a zero. The zeros belong to the connected subset $M$ of this open set. The sublevel is simply connected by the maximum principle applied to Jordan curves in it. Its proper map has $d-1$ critical points with multiplicity by Riemann–Hurwitz, so there are none outside. Let $t$ decrease to two.

For a polynomial of degree $n$ with all critical values in the disk of radius $t$, the exterior over $|y|>t$ is a connected unbranched covering of degree $n$ away from infinity. Indeed each component must reach infinity by properness, and there is only one pole. In a conformal coordinate at infinity the map is its leading coefficient times the $n$th power, by classification of the coverings of an annulus. In particular for the monic $P$, the inverse map $F$ with $P(F(w))=w^d$ is univalent on $|w|>2^{1/d}$.

Here are two consequences. When $|P(c)|>4$, take the inverse branch over the disk of center $P(c)$ and radius $|P(c)|/2$. Its image omits zero. Koebe quarter gives
$$
                         |P(c)|\le 8|c|\,|P'(c)| .                   \tag{5}
$$
Also, whenever $|P(c)|>2e^5$, the lift $Z(0)=c$, $P(Z(v))=P(c)e^v$ is univalent for $|v|<5$. Use $F(w_0 e^{v/d})$ with $F(w_0)=c$ and $5<\pi d$. The second coefficient estimate for univalent functions, after rescaling, gives
$$
      \left|1-\frac{P(c)P''(c)}{P'(c)^2}\right|
                 =\left|\frac{Z''(0)}{Z'(0)}\right|\le\frac45 .
$$
In particular $P''(c)\ne0$ there.

On $|c|\le8$ we use
$$
                   |P'(c)|\le d^4\max(5,|P(c)|).                    \tag{6}
$$
Indeed $s_j=\max(5,|P_j|)$ satisfies $s_j^2\le5s_{j+1}$, whence $|P_{j+1}'|/s_{j+1}\le10|P_j'|/s_j+1/5$. The initial ratio is at most $1/5$. All zeros of $P'$ and $P''$ are in $|c|\le2$ by Gauss–Lucas. At a zero of $P''$ we now have $|P'|\le 2e^5 d^4<Q=d^8$.

Consequently there is a second univalent map
$$
 \begin{gathered}
      X(w)=\sum_{j\le1} b_j w^j,\qquad b_1=1,\qquad
      P'(X(w))=d w^l ,\\
      |w|\ge r_0=(Q/d)^{1/l}.
 \end{gathered}                                                       \tag{7}
$$
It extends across the inner circle since the critical values are strictly smaller. It has real coefficients by the normalization. On that circle $|X|\le 2+r_0<4$ by factoring $P'$, so $|b_j|r_0^j\le4$. For $s\ge r_0$ the area within the image of $|w|=s$ is
$$
       A(s)=b\{|P'|\le d s^l\}
                 =\sum_{j\le1}j |b_j|^2 s^{2j}.                      \tag{8}
$$
This follows by integrating $\bar X\,dX/(2\pi i)$.

## 2. A missing mode and a finite diagonal sum

Differentiate $P(X(w))$ using (7). Its derivative is $d w^l X'(w)$ and has zero residue, hence $b_{-l}=0$ and
$$
       P(X(w))=C+d\sum_{\substack{j\le1\\j\ne-l}}
                              \frac{j}{l+j}b_j w^{l+j} .             \tag{9}
$$
On $|w|=r_0$, (5) gives $|C|\le 32Q$ by circular averaging. For $k\ge1$ one also has
$$
                  b_{-k}=-\frac1k[x^{k+1}]D(x)^{k/l}.              \tag{10}
$$
Indeed the coefficient of $w^{-1}$ in $w^k X'(w)$ is $-k b_{-k}$. Substituting $c=X(w)$ in the contour integral gives the coefficient of $c^{-1}$ in $(P'(c)/d)^{k/l}$ with leading term $c^k$. This is the stated coefficient of $D^{k/l}$.

On the circle $|w|=r$, let $Y(w)=P(X(w))/(d w^l)$. Evaluating $X$ at the $l$ points $w^l=R/d$ enumerates all the roots in (1). The sum there is $l$ times the discrete mean of $\overline X Y$. Replacing this by $l$ times the circular mean gives
$$
          B_m(r)=\sum_{\substack{j\le1\\j\ne-l}}
                         \frac{l j}{l+j}|b_j|^2 r^{2j}.              \tag{11}
$$
The term $C/(d w^l)$ has no partner because $b_{-l}=0$. The terms of (11) with $j>-l$ are precisely (3) by (10).

For explicit error control set $\delta=r_0/r$. We have $\delta^l=Q/R\le d^{-28}$, $\delta^{-1}<2$ and $(1-\delta)^{-1}\le d$ since $\delta^l\le d^{-28}<(1-1/d)^l$. The series for $X$ on this circle has sum of absolute coefficient magnitudes at most $8d$, using $4\delta^{-j}$ for each $j\le1$. For $Y$ this bound becomes $9d^2$, since $|j/(l+j)|\le d$ for $j\ne-l$ and $|C|/R\le32\delta^l$. For the respective tails $j\le1-l$ the same bounds hold multiplied by $\delta^l$.

An unequal pair surviving the discrete mean has indices differing by at least $l$, so one is in these tails. The total error after multiplication by $l$ is at most $144d^4\delta^l$. Likewise the part of (11) with $j<-l$ has absolute value at most $72d^4\delta^l$. These bounds imply (4).

## 3. Bracketing by areas

The mean (11) has the following exact form, with $dm=dA/\pi$,
$$
    B_m(r)=\int_{\mathbb C}\left(1-\frac{|P'(c)|^2}{R^2}\right)_+dm(c),
                       \qquad x_+=\max(x,0).                          \tag{12a}
$$
For $\Omega=\{|P'|\le R\}$, use Green's formula on the smooth boundary, oriented counterclockwise,
$$
 \begin{aligned}
 \int_\Omega \left(1-\frac{|P'|^2}{R^2}\right)\,dm
  &=\frac1{2\pi i}\oint_{\partial\Omega}
                     \left(\bar c\,dc-\frac{\overline P P'}{R^2}dc\right)\\
  &=\frac1{2\pi i}\oint_{\partial\Omega}
                     \left(\bar c\,dc+\frac{P}{P'}d\bar c\right)\\
  &=\frac1{2\pi i}\oint_{\partial\Omega}
                       \bar c\,\frac{P}{P'}\frac{dP'}{P'} .
 \end{aligned}
$$
In the second line conjugate the real integral of $|P'|^2/R^2$ and use $\overline{P'}/R^2=1/P'$ on the curve. The last line is integration by parts. Substituting $c=X(w)$ gives (11), since $dP'/P'=l\,dw/w$ there. In particular $B_m(r)\le A(r)$.

For the lower estimate compare (3) term by term with (8) at $s=r d^{-1/l}\ge r_0$. For every $1\le k<l$,
$$
                 1\le\frac{l}{l-k}\le d^{2k/l}.
$$
For the upper inequality use that $-\log(1-x)/x$ increases up to $x=1-1/l$ and its value there is at most $2\log d$. Also $l/(l+1)\ge d^{-2/l}$. The omitted terms of (8) are nonpositive. Thus $A(s)\le L_m(r)\le B_m(r)$, with the last inequality from the signs of the tail in (11).
It follows, for $Z_m$ equal to either $L_m(r)$ or $T_m(R)$, that
$$
            A(r d^{-1/l})-d^{-15}\le Z_m
                            \le A(r)+d^{-15}.                        \tag{12}
$$

Put $E_m=\{|P|\le d^{30}\}$, $O_m=\{|P|\le d^{46}\}$. Both are inside $|c|\le8$ by the estimate $|P(c)|\ge2(|c|/2)^d$ on $|c|\ge8$, proved by squaring and dividing by two at each step. On $E_m$, (6) gives $|P'|\le d^{34}\le R/d$. Conversely $|P'|\le R$ implies $|c|\le2+r<4$ by factoring $P'$, then $|P|\le d^{46}$ by (5). Thus
$$
              b(E_m)-d^{-15}\le Z_m\le b(O_m)+d^{-15}.              \tag{13}
$$
These sets contain $M$ and shrink to it, since the orbit eventually grows at least by squaring and dividing by two for every escaping parameter. Moreover
$$
        O_{m+1}\subset\{|P|\le d^{26}\}\subset E_m
$$
by $(2d)^{46}+8<d^{52}$. Apply the same area formula as (8) to the first exterior coordinate $F$ in §1. Every negative-power term contributes a nonnegative difference on increasing the radius, and the leading term has coefficient one. Hence
$$
 \begin{aligned}
     b(E_m)-b(O_{m+1})
        &\ge d^{60/d}-d^{52/d}\\
        &\ge 8(\log d)/d .
 \end{aligned}
$$
This proves (2) with room for the errors in (13).

## 4. What remains to evaluate

The dependence of the coefficients in (3) on $m$ can be stated using one formal series. At infinity put $\Phi(z)=\lim_{j\to\infty}P_j(z)^{1/2^j}$, taking the formal root with leading term $z$, and let $\Psi$ be its inverse under composition. Then $S(x)=\Psi'(1/x)=1+O(x^2)$ and
$$
 \boxed{\displaystyle
        [x^{k+1}]D(x)^{k/l}=[x^{k+1}]S(x)^{1-k/l}
                        \qquad (1\le k\le l) .}                      \tag{14}
$$
Indeed, $P_{j+1}=P_j^2+z$ shows that $\Phi(z)^d=P_m(z)+O(z^{1-d})$ in the formal Laurent series at infinity. To see this, compare $P_{j+1}^{d/2^{j+1}}$ with $P_j^{d/2^j}$ for $j\ge m$. The first omitted power is at most $d+1-2^{j+1}$, tending to minus infinity. Thus $P'/d=\Phi^l\Phi'+O(z^{-d})$. The relative error starts at order $z^{1-2d}$, which cannot affect the coefficient of $z^{-1}$ in the $k/l$ power in this range. Substitute $z=\Psi(w)$ in this last residue to get (14).

For $k\ge1$ the expression
$$
       p_k(q)=\frac{([x^{k+1}]S(x)^{1-kq})^2}{k(1-kq)}
$$
extends to a polynomial in $q$ of degree at most $k$, with $p_k(1/k)=0$. Use the binomial expansion, where at most $\lfloor(k+1)/2\rfloor$ factors of $S-1$ occur, and each nonconstant binomial coefficient contains $1-kq$. The remaining expression at the rational radius is
$$
       a=\lim_{m\to\infty}\left(
        \frac{r^2}{1+1/l}-\sum_{k=1}^{l-1}p_k(1/l)\,r^{-2k}
                          \right),\qquad r=1+28m/2^m .
$$
Each fixed coefficient has a simple limit. Evaluating the whole sum at once is the missing step. For example, at $q=0$ the coefficients return the original area-theorem terms $p_k(0)=k\,|[w^{-k}]\Psi(w)|^2$. Substitution at zero alone cannot justify a finite evaluation.
