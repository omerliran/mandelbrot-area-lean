# Polynomial estimates when the orbit can end anywhere

Informal proof for review, December 31, 2026. Write $f=f_c:z\mapsto z^2+c$, $z_j=f^j(0)$, $D_i=(f^i)'(c)$, $D_0=1$. The result improves [ExteriorDisk (5)](ExteriorDisk.md#1-an-arbitrary-suffix-at-a-nonattracting-parameter) from a quasipolynomial loss to a polynomial and applies to arbitrary starting points. It uses [FirstEntry §§1–5](FirstEntry.md), but does **not** need its inverse-square sum over preimages and lengths.

Suppose every fixed point of $f^j$ for $1\le j\le N$ has multiplier of modulus at least $7/8$ for that iterate. For $1\le q\le N$, $|x|\le4$, let
$$
          x_i=f^i(x),\qquad
          y=\min(1,|x_0|,\ldots,|x_{q-1}|).
$$
The endpoint $x_q$ is omitted. With absolute constants $b,C$,
$$
             \boxed{\quad |(f^q)'(x)|\ge b (q+1)^{-C} y.\quad}       \tag{1}
$$
The power one on the minimum cannot be lowered, already for $q=1$, $c=-2$ and $x\to0$. For segments ending at zero, FirstEntry gives the stronger bound with no factor $y$.

## 1. A pullback radius not requiring a good scale

In fact, for an arbitrary quadratic and any $q\ge1$ with $y>0$ and $D_0,\ldots,D_{q-1}\ne0$, put
$$
         H_q=\sum_{i=0}^{q-1}|D_i|^{-1},\qquad
         R=\frac{y^2}{64 H_q}.
$$
There is a univalent inverse of $f^q$ at $x_q$ through $x$ on $B(x_q,R/8)$. Moreover
$$
               |(f^q)'(x)|\ \ge\ \frac R{8|x|}.                    \tag{2}
$$
This also holds without an upper bound on $|x|$.

As in the round-cut construction in FirstEntry §4, use univalent maps $g_i,h_i$ on the unit disk with
$$
         g_i(0)=x_{q-i},\qquad h_i=f^i\circ g_i,\qquad
                 h_i(\mathbb D)\subset B(x_q,R).
$$
Start with $g_0=h_0=x_q+Rz$. When $c$ is omitted by $g_i$ we can take a square root to pass to $g_{i+1}$ without changing $h_i$. Otherwise, at $v=g_i^{-1}(c)$ put $a_i=1-|v|$. Schwarz–Pick gives
$$
              (1-|v|^2)|g_i'(v)|\le R/|D_i|.
$$
Apply the univalent growth theorem after a disk automorphism sending zero to $v$. The point sent to zero has modulus $|v|$, so
$$
       y^2\le |x_{q-i}-c|
        \le (1-|v|^2)|g_i'(v)|\frac{|v|}{(1-|v|)^2}
        \le \frac{R}{|D_i|a_i^2}.
$$
Here $i<q$ and $x_{q-i}-c=x_{q-i-1}^2$. Thus the **sum** of all $a_i^2$ is at most $1/64$, independently of the target. Each cut has $|v|\ge7/8$. Use the [round cut](MandelbrotArea/RoundCut.lean) fixing zero and omitting $v$, with derivative modulus at least $1-2a_i^2$ at zero. Precompose both charts and lift the new $g_i$ by the specified square root. The new $h_{i+1}$ is the precomposition of $h_i$.

In the end $|h_q'(0)|\ge (1-2/64)R\ge R/2$. Quarter gives the asserted inverse disk. Also $g_q$ omits zero since $f^q$ is univalent on its image. Thus $|g_q'(0)|\le4|x|$, proving (2).

## 2. Splitting at the last usable scale

For (1) we may assume $y>0$. Take the horizon $q$ and width $K=1024$ in FirstEntry. Its hypotheses with multiplier floor $7/8$ suffice, by [FilledDisk §1](FilledDisk.md#1-the-part-with-no-strong-attraction). In particular
$$
               |D_i|^{-1}\le C_0(i+1)^3,\qquad H_q\le C_1 q^4.
$$
For $r_k=4\cdot2^{-k}$ use all the good indices with $r_k\ge y$, including $k=0$ as a reference whether good or not. Let $R_*$ be the smallest radius on this list. Since there are only $O(\log(q+1))$ exceptional indices,
$$
                      y\le R_*\le C_2(q+1)^{C_3}y .
$$
Take the first entry time at every listed radius. If $y=1$ and the orbit never reaches the last radius, the bound follows directly from (2) and $|x|\le4$. Otherwise all the entry times exist before $q$.

The segment up to first entrance into $B(0,R_*)$ (using the closed disk for entrance) has derivative modulus at least $(q+1)^{-C_4}$ up to an absolute factor. This is exactly the multiplication in [FirstEntry §5](FirstEntry.md#5-multiplying-the-first-entry-estimates), stopped at the last listed index. No later endpoint condition is used. For increasing consecutive listed indices $u<v$, a nonempty segment costs at most $2^{v-u-1}$ in the reciprocal, and the exponents charge only skipped indices.

Now the suffix starts at modulus at most $R_*$ and still has clearance at least $y$. Use (2) on that suffix. Its derivative modulus is at least $y^2/(512R_* H_q)$, which proves (1).

## 3. What will be used for the area

Set $P_j(c)=f_c^j(c)$, $D_{i,j}=\prod_{i\le v<j}2P_v$, so $D_{0,j}=D_j$. For $G(c)=g_c(c)$ the escape rate, on $0<G\le B2^{-m}$ all $|P_i|$ through $m$ are bounded in terms of $B$. The derivative bound (1) applies to every $D_{i,j}$ through $m$ with its **own** minimum and duration. For a starting modulus greater than 4 use escape directly when $|c|\le3$, as holds for large $m$. Therefore, for each $a\le j$ with $|P_i|\ge r$ for $a\le i<j$, $0<r\le1$,
$$
                   \sum_{i=a}^j |D_{i,j}|^{-1}
                               \le C_5 (j-a+1)^{C_6}/r .            \tag{3}
$$
This conclusion holds also on the part of $\{G\le B2^{-m}\}$ with the same multiplier floor through $m$.

There is a useful gain when parameter derivatives nearly cancel. Write $T=\sum_{i\ge0}1/D_i$ at escaping parameters. For $c$ in $2^{-m-1}<G\le2^{-m}$ let $|P_i|\ge r$ for $a\le i<m$. Then for every $a\le j\le m$,
$$
       |P_j'-D_j T|
          \le\sum_{i>j}|D_{j,i}|^{-1}
          \le C_7 (m-j+1)^{C_8}/r.                                 \tag{4}
$$
Indeed $P_j'=D_j\sum_{i=0}^j1/D_i$ by differentiation. Apply (1) to each term through $m$. Since $1/2<g_c(P_m)\le1$ while $g_c(0)$ is small, a fixed number of steps takes the orbit above modulus 10 and all the intervening marks are uniformly bounded away from zero by compactness. This treats the tail as well, taking $m$ sufficiently large. With $T_m=\sum_{i=0}^m1/D_i$ the finite version needs no escape hypothesis.

In [ShortWindow](ShortWindow.md), (4) is used twice. A small $T$ lets us enlarge a parameter disk when $|D_k|$ is large. It also confines the growth of $P_l$ on much smaller disks for a selected later index $l$.

The inverse-square question of FirstEntry §7.4 concerns a sum over a whole tree, and (1) alone does not give polynomial growth for that sum.
