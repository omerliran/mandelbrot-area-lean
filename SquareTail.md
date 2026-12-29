# A uniform tail estimate at inverse square

Informal proof, December 29, 2026. Let $f(z)=z^2+c$ with $c$ in a fixed bounded disk. Write $dm=dA/\pi$ and $C$ for a periodic orbit of least period $p_C$ and multiplier $\mu_C$. Fix $\rho>1$. The constants below depend only on $\rho$ and the disk. Use $\lambda_C=\log|\mu_C|$, with $\log 0=-\infty$. For $p\ge1$ and $u\ge\log\rho$ we have
$$
  \boxed{\displaystyle
    H_p(u,c)=p\!\!\sum_{\substack{p_C=p\\\log|\mu_C|\ge u}}
          |\mu_C|^{-2}
         \ \le\ K\frac{p^2}{u^2}\log(e+p/u)\exp(-\kappa u^2/p) }                 \tag{1}
$$
with $\kappa>0$ and $K$ sufficiently large. Each orbit occurs once in the sum, so the factor $p$ counts all its phases. In particular for every $A>0$ there is a $K_A$ with
$$
   \sup_c H_p\big(K_A\sqrt{p\log(ep)},c\big)=O_A(p^{-A}).            \tag{2}
$$
The supremum includes nonhyperbolic parameters in the disk. Section 4 also gives a bound with the squared Lyapunov exponent inserted in (1), and uniform summability over every period at the cost of a logarithmic weight. We first bound the area near points having a large derivative. At a given center, the first radii at which the successive iterates become large form a single decreasing sequence. Its drops provide disks of escape at many scales. Then we count phases near the critical point using an inverse radius that follows the orbit.

This complements [PowerPacking](PowerPacking.md) at exponent two. In the parameter integral over $X<p_C\le2X$ with $|\mu_C|\ge\rho$, every fixed bounded multiplier range contributes $o(1)$ as $X\to\infty$ by the argument there. Formula (2) controls the other end, even before integration. The intermediate range of multipliers diverging below the cutoff is unresolved. Neither estimate evaluates the area in finite form.

## 1. The area near a set with large derivative

Choose $R>2$ so large that $|f(z)|>2|z|$ for $|z|\ge R$. The following estimate works in both the dynamical and the parameter plane. Write $F_j(x)$ for either of the following two sequences,
$$
      F_0(x)=x,\quad F_{j+1}(x)=F_j(x)^2+c,
      \qquad\text{or}\qquad
      F_0(x)=0,\quad F_{j+1}(x)=F_j(x)^2+x.
$$
Let $S$ be any set in $|x|\le R$ on which $|F_j|\le R$ through $p$ and $\max_{0\le j\le p}|F_j'|\ge e^u$. For a fixed $C_0>0$ put
$$
        E=\{w:\operatorname{dist}(w,S)<C_0 e^{-u}\}.
$$
Then for $e^{-u/16}\le r\le 2R$, all $v$, and $u\ge K\sqrt p$,
$$
          m(E\cap D(v,r))\le C r^2\exp(-\kappa u^2/p).              \tag{3}
$$
Here constants can also depend on $C_0$.

For $x\in S$ let $t_l$ be the first radius at which the maximum of $|F_l|$ on the closed disk about $x$ reaches $3R$. Cap the radius at $R$, taking $t_l=R$ if no such radius exists up to $R$. The sequence is nonincreasing since points on these disks satisfy $|z|\le 2R$ and both recursions then preserve modulus above $3R$. Moreover
$$
             t_0=R,\qquad t_p\le3R e^{-u}.
$$
The second bound follows by Cauchy at an index realizing the derivative lower bound. If $S$ is nonempty, $u\le p\log(2R+1)$ by the chain rule.

For every $x\in S$ use the scales
$$
     a_j=r\,2^{-j},\qquad 6\le j\le\lfloor u/(2\log2)\rfloor .
$$
There are $J\asymp u$ scales, and $a_j\ge e^{-9u/16}$. Take $K$ sufficiently large throughout. Thus $t_p<a_j/2<a_j<t_0$. Write $N_j$ for the number of positive drops after truncating the whole sequence to $[a_j/2,a_j]$. This is at most one plus the number of intermediate $t_l$ strictly between the endpoints. Since the open intervals are disjoint,
$$
                \sum_j N_j\le J+p.
$$
At least half the scales therefore have $N_j\le k=\lceil C_1p/u\rceil$ with $C_1$ fixed large, and $k\asymp p/u$.

At one such scale $a=a_j$ let $v_l$ denote the truncated sequence. Its drops sum to $a/2$. Keep the drops $\Delta_l=v_{l-1}-v_l\ge a/(4k)$, whose sum is at least $a/4$. For a retained drop some point at distance $v_l$ from $x$ has $|F_l|\ge3R$. Throughout $D(x,v_{l-1})$ the preceding iterate has modulus at most $3R$, so $|F_l|$ is bounded there by $9R^2+2R+|c|$ in the first recursion and $9R^2+2R$ in the second. Cauchy gives a disk of radius $c_2\Delta_l$ around the selected point on which $|F_l|>R$, with $c_2>0$ fixed small. For example the variation on this disk is at most the corresponding upper bound times $c_2/(1-c_2)$. This disk misses $S$.

Move the disk center outward along the radius by $c_2\Delta_l/2$ and reduce the disk radius to $\rho_l=c_2\Delta_l/4$. This gives disks $D(y_l,\rho_l)$ in $D(x,a)$ with
$$
    \rho_l\gtrsim a/k,\qquad \sum_l\rho_l\gtrsim a,\qquad
     (|y_l-x|-\rho_l,|y_l-x|+\rho_l)
                   \ \text{pairwise disjoint}.                     \tag{4}
$$
Indeed each radial interval lies inside $(v_l,v_{l-1})$. These disks even miss $E$, since the margin to the original disk boundary is $\rho_l$ and $a/k\gtrsim e^{-9u/16}/p\gg C_0 e^{-u}$ by $u\ge K\sqrt p$.

## 2. Adding the missing widths

Use four grids of squares with top side $r$ and successive dyadic subdivisions. In each coordinate use boundaries at $r(\tau+2^{-j}\mathbb Z)$ at depth $j\ge0$ with fixed $\tau=0$ or $1/3$. At a given level the two families of parallel boundaries have mutual distance at least one third of the side. Use half-open squares. Call a square $G$ below the top level **first missing** if it misses $E$ but its parent meets $E$. They are disjoint within each grid. With $s(Q)$ the side of a square, mark $Q$ meeting $E$ when
$$
    \sum_{\substack{G\subset Q\ \text{first missing}\\
                    s(G)\ge c_3 s(Q)/k}}s(G)\ge c_4 s(Q)             \tag{5}
$$
for sufficiently small fixed $c_3,c_4>0$.

For any $w\in E$ take $x\in S$ within $C_0 e^{-u}$. At every scale $a$ supplying (4), one grid has a square $Q$ of side $16a\le r$ containing $D(w,2a)$, by the boundary separation. It contains the disks of (4). Each $y_l$ belongs to a descendant of side in $[\rho_l/8,\rho_l/4]$ lying inside its disk. Enlarge that descendant to its first missing ancestor $G$ in $Q$, possibly the descendant itself. Its side is at least $c_3s(Q)/k$. For all disks assigned to the same $G$, their centers belong to $G$ and their radii are at most $8s(G)$. The radial intervals in (4) are contained in one interval of length at most $(\sqrt 2+16)s(G)$, by the Lipschitz bound on distance to $x$. By disjointness their radii sum to at most a constant times $s(G)$. This proves (5). The scales give distinct levels. Each point of $E$ therefore belongs to at least $c_5 u$ marked squares in one of the four grids.

For each square $T$ the following packing estimate holds within its grid, with $|Q|=s(Q)^2$,
$$
            \sum_{Q\subseteq T,\ Q\ \text{marked}}|Q|\le C k\,|T| .
$$
Multiply (5) by $s(Q)$ and sum. Each $G$ contributes $s(G)$ times a sum of ancestor sides bounded by $2k s(G)/c_3$. Sum the areas of the disjoint $G$ inside $T$.

As a result, the area of points in $T$ with $m$ or more marked squares on their descending chains is at most $2\exp(-c_6m/k)|T|$. Indeed take $m_0=\lceil2 Ck\rceil$. The union of the $m_0$th marked squares on the chains has area at most $|T|/2$ by integrating the count. Restart at their children and iterate. Boundedly many top squares in each grid cover $D(v,r)$. Since $u/k\asymp u^2/p$, this proves (3).

In fact, for any $0<r\le2R$ we can replace the exponent $-\kappa u^2/p$ in (3) by
$-\kappa (\log^+(r e^u))^2/p$, with adjusted constants. To see this, set $U=\log(r e^u)$. If $U<K\sqrt p$ use the area of the whole disk. Otherwise keep $u$ in the derivative and neighborhood conditions and use $U$ in the number of scales, in $k$ and in the marked square count. We have $U\le C_R p$ if $S$ is nonempty. The least scale is at least $r e^{-U/2}=e^{-u}e^{U/2}$. This still exceeds $2t_p$, and after division by $k$ it still dominates the neighborhood thickness. All other arguments are unchanged.

## 3. A radius along a periodic orbit

For a cycle of period $p$ with $\lambda=\log|\mu|>0$ use the phases $x_i$, $f(x_i)=x_{i+1}$, extended periodically. Put
$$
 \begin{aligned}
    r_i&=|x_i|,\qquad d_{i,k}=\prod_{j=1}^k 2r_{i-j},\\
    \frac1{s_i}&=\sum_{k\ge1}\frac1{r_{i-k}d_{i,k}},\qquad
    b_i=\frac{s_i}{r_i},\qquad q_i=\log(1+b_i).
 \end{aligned}
$$
The radii $r_i$ are positive, the series converges by $|\mu|>1$, and $s_i\le 2r_{i-1}^2\le2R^2$ by the first term. By shifting the series,
$$
    s_{i+1}=\frac{2r_i s_i}{1+b_i},\qquad
    |(f^{j-i})'(x_i)|=\frac{s_j}{s_i}\exp\left(\sum_{k=i}^{j-1}q_k\right),
    \qquad \sum_{i=0}^{p-1}q_i=\lambda .                             \tag{6}
$$

For an absolute $\epsilon>0$ the inverse of any $f^l$ taking $x_i$ to $x_{i-l}$ exists and is univalent on $D(x_i,\epsilon s_i)$. Indeed starting from $|e_0|<\epsilon s_i$ take successive displacements
$$
 e_k=x_{i-k}\left(\sqrt{1+e_{k-1}/x_{i-k}^2}-1\right),
$$
with the root near one. For $|v|\le1/2$ we have $|\sqrt{1+v}-1|\le(|v|/2)e^{2|v|}$ by rationalizing. Inductively $|e_k|\le2|e_0|/d_{i,k}$. Given this through $k-1$, the perturbations of the square root arguments through $k$ have sizes at most $4|e_0|/(r_{i-j} d_{i,j})$ at step $j$. Their sum is bounded by $4\epsilon$. Thus all roots are defined and the accumulated correction factor is at most $e^{8\epsilon}<2$. This proves the induction, and the right inverse identity gives injectivity.

In what follows restrict to $|\mu|\ge \rho$. Let $h_i$ be the inverse fixing $x_i$ for $f^p$. For a fixed small $\delta=\delta(\rho)>0$, set
$$
                      E_i=h_i(D(x_i,\delta s_i)).
$$
On four times the input disk the derivative has modulus below one by Koebe distortion. Thus $E_i$ lies inside its input disk. At fixed $p,c$ the $E_i$ over **all** these phases and cycles are disjoint. If two met, the inverse germs would agree at the forward image of a common point and hence on the intersection of the enlarged disks. The smaller center would be a second fixed point in the larger contraction disk, impossible. By distortion and quarter,
$$
 D(x_i,c_0 s_i e^{-\lambda})\subset E_i
           \subset D(x_i,C_0\delta s_i e^{-\lambda}),
        \qquad |z|\asymp r_i\quad(z\in E_i),                        \tag{7}
$$
where $c_0>0$ is fixed. The last assertion uses $b_i\le e^\lambda-1$ from (6) and small $\delta$.

## 4. Counting the inverse squares

There is a slightly stronger assertion, with $\chi_C=\lambda_C/p_C$,
$$
    p\!\!\sum_{\substack{p_C=p\\\lambda_C\ge u}}
                \chi_C^2 |\mu_C|^{-2}
        \le K\log(e+p/u)\exp(-\kappa u^2/p).                         \tag{8}
$$
We may suppose there is a cycle being counted. On its phases, put
$$
 L_i=1+\log(R/r_i),\qquad
 A=1+\log(2R),\qquad T=Ap/u .
$$
Then $\sum_i L_i=Ap-\lambda_C\le Ap$ and $T\ge1$. For any $b,t\ge0$ we have
$\log(1+b)\le t+be^{-t}$. Apply this with $t=L_i/(2T)$. The $t$ terms sum to at most $u/2$. Thus by (6) and Cauchy–Schwarz,
$$
         \frac{\lambda_C^2}{4}
     \le\left(\sum_i b_i e^{-L_i/(2T)}\right)^2
     \le Ap\sum_i \frac{b_i^2 e^{-L_i/T}}{L_i}.                      \tag{9}
$$

Group the phases by the annuli $r/2<r_i\le r$ for $r=R2^{-j}$, $j\ge0$, so $L_i\asymp1+j$. In each annulus, (7) gives disjoint sets contained in $D(0,2r)$ with areas at least $c_7 r^2 b_i^2 e^{-2\lambda_C}$. Thus
$$
 \sum_{\substack{p_C=p\\\lambda_C\ge u}}e^{-2\lambda_C}
       \sum_{i:\ r/2<r_i\le r} b_i^2
        \le C
          \begin{cases}
           \exp(-\kappa u^2/p)& r\ge e^{-u/16},\\
           1& r<e^{-u/16}.
          \end{cases}                                                \tag{10}
$$
Indeed take all phases from these cycles for $S$ in (3) with $F_l=f^l$ and $C_0$ large enough to include all of (7) in $E$, since $s_i\le2R^2$. Apply (3) on $D(0,2r)$ for the first case if $u\ge K_0\sqrt p$ with $K_0$ as required there. Below that threshold the trivial area estimate suffices after increasing the constant.

For $r<e^{-u/16}$ we have $L_i>u/16$, so
$e^{-L_i/(2T)}\le e^{-u^2/(32Ap)}$. Use this half of the exponential in (9) to obtain a common exponential bound for the weighted version of (10) with a possibly smaller $\kappa$. The remaining weight is summable with
$$
 \sum_{j\ge0}\frac{e^{-j\log(2)/(2T)}}{1+j}\lesssim\log(e+T).
$$
Multiplying (9) by $e^{-2\lambda_C}/p$ and summing proves (8). Using $\chi_C\ge u/p$ gives (1), and increasing the constant in the cutoff yields (2).

In particular, for every $\eta>0$ the sum
$$
       \sum_{C:\ |\mu_C|\ge\rho}
       \frac{\chi_C^2 |\mu_C|^{-2}}
            {(1+\log^+(1/\chi_C))^{2+\eta}}                         \tag{11}
$$
converges with uniformly vanishing tails on the parameter disk. Indeed the contribution at period $p$ from $\chi_C\le p^{-1/4}$ is $O_{\rho,\eta}(1/(p\log^{1+\eta}(ep)))$ by (8) at $u=\log\rho$. The rest decays exponentially in $\sqrt p$ by (8) at $u=p^{3/4}$ for large $p$. Likewise for each $s>2$,
$$
  \sum_{\substack{p_C=p\\ |\mu_C|\ge\rho}}\chi_C^s|\mu_C|^{-2}
         \lesssim_{\rho,s}p^{-s/2}\log(ep).
$$
To see this, on $\chi_C\le1/\sqrt p$ keep out the factor $p^{-(s-2)/2}$ from the weight. Above this, sum (8) at $u=2^j\sqrt p$, $j\ge0$, with factor $(2^{j+1}/\sqrt p)^{s-2}$, adjusting the finitely many small periods if necessary. These summability results do not require a measure-zero exceptional set.
