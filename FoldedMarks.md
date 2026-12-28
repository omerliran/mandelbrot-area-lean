# Folds in period-three projections of the shifted roots

Informal argument for review, 28 December 2026. To evaluate the squared root sum, I tried projecting the marked points on a period-three cycle. The quadratic coordinate used in [OverlapRoots](OverlapRoots.md) comes from this calculation. There is a strict multiplicity error if individual projections are treated as ordinary missing regions. An explicit algebraic point witnesses the error.

Use $dm=dA/\pi$, $a=m(M)$, $f_c(z)=z^2+c$, $P_m=f_c^m(c)$ and $D=2^m$. Let $\Psi$ be the exterior map normalized with leading term $w$. On $\Omega=\{|w|>1\}$ write
$$
                 c(w)=\Psi(w^2),\qquad f_c(z_i)=z_{i+1}
                    \quad(i\bmod 3)
$$
for the analytic choice of one of the two cycles of exact period three constructed in §1. Set
$$
          T=z_0+z_1+z_2,\qquad r_i=z_i+z_{i+1}.
$$
For a projection $F$ below, let $d_F$ be its pole order at infinity, zero if bounded there. Write $N_F(u)$ for the number of preimages of $u$ in $\Omega$, with multiplicity, and put
$$
       A(F)=\int_{\mathbb C}(d_F-N_F(u))\,dm(u).
$$

**Result.** For every complex $\lambda$,
$$
 \boxed{\displaystyle
       6|\lambda|^2 a=
       \sum_{i=0}^2 A(z_i+\lambda c)-\sum_{i=0}^2 A(r_i)+A(T).}         \tag{1}
$$
Both $T$ and all $r_i$ are univalent. For $0<|\lambda|$ sufficiently small, replacing $d_F-N_F$ by its positive part in the **first sum only** overstates the right hand side by at least a fixed strictly positive constant. After division by $6|\lambda|^2$ the apparent answer therefore diverges.

## 1. Elementary parameters on the cycle

The identities
$$
        r_{i+1}=-1-1/r_i,\qquad
        2T=r_0+r_1+r_2,\qquad c=-T^2-T-2                         \tag{2}
$$
follow by dividing successive differences around the cycle and substituting. In fact writing $r=r_0$ gives $r_1=-1-1/r$, $r_2=-1/(r+1)$ and $z_i=T-r_{i+1}$. Substitution conversely gives $z_i^2+c=z_{i+1}$, with repetition only for $r^2+r+1=0$. At these two values $z_i=r/2$, giving parameters on the main cardioid since the fixed multiplier has modulus one.

Take $2T+1=\sqrt{-7-4c(w)}$ with leading term $2iw$. This is analytic since $-7/4\in M$ and the pole has order two. Then $T(-w)=-1-T(w)$ and $T$ is injective since equality of $c$ allows only opposite arguments or the same argument. The map $r\mapsto T$ in (2) has degree three, with simple poles at $0,-1,\infty$ and critical points only at the two fixed points of the order-three rotation $r\mapsto-1-1/r$. These are triply ramified by invariance, exhausting the ramification. Hence the three inverse branches over $T(w)$ can be labeled analytically on the simply connected exterior including infinity. They differ by that rotation. Each is injective since it recovers $T$. One has a simple pole at infinity, the other two are bounded there. Each $z_i$ has a simple pole with leading term $iw$ or $-iw$. The two choices $w,-w$ give all six marked points at each exterior parameter.

## 2. Signed areas and actual shifted roots

All maps here are rational in $r$ and bounded toward $|w|=1$. Thus preimage counts are bounded by rational degree. For large $|u|$ they are precisely the pole order by the local count at infinity. The argument principle gives
$$
           A(F)=\lim_{\rho\downarrow1}
                 \frac1{2\pi i}\oint_{|w|=\rho}\bar F\,dF .          \tag{3}
$$
Indeed the circle integral is area with winding number, namely pole order minus the exterior count beyond $\rho$. Use dominated convergence. This includes the sign for a bounded univalent branch, where $A$ is minus the area of its image. Also $A(c)=2a$. Expanding the integral gives
$$
          \sum_i A(z_i)=\sum_i A(r_i)-A(T)
$$
by $z_i=T-r_{i+1}$ and $\sum r_i=2T$. The cross terms between $T$ and $c$ vanish since $T+1/2$ is odd in $w$ and $c$ even. This proves (1).

Here is a root version of (3) that avoids sampling the unknown boundary. For $R=D,2D$ take the $2D$ solutions $w$ in $\Omega$ of $P_m(c(w))=-R$ and form $J_m(F,R)=\sum |F(w)|^2$. They are the two lifts of each actual root. Labeling $T$ and $r_i$ can be done by continuation from infinity. Then
$$
              \frac{J_m(F,2D)-J_m(F,D)}{2\log 2}\longrightarrow A(F).
                                                                         \tag{4}
$$
For the mesh proof write $F(w)=\sum_{j\le d_F} b_j w^j$. The negative coefficients have $\sum_{j<0}|j||b_j|^2<\infty$ by (3) and Parseval. By the [exterior estimate](OrbitSamples.md) we have $P_m(c(w))=w^{2D}+O(1)$ with error at most three. Rouché locates one lift within $O(1/(DR))$ of each solution of $w^{2D}=-R$. At this mesh Cauchy gives derivative $O_F(D/\log R)$, so replacing all lifts costs $O_F(D/(R\log R))=o(1)$.

On the exact mesh of radius $\rho=R^{1/(2D)}$, the diagonal sum is $2D\sum_j|b_j|^2\rho^{2j}$. For the off-diagonal terms, for each gap $2Dk$, $k\ge1$, use
$$
   \sum_{j\le d_F}|b_j b_{j-2Dk}|\rho^{2j-2Dk}
                         \lesssim_F (Dk)^{-1/2}R^{-k}.
$$
This follows by Cauchy–Schwarz and the weighted bound on the second factor. After multiplying by the mesh size, the total is $O_F(\sqrt D/R)$. On differencing the two diagonal sums and dividing by $2\log 2$, the mean value theorem and dominated convergence give $\sum_j j|b_j|^2=A(F)$. This proves (4).

## 3. A strict excess on an open disk

One can find the necessary critical point without approximating the boundary of $M$. In (2) put $x=1+2/r_0$. We use $x$ just as a rational coordinate here. Direct substitution gives
$$
   4z_0+1=x+\frac{8x}{x^2-1},\qquad
   W=4T+3=-x+\frac{8x}{x^2-1},\qquad c=-\frac{(W-1)^2+28}{16}.
$$
The numerator of the derivative of $4z_0+1$ is $x^4-10x^2-7$. Take $x^2=5-4\sqrt 2$. The corresponding parameters are
$$
         c_*=\frac{-9+4\sqrt2\ \pm i\sqrt{11+8\sqrt2}}8 .
$$
They satisfy $|P_{39}(c_*)|>2$, by the [integer interval certificate](check_overlap.py), so they are exterior parameters. Only these two nonreal solutions are used. The derivative of $c$ with respect to $x$ is nonzero there, since $W'= -2$ at the critical point and $W\ne1$. The critical point therefore occurs on one of the $z_i(w)$ in $\Omega$ after a cyclic relabeling or change of the lift. The coordinates at that point are regular and the critical point is simple.

Fix a small disk about this point with closure in $\Omega$. For $u$ in a small target disk about the critical value and all sufficiently small $|\lambda|$, Rouché gives two solutions of $z_i(w)+\lambda c(w)=u$ on the source disk, counted with multiplicity. There is also a solution near infinity for $0<|\lambda|$ small. Indeed in the coordinate $t=1/w$, the equation after multiplication by $t^2$ has a simple zero at zero for $\lambda=0$, and value $\lambda$ at zero in general. The nearby zero for $\lambda\ne0$ is finite in the $w$-plane and the neighborhoods can be taken disjoint. Thus $N_{z_i+\lambda c}\ge3$ on a fixed target disk, whereas the pole order is two. This proves the strict excess.

An important distinction is that after summing **all three counts** there is no negative deficit for $\lambda\ne0$. The rational function $z_0+\lambda c$ on the $r$-sphere has degree six, with double poles at $0,-1,\infty$. The three disjoint branch images for $r$ over $T(\Omega)$ supply at most those six preimages altogether. Hence (1) does not rule out working with the total count. It shows why discarding excesses before combining the branches does not give the scalar.
