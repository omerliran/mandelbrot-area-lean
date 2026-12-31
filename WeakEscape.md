# A weak repelling cycle delays escape by its whole period divided by the square root of the excess

31 December 2026. Informal. Write $f(z)=z^2+c$, $x_j=f^j(0)$ and $G(c)=\lim_j 2^{1-j}\log^+|x_j|$ for the parameter Green function. Suppose a cycle of **least** period $p$ has multiplier $\lambda$ with $1<|\lambda|\le 2$. Then
$$
          \boxed{\displaystyle
           G(c)\le C\,2^{\,p-p/\sqrt{\log|\lambda|}} .}              \tag{1}
$$
The log is natural. We give the proof including the dependence on $p$, then [apply it to the area pairing](GreenFlat.md). If $c\in M$ the claim is immediate. Otherwise it suffices to bound the number of iterates before escape from below. We will do this by counting all $p$ phases inside one hyperbolic surface of finite area on the region in use.

## 1. Upper bound on the available area

Write $z_i$ for the orbit, indexed modulo $p$, and $r=\max_i|z_i|$. Some $|z_i|\le1$ by the multiplier product, so $|c|\le r+1$ and $r^2\le r+|c|$, giving $r<3$ and $|c|<4$. Choose $100<R<101$ different from every $|x_j|$. Put
$$
 D=B(0,R),\quad m=\min\{j:|x_j|>R\},\quad
 S=\{x_j:1\le j<m\},\quad Y=D\setminus S .
$$
There is no return after the exit, $m\ge3$, and the punctures are distinct. For the density $\rho_Y$ of its Poincaré metric of curvature $-1$,
$$
             \int_{Y\cap B(0,12)}\rho_Y^2\,dA
                                \le 2\pi(m+C_0)                     \tag{2}
$$
with $dA$ ordinary Euclidean area.

Indeed $u=\log\rho_Y$ has $\Delta u=\rho_Y^2$, by the formula $\rho_Y=2|h'|/(1-|h|^2)$ in a local inverse $h$ of the disk universal covering. All punctures except possibly the last have modulus at most $11$ since $|x_j|^2\le R+4$ for $j\le m-2$. One of the circles of radius $25,50$ stays at distance at least five from them all. On this circle $|\nabla u|$ is uniformly bounded. At each point lift its radius-four disk and normalize the lift to send the point to zero. The lift is univalent, and $|\nabla u|=|h''/h'|$ at that point is bounded by distortion.

At a puncture $s$, let $M_s(t)$ be the circular mean of $u$ at radius $e^{-t}$ about $s$. This is convex for large $t$ by subharmonicity on the punctured disk. At each such point the disk of radius $e^{-t}$ centered there lies in $Y$ once $t$ is large enough. Schwarz–Pick gives $M_s(t)\le t+\log 2$, hence $M_s'(t)\le1$. The outward flux of $u$ at the corresponding hole is $2\pi M_s'(t)\le2\pi$. Integrate $\Delta u$ out to the chosen circle, leaving such holes around every puncture inside. Let their radii decrease to zero to obtain (2).

## 2. Disjoint domains for the phases

Put $V_j=f^{-j}(D)$. The closures of $V_{j+1}$ lie in $V_j$, starting with $\overline{V_1}\subset B(0,12)$. For $0\le j<m$, $V_j$ is simply connected and contains zero. Indeed $c\in V_i$ for $i\le m-2$, and pulling back a simply connected domain containing $c$ gives one simply connected domain by the square map. Now $c\notin\overline{V_{m-1}}$, and the two conformal inverse branches on $V_{m-1}$ have disjoint images relatively compact in $V_{m-1}$. For $k\ge m-1$ the components of $V_k$ are the images of $V_{m-1}$ by words of length $k-m+1$ in these branches.

Take $k=m+p-1$. The points $z_i$ lie in distinct components $U_i$ of $V_k$. Otherwise a single word of length $p$ would fix two distinct points in $V_{m-1}$, impossible by Schwarz's lemma and relative compactness of its image. Each $U_i$ avoids $S$ since $|x_{j+k}|>R$ for all $j\ge1$. Thus $U_i\subset Y\cap B(0,12)$.

## 3. Lower bound on the area required

Put $\alpha_i=\rho_Y(z_i)/\rho_{U_i}(z_i)$. The map $f^k:U_i\to D$ is proper and has all its critical values in $S$. Removing the preimages of $S$ gives a covering $U_i'\to Y$, which preserves the Poincaré metric. Therefore
$$
        |(f^k)'(z_i)|\rho_Y(z_{i+k})=\rho_{U_i'}(z_i)
                         \ge\rho_{U_i}(z_i),\qquad
           \prod_{i=0}^{p-1}\alpha_i\ge|\lambda|^{-k}.               \tag{3}
$$
In the product, the densities cancel by the shift of phases. The product of the $p$ derivative moduli is $|\lambda|^k$.

Lift a Riemann map of the disk onto $U_i$ based at $z_i$ to the universal cover of $Y$ based at the same point. This gives a holomorphic disk map $F_i$ fixing zero, with $|F_i'(0)|=\alpha_i$. In these coordinates
$$
 \begin{aligned}
     \int_{U_i}\rho_Y^2\,dA
       &=4\int_{\mathbb D}\frac{|F'_i|^2}{(1-|F_i|^2)^2}\,dA\\
       &=4\sum_{j\ge1}\frac1j\int_{\mathbb D}|(F_i^j)'|^2\,dA
         \ge 4\pi\sum_{j\ge1}\alpha_i^{2j}.
 \end{aligned}
$$
The powers are ordinary products. The last inequality retains the coefficient at degree $j$ of $F_i^j$. By arithmetic and geometric means at each $j$, (2) and (3) yield
$$
       2\pi(m+C_0)\ge\frac{4\pi p}{|\lambda|^{2k/p}-1}.
$$

Hence, taking $C_0\ge0$ and using $\log(1+x)\ge x/(1+x/2)$ for $x\ge0$,
$$
       \log|\lambda|\ge\frac{p}{2k}\log(1+2p/(m+C_0))
             \ge\frac{p^2}{k(m+C_0+p)}
             \ge\frac{p^2}{(m+C_0+p)^2}.                            \tag{4}
$$
Finally $R<|x_m|\le R^2+4$, and all subsequent steps are squaring up to a factor of modulus between $1/2$ and two. Thus $G(c)\asymp2^{-m}$, proving (1).

The power $1/2$ cannot be increased uniformly. At $c=1/4+\epsilon$ real with small $\epsilon>0$ both fixed multipliers satisfy $|\lambda|^2=1+4\epsilon$. In the coordinate $u=x-1/2$ the real critical orbit follows $u\mapsto u+u^2+\epsilon$. It spends at most $1+2/\sqrt\epsilon$ steps with $|u|\le\sqrt\epsilon$. Each band $2^j\sqrt\epsilon\le |u|\le 2^{j+1}\sqrt\epsilon$ costs at most $2+2^{1-j}/\sqrt\epsilon$ steps by the minimum increment on each side. Sum through the fixed escape threshold to get $m=O(1/\sqrt\epsilon)$ and $G(c)\ge c_2\exp(-C_2/\sqrt{\log|\lambda|})$.

## 4. Simultaneous estimate

For $c\notin M$, $|c|\le4$, the same proof gives
$$
       \sum_{\mathcal O:p(\mathcal O)\le P}
       \frac{p(\mathcal O)}
        {|\lambda(\mathcal O)|^{2(m-1+2P)/p(\mathcal O)}-1}
                           \le(m+C_0)/2.                             \tag{5}
$$
Use $k=m-1+2P$, summing over distinct cycles with multiplier $\lambda(\mathcal O)$ and least period $p(\mathcal O)$. The domains for all their points are disjoint. Indeed if two itineraries of periods $i,j\le P$ agree through $i+j$ places, the second agrees with its $i$-shift on $j$ places, hence everywhere. The two then coincide by agreement for $i$ places. Their points are fixed by the same inverse word, so coincide. This proves (5) without any upper restriction on the multipliers.

## 5. A probability bound at the boundary

For each component $U$ let $g_U$ be its inverse multiplier, $p=p(U)$, on a common disk of radius $R_*>1$ as in [UniformContacts §1](UniformContacts.md). The marked cycle has exact period $p$ in this continuation away from multiplier one. Indeed simple marked points continue locally, and any shorter period would persist by uniqueness and continue back to the attracting region. Thus (1) gives, for $0<r<\min(1,R_*-1)$,
$$
             \sup_{|v|\le1+r}G(g_U(v))\le C\,2^{p-p/\sqrt r}.        \tag{6}
$$

Write $\omega$ for harmonic probability of $M$ from infinity. For $0<r\le1/2$ with $1+r'=1+r(1+\sqrt r/p)<R_*$, we have
$$
  \boxed{\displaystyle
    \omega\{c:\text{some least-period }p\text{ repeller has }
                           |\lambda|\le1+r\}
                      \le C p r^{-3/2}2^{2p-p/\sqrt r}.}             \tag{7}
$$
Indeed each such cycle arises from the [converse to the uniform sheet theorem](MultiplierSheets.md). For one sheet let $n_U(c)$ count the solutions of $g_U(v)=c$ for $|v|\le1+r$, with multiplicity. Apply Jensen to $g_U(v)-c$, integrated against $\omega$. Its logarithmic potential is $G$ as the capacity is one. All logarithms are bounded above uniformly and their negative parts are integrable by the potential identity. Therefore
$$
  \log\frac{1+r'}{1+r}\int n_U(c)\,d\omega(c)
   \le \operatorname{avg}_{|v|=1+r'} G(g_U(v))-G(g_U(0))
   \le C\,2^{p-p/\sqrt{r'}} .
$$
Use $p/\sqrt{r'}\ge p/\sqrt r-1/2$ and the lower bound $c_3 r^{3/2}/p$ on the log ratio. There are at most $2^{p-1}$ components of period $p$ by the degree of the center equation, proving (7) even for the integral of the summed counts. In particular for all sufficiently small $r$, summing over $p\ge P$ gives an upper bound $C_4\exp(-c_4 P/\sqrt r)$.
