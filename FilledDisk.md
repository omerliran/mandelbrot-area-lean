# Derivative products on the filled sublevel

Informal proof for review, 29 December 2026. The exterior estimate in [ExteriorDisk](ExteriorDisk.md) does not cover the interior of $M$. To compare the actual centers to the analytic function we need control there as well, including near poles at the centers. The estimate below combines the disk argument of ExteriorDisk with [Inside](Inside.md), a local inverse-coefficient estimate and a choice of a well-separated earlier endpoint.

Write $f(z)=z^2+c$, $x_i=P_i(c)=f^i(c)$, $z_s=x_{s-1}$, $D_{i,j}=\prod_{i\le u<j}2x_u$ and $D_j=D_{0,j}$. Primes on $P_i$ are parameter derivatives. Let $G$ be the Green function of $M$, $dm=dA/\pi$ and $B>0$ fixed. Define
$$
 K_m=\{G\le B2^{-m}\},\qquad
 W_m=\max_{0\le i\le j\le m}|D_{i,j}/P_j|,\qquad
 Q_m=\exp(C\log^2(m+2)).
$$
Constants may depend on $B$ and may increase in inequalities, including the constant in $Q_m$. The result is
$$
        \boxed{\displaystyle
         \int_{K_m}|D_{j,m}/P_m|\,dm
                       \le Q_m 2^{(m-j)/2}\qquad (0\le j\le m).}     \tag{A}
$$
We may assume $m$ sufficiently large. For bounded $m$ the integral is finite because $P_m$ has only simple roots by reduction modulo two. The proof uses $W_m$ only in a region where a local weak square estimate is available.

## 1. The part with no strong attraction

Let $A$ be a large fixed integer to be chosen below and $N=\lceil(m+2)^A\rceil$. In $K_m$ retain the set $\mathcal E$ where there is no finite attracting cycle of period at most $N$ with multiplier modulus below $1-1/(8N)$. We can ignore the countable set with repeated or zero orbit points. The orbit through $m+1$ is bounded by a constant depending only on $B$, and $|c|<3$. By [Inside §2](Inside.md#2-lower-bounds-and-close-visits), on all of $K_m$ we have $|D_{i,j}|\le C_B4^{j-i}$ for $j\le m+1$. In fact any clipped product of multipliers from $i$ to $j-1$ replacing $2|P_u|$ by $\max(4,2|P_u|)$ satisfies the same bound, by the sum of the positive excesses above two.

On $\mathcal E$ every multiplier of $f^q$ at a fixed point, $q\le N$, has modulus at least $\theta^q$, $\theta=1-1/(8N)$. In particular it is at least $7/8$. Hence [LocalCubic.Rate.returns](MandelbrotArea/LocalCubicReturn.lean) gives the local cubic estimate (3) of [FirstEntry](FirstEntry.md) with $2^{-12}$ replaced by $(7/8)2^{-12}$. The collision proof there traps a disk of radius $d/4$ about the input inside a disk about the same input of radius at most $d(2/256+1/32)$, giving multiplier well below $7/8$. These are the only dynamical restrictions used in FirstEntry §§1–4, 7.1 and 7.4, and zero cannot return through $N$. In particular $|D_l|^{-1}\le C(l+1)^3$ through $N$. All constants for the first $m+1$ indices in this last bound are independent of the choice of $A$.

Besides the mass bound of FirstEntry (22), we have, uniformly for $0<r\le 1$ with $\log(1/r)=O_B(m)$ and $0\le p\le N$,
$$
                 m_z\{z: |f^p(z)|<r\}\le Q_m r^2.                 \tag{B}
$$
Here $m_z$ is normalized area in the dynamical plane and $|c|<3$ for large $m$. To see it take the last good radius $R$ at least $r$ for width $K$ a power of two comparable to $(N+1)^2$ and at least $1024$, or take $4$ if the list is empty. FirstEntry (18) gives only $O_A(\log^2(m+2))$ excluded scales so $R/r\le Q_m$. There are $O_B(m+1)$ scales down to $R$. Every point counted enters $B(0,R)$ by time $p$ and starts within the disk of radius four. Use the successive first entrances as in [ReciprocalBounds (8)](ReciprocalBounds.md). In going from a selected radius $R'$ to the next $r'$, the inverse-square sum for a possible positive-length first-entry segment at a fixed endpoint costs $C(R'/r')^2 NK^{-2}$ by the large disk at each individual length. Include the cost one of a zero-length transition. The product of these bounds is at most
$$
 4^{\#\mathrm{excluded}}(1+4 C N K^{-2})^{O_B(m+1)}
                       \le Q_m .
$$
The pre-entry segments are unramified. Integrate over the last disk of radius $R$ to get (B). Counting all paths through length $N$ only overcounts the area of the indicated event. The same reasoning for starting and target at a selected scale includes the identity path.

## 2. A transversality test at one separated endpoint

For $0\le l\le m$ write
$$
    L_l=|D_l|/|x_l|,\qquad d_i=1/D_i,\qquad
    T_l(t)=\sum_{i=0}^{l}t^i d_i .
$$
All $L_l\le e^{C_B(m+1)}$ by the orbit bounds and the cubic estimate. Choose a sufficiently large integer $b$ and put $q=(m+2)^b$. I claim that whenever
$$
    L=L_l\ge 4 q^2,\qquad
      |x_i|\ge 2q/\sqrt L\quad(0\le i<l),                         \tag{C}
$$
one has $|T_l(1)|\ge Q_m^{-1}$. Crucially this condition excludes the terminal $x_l$ itself from the lower bounds on the marks.

### A zero-free disk

There are absolute exponents $a,D$ (depending at most on $B$) such that for $|t|\le 1+(m+2)^{-a}$,
$$
 \|\mathcal Q_l(t)\| \le (m+2)^D\big(|T_l(t)|+1/L\big),\qquad
 \mathcal Q_l(t)(z)=\sum_{i=0}^l \frac{t^i d_i}{z-x_i},                    \tag{D}
$$
where the norm is $L^1$ on a large fixed dynamical sublevel as in [Inside §3](Inside.md#3-relocating-the-poles). This uses that proof at the initial endpoint only, with horizon $m$ in all polynomial costs regardless of $l$. For clarity, one can first assume $L\ge (m+2)^{20}$, and later choose $b$ larger than all fixed requirements.

Indeed in Inside (3a) use $h=2^{-(m+2)^2}$, $B_m=C(m+2)^3$ bounding $|d_i|$ for $i\le m+1$, and $R_0=(m+2)^4 B_m/L$. If the disk about $x_i$ of radius $R_0/|d_i|$ had $g_c<h$, the iterate $f^{l-i}$ would cover the disk of radius $|D_l|R_0/(C_B(m+2))$ about $x_l$ by the harmonic disk estimate there. Its derivative times the source radius is $|D_l|R_0\ge |x_l|\ge e^{-C_B(m+1)}$, as required. The covered radius exceeds $2|x_l|$, so one more step gives a disk about $c$. Repeated blocks $f^{l+1}$ grow the radius by the quadratic rule of Inside with ratio at $R_0$ at least $c_B(m+2)^2$, since $|D_l|^2/L=|D_{l+1}|/2$. After $O_B(\log(m+2))$ blocks the bounded dynamical region is exceeded, within $(m+2)^2$ steps. Thus the displaced poles exist at height at least $h$ with displacements at most $R_0/|d_i|$. By integration of kernel differences their weighted total error in the norm is polynomial in $m$ times $1/L$.

The layer estimate of [MarkedEscape (12)](MarkedEscape.md#proof-of-12) for the displaced poles has only polynomial losses in $m$, since there are at most $m+1$ poles and its height exponent is $(m+2)^2$. For the quadratic-differential pushforward $\mathcal A$ and $e_y(z)=1/(z-y)$, direct addition gives
$$
 \mathcal Q_l-t\mathcal A \mathcal Q_l=T_l e_c-t^{l+1}\mathcal D,\qquad
 \mathcal D=d_{l+1}(e_{x_{l+1}}-e_c),\qquad
 \|\mathcal D\|\le C_B(m+2)/L .
$$
This uses $|d_{l+1}|\,|x_l|^2=1/(2L)$ and $x_{l+1}-c=x_l^2$. Iteration for $(m+2)^2+O_B(1)$ steps and absorption as in Inside (6) give (D), choosing $a$ sufficiently large. No exponent in this part depends on $A$ or $b$.

Set $r=q/\sqrt L$. Then $B(c,r^2)$ contains no pole among $x_1,\ldots,x_l$, by (C). The residue one at $c$ forces $\|\mathcal Q_l\|\ge r^2$ by the local average of $(z-c)\mathcal Q_l(z)$. Thus (D) forbids all zeros of $T_l$ on the indicated disk for $2b>D$ and large $m$.

### Uniform finite inverse coefficients

Take $A>2a+4$ and then take $b$ sufficiently large compared to $A,D$. Write the formal expansion $1/T_l(t)=\sum_{p\ge0}\alpha_p t^p$. The deviation of the finite reciprocal from the transfer operator satisfies
$$
 [t^p](\mathcal Q_l/T_l)=\mathcal A^p e_c-
             \sum_{\substack{s+d=p-l-1\\s,d\ge0}}
                        \alpha_d \mathcal A^s \mathcal D.          \tag{E}
$$
Apply the functional
$$
             \Lambda(V)= r^{-4}\int_{B(c,r^2)}(z-c)V(z)\,dm_z.
$$
It returns the residue at $c$ for the left side by (C), hence $\alpha_p$. Its norm on $L^1$ is at most $r^{-2}$. Since $\mathcal A1=e_c/2$, (B) gives
$$
 |\Lambda(\mathcal A^p e_c)|
     \le 2r^{-2} m_z\{z:f^{p+1}(z)\in B(c,r^2)\}
     =2r^{-2}m_z\{z:|f^p(z)|<r\}
     \le Q_m\qquad(p\le N).
$$
This avoids any restriction on how near to $c$ later poles may approach. Also $\mathcal A$ does not increase the norm on the sublevel, so (E) yields
$$
        |\alpha_p|\le Q_m+C_B(m+2)q^{-2}\sum_{d<p}|\alpha_d|.
$$
The second coefficient times $N$ is below $1/2$ after increasing $b$, proving $|\alpha_p|\le 2Q_m$ through $N$.

Finally (D) and $\|\mathcal Q_l\|\ge q^2/L$ actually give $|T_l(t)|\ge 1/L$ on $|t|\le1+(m+2)^{-a}$ for large $m$. By Cauchy's estimate on that circle,
$$
                 \sum_{p>N}|\alpha_p|
             \le L(m+2)^a(1+(m+2)^{-a})^{-N}\le1
$$
since $L\le \exp(C_B(m+1))$ and $A>2a+4$. Thus the reciprocal at one is at most $Q_m$ after increasing its constant, proving the assertion after (C).

## 3. Finding a separated endpoint without exponential losses

Write $u_s=z_s=x_{s-1}$ and $\mathcal L_s=L_{s-1}$ for $1\le s\le m+1$. For $h\le m+1$ set $U(h)=\max_{1\le s\le h}\mathcal L_s$ and $U(0)=0$. By the cubic estimate,
$$
                \mathcal L_s=|D_s|/(2|u_s|^2)
                              \ge c(m+2)^{-3}|u_s|^{-2}.          \tag{F}
$$
I claim that either $U(m+1)\le Q_m$, or some endpoint $l$ satisfying (C) has $L_l\ge U(m+1)/Q_m$.

Indeed at horizon $h$ with $U=U(h)>q^{20}$, pass to $\lfloor h/2\rfloor$ if $U(\lfloor h/2\rfloor)\ge U/q^{16}$. This step can cost $q^{16}$ at most $O(\log m)$ times. Otherwise there is at most one $s\le h$ with $|u_s|\le q^4/\sqrt U$. All such $s$ are past $h/2$ by (F). If two existed, say $s<t$, then
$$
    |u_{s+i}-u_i|\le 2 |D_{i-1}|\, |u_s|^2 \qquad(1\le i\le t-s).
$$
The first difference is $u_s^2$. At any step this bound gives a relative error at most $2 U(\lfloor h/2\rfloor)|u_s|^2\le 2q^{-8}$, so multiplication by $u_{s+i}+u_i$ preserves the bound by the product estimate $(1+q^{-8})^{m+1}<2$. It follows that $|u_{t-s}|\le 2q^4/\sqrt U$, contradicting (F) since $t-s\le h/2$.

Choose $s_0$ attaining $U$. If $l=s_0-1$ satisfies (C), stop. If not, there is an $s<s_0$ with $|u_s|<2q/\sqrt U$. It is the only small index above. By (F), $\mathcal L_s\ge U/q^3$ for our choice of $b$. All earlier $|u_i|$ exceed $q^4/\sqrt U\ge 2q/\sqrt{\mathcal L_s}$, so $l=s-1$ satisfies (C). This proves the claim, with the alternative of reaching a horizon of size $U(h)\le q^{20}$ absorbed in $Q_m$.

In particular on $\mathcal E$ we have
$$
         W_m\le Q_m\left(1+\max_{0\le i\le m}|P_i'/P_i|\right).
                                                                    \tag{G}
$$
Indeed $W_m\le C(m+2)^3 U(m+1)$ by the prefix bound. At the selected endpoint $|P_l'/P_l|=L_l|T_l(1)|\ge L_l/Q_m$. This proves (G).

## 4. A local weak estimate

Use $\Omega=\{G<C2^{-m}\}$ with fixed $C>4B$, $R(a)=\operatorname{dist}(a,\partial\Omega)$, $Z=\bigcup_{0\le i\le m}\{P_i=0\}$ and $\rho(a)=\operatorname{dist}(a,Z)$. For $a\in\mathcal E$ the positive harmonic functions $\log(2H_C/|P_i|)$ on the disk about $a$ of radius $\min(R(a),\rho(a))$ have center values at most $O_B(m+1)$ by the lower cubic and upper orbit estimates. Here $H_C$ bounds the orbit through $m$ on $\Omega$. By the gradient estimate for positive harmonic functions and (G),
$$
              W_m(a)\le Q_m(R(a)^{-1}+\rho(a)^{-1}).
$$
On $B(a,R(a)/8)$ there are at most $C_B(m+1)^2$ points of $Z$ by Jensen applied at $a$ to each $P_i$ separately. Thus on $B(a,R(a)/16)\cap\mathcal E$ the weak $L^2$ norm is at most $Q_m$, by the same disk argument as in Inside (10). No centers of periods above $m+1$ enter the Jensen count. We make no claim of this local bound on the omitted disks.

Suppose $J$ is a square of side $h\le1$ and $G\le g$ on $4J$, the concentric square of four times the side. We claim
$$
           \int_{J\cap\mathcal E} W_m\,dm
                      \le Q_m h\sqrt{1+2^m g}.                    \tag{H}
$$
At $x\in J\cap\mathcal E$ put $R=R(x)$. On any subset of area $v$ in $B(x,R/16)\cap\mathcal E$, the $L^1$ integral is at most $Q_m\sqrt v$ by integrating the distribution function. This suffices for $R\ge h/100$, using a bounded number of disks of radius $h/1600$ with centers on the part under consideration.

For $R<h/100$ there is a uniform local charge
$$
             \mu(B(x,16R))\gtrsim 2^{-m}/(m+1),
               \qquad \mu=\Delta G/(2\pi).
$$
Indeed choose $y$ at the outer level a distance $R$ from $x$. There is a point $z\in M$ within $3R$ of $x$. Otherwise Harnack on $B(x,3R)$ gives $G(y)\le2G(x)$, impossible. The mean of $G$ on $\partial B(z,8R)$ is at least $G(y)/3$ by the Poisson inequality for nonnegative subharmonic functions. Since $G(z)=0$, the same mean equals $\int_0^{8R}\mu(B(z,u))du/u$ by Jensen. The bound $\mu(B(z,u))\lesssim u^\beta$ for some fixed $\beta>0$ follows by applying Jensen at $2u$ and using the fixed Hölder exponent of $G$ on bounded disks from [DerivativeArc §2](DerivativeArc.md#2-sublinear-orders-in-the-exterior). Thus radii below $c 2^{-m/\beta}$ with a small enough absolute $c$ contribute less than half the lower bound. This proves the charge assertion and also $R\gtrsim 2^{-m/\beta}$.

Group $R$ dyadically. Within one group cover by disks of the above local kind with separated centers at a fixed small multiple of that group's radius. The $16R$ enlargements have bounded overlap and lie inside $2J$. Also $\mu(2J)\lesssim g$, by testing $\Delta G$ against a standard nonnegative cutoff from $2J$ to $4J$ of bounded $L^1$ Laplacian norm. Thus each group needs at most $O((m+1)2^m g)$ disks. There are $O(m+1)$ groups. Partition the set among these disks and apply the weak-square estimate on each piece, then Cauchy–Schwarz to the sum of the square roots of their areas. This proves (H).

## 5. Product ending at a prescribed time

Fix $0\le j\le m$, and at $c\in\mathcal E$ put
$$
         y=\min(1,|x_i|:0\le i<j),\qquad d=|D_j|,\qquad L=2^{m-j}
$$
with $y=1$ if $j=0$. We have
$$
                  |D_{i,j}|\ge y/Q_m\qquad (0\le i\le j).            \tag{I}
$$
Use the partial fractions of [ExteriorDisk §1](ExteriorDisk.md#1-an-arbitrary-suffix-at-a-nonattracting-parameter). The needed inverse-square sum for the preimages of zero still holds by §1 here. At each preimage depth $l<j-i$ the inverse branches over $B(0,y/2)$ are disjoint and omit $P_i$, since $|P_{i+l}|\ge y$. Their quarter disks give the local area bound (7) there. The prefix bound in §1 here controls the other factors, proving (I).

We may now use [ExteriorDisk §2](ExteriorDisk.md#2-a-parameter-disk-with-small-green-function) in the following form. There is a common $Q_m$ such that for $|u|\le y^2/(Q_m d)$,
$$
 \begin{gathered}
     |P_i(c+u)-P_i(c)|\le y/8 \quad(0\le i<j),\qquad
     |P_j(c+u)-P_j(c)|\le y^2,\\
                  G(c+u)\lesssim_B 2^{-j}(L^{-1}+y).                \tag{J}
 \end{gathered}
$$
Indeed the argument through time $j$ uses only the prefix bound and (I). The continuation from time $j$ uses the upper bound $C_B4^{\mathrm{length}}$ for each subproduct of the multipliers from §1. For $j=0$ the claim follows at once from boundedness on the larger disk.

Bin $r\le y<2r$ and $d_*\le d<2d_*$ dyadically. The prefix lower bound and boundedness of the orbit through $m+1$ imply $y\ge e^{-C_B(m+1)}$, so there are $O_B((m+1)^2)$ bins. Cover one bin by occupied mesh squares $J$ of side
$$
                       h=c_0 r^2/(Q_m d_*)\le1 .
$$
Choose $c_0$ small so each $4J$ satisfies (J) relative to its chosen point. For $r\le1/4$ the union of the occupied squares has an orbit point of modulus at most $3r$ before time $j$ at each parameter. In particular $|c|\le2$ there. By [WeakSquare (2)](WeakSquare.md) this union has area at most $C(m+1)^C r^2$, with the same estimate by bounded area for larger $r$. Thus the count of squares is at most $C(m+1)^C r^2/h^2$.

On the part of the bin in $\mathcal E$ we have $|D_{j,m}/P_m|\le W_m/d_*$. The integral there is bounded by (H) and (J) by
$$
         Q'_m \frac{r^2}{h^2d_*}\,h\sqrt{1+Lr}
                         \le Q''_m \sqrt L ,
$$
where primes on $Q_m$ indicate increases of the constant. Sum over the polynomial number of bins to get (A) restricted to $\mathcal E$.

## 6. Filling the attracting components

For each attracting component of period at most $N$, let $g$ be its inverse multiplier chart. The function
$$
            v\ \frac{D_{j,m}(g(v))}{P_m(g(v))}\ g'(v)^2
$$
is holomorphic on the whole unit disk. The only possible pole before multiplication by $v$ is simple at the center, and even that requires the period to divide $m+1$. Integrating the absolute value of the displayed function in angle and **unweighted radius** gives exactly the area integral of $|D_{j,m}/P_m|$ on the component, up to the same normalization. Its angular mean is nondecreasing in radius. The integral over all radii is therefore at most $8N$ times that over $1-1/(8N)<|v|<1$. The corresponding annulus lies in $\mathcal E$ by uniqueness of the attracting cycle. The annuli are disjoint. Summing the bounds and absorbing the factor $1+8N$ proves (A).
