# Arbitrary phases and interlacing at the derivative level

Informal proof for review, 30 December 2026. With $P=P_n$, $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $D=2^n$, $d=D-1$, put
$$
 H=P',\qquad J_s=\sum_{H(b)=s}|b|^2,\qquad
 \mathcal A_n(T)=m\{c:|H(c)|<T\},\qquad dm=dA/\pi.
$$
All sums include multiplicity. Write $G=G_M$, $A(t)=m\{G<t\}$ at positive $t$ and $a=m(M)$. We use [FourthTrace §5](FourthTrace.md) and [ThinLevels](ThinLevels.md). For comparison see Sieve Finch [#2920](https://sciencejournal.ai/swarm/files/fileset:0609f21176d28005b186cc2bef0c8d08dd22b07d4659b436b51be0c469dd7b2e), [#2922](https://sciencejournal.ai/swarm/files/fileset:57768ef0cb66089489b972193603215a27725579e12a28122481243325ca22b6) and [#2924](https://sciencejournal.ai/swarm/files/fileset:25cceb28586042b8662637a1e26121e2d9a5ac10d30363f7d74b9b96dfe67c3f) for signed critical-value measurements. Here the two polynomials are just $H$ minus constants.

There are absolute $c,\eta>0$ such that for all $D^{1/2-\eta}\le T\le D^2$,
$$
      \boxed{\displaystyle
      \sup_{\theta,\phi}|J_{T e^{i\theta}}-J_{T e^{i\phi}}|
                   =O(D^{-c}).}                                      \tag{1}
$$
The bound holds even at multiple roots. It comes from two different estimates. The inner region uses a truncated square of the critical values and cancellation on paired disks. In the exterior we straighten the phase only on the side on which the inverse exists, retaining the moving endpoints when shifting the angular contour.

For example take $T_n=2^{\lceil n/2\rceil}$ and
$$
      B_n=\frac{J_{2T_n}-J_{T_n}}{2\log2},\qquad h_n=\frac{\log T_n}{D}.
$$
We will prove that eventually
$$
 \boxed{\displaystyle
 a<A(h_{n+1})< B_n<A(h_n),\qquad
                    B_n-B_{n+1}\asymp h_n A'(h_n).}                 \tag{2}
$$
Thus $B_n$ is eventually decreasing to $a$. One may independently rotate both targets or discard the common family of disks of FourthTrace §5, or do both. There is no claim of a numerical onset or a finite evaluation of the limit.

## 1. The inner region

Take $\delta,\eta=\delta/4$ from FourthTrace with $0<\delta<1/10$. Set
$$
       \epsilon=\delta/100,\qquad b=\epsilon(\log D)/D,\qquad R=D^{3\epsilon}.
$$
Below, $c_*>0$ in an error exponent may decrease from line to line. Uniformly in the stated range,
$$
        m\{ |P|\le R,\ |H|\ge\sqrt T\}=O(D^{-c_*}).                 \tag{3}
$$
Indeed $|P|\le R$ implies $G\le h=(3\epsilon\log D+C)/D$ by escape. Up to height $h+1/D$ we have $|P|\le C'R$ by the same comparison. A point of the set in (3) is within $2C'R/\sqrt T$ of the latter level by Cauchy. Apply [ThinLevels (1)](ThinLevels.md) with $N=\log D$ and threshold $\log(\sqrt T/(2C'R))\gtrsim\log D$.

For $|s|=T$ put
$$
    U_s(c)=\log|1-H(c)/s|-\log^+|H(c)/s|.
$$
We prove
$$
                      \int_{G\le b}|U_s|\,dm=O(D^{-c_*}).            \tag{4}
$$

Use a radial function whose Laplacian stops at $R$,
$$
     g_R(z)=
       \begin{cases}
         |z|^2,&|z|\le R,\\
         R^2(1+2\log(|z|/R)),&|z|>R .
       \end{cases}
$$
In bracket notation for sums over roots, Green's formula gives
$$
 \begin{aligned}
 \frac{[g_R(P)]_{H-s}-[g_R(P)]_H}{T^2}
       &=2\int_{|P|\le R} K(H/s)\,dm,\\
 K(x)&=|x|^2\big(\log|1-1/x|+\Re(1/x)\big).
 \end{aligned}                                                       \tag{5}
$$
Indeed $g_R$ is $C^1$ with no boundary measure in its Laplacian. The boundary term at infinity against $\log|1-s/H|$ vanishes since the latter is $O(|c|^{-d})$ there. The linear correction integrates to zero. In fact the change of variables under $P$ gives $\int_{|P|\le R}\bar H\,dm=0$, since $\sum_{P(c)=w}1/H(c)=0$ at every regular $w$ by partial fractions.

The left side of (5) is $O(D^{-c_*})$. All roots have $|P|\le65T$ by FourthTrace §3.1, so $g_R(P)=O(R^2\log D)$. For $T\ge D^{2/3}$ multiply this by $2D/T^2$. Otherwise the unmatched root count is at most $D^{1-\delta}$ per list by FourthTrace §5 and $D^{1-\delta}R^2(\log D)/T^2=O(D^{-c_*})$. On the paired disks the two function values differ by at most $C T^2 D^{-1.97}$ by (14) there, since $|P|\le3$.

For $|x|\le1/2$, both $K(x)$ and $\log|1-x|-\log^+|x|$ are $O(|x|)$. On the whole plane $K$ is bounded above, by Taylor expansion at infinity and the negative sign of the singularity at one. Thus (3) bounds the positive integral of $K$ by $O(D^{-c_*})$, splitting at $|H|=\sqrt T$. Formula (5) gives the same bound for its negative part. On $|H|\ge\sqrt T$ use
$$
   \big|\log|1-x|-\log^+|x|\big|\le C(1+K^-(x)).
$$
On the complement use the small-argument estimate. This proves (4), even on the larger set $|P|\le R$.

## 2. Straightening on a half-cylinder

Write $Z(w)=\Psi(e^w)$ where $\Psi$ is the inverse exterior map. On $w=t+i\theta$, $t\ge b/3$, there is a holomorphic periodic logarithm of $e^{-dw}H(Z(w))/D$, vanishing at infinity, such that
$$
  H(Z(w))=D e^{d v(w)},\qquad
  v(w)= w-\frac{\log\Psi'(e^w)}d+\frac{\zeta(w)}d,\qquad
                       |\zeta|=O(e^{-Db/2}).                        \tag{6}
$$
Indeed when $t$ is small but $Dt$ large the escape product gives $P(Z(w))=e^{Dw}(1+O(e^{-2Dt}))$, as in #2920 §1. This follows by summing $2^{-j-1}\log(1+Z(w)/P_{n+j}(Z(w))^2)$, since $|P_{n+j}(Z(w))|\asymp e^{D2^jt}$ by escape. The branch is fixed on the positive real ray. Differentiate by Cauchy on a disk of radius $1/D$ to get the derivative estimate on $t=b/3$. The normalized differentiated expression $H(Z(w))Z'(w)/(D e^{Dw})$ tends to one at infinity. The maximum principle on the entire outer region gives the logarithm $\zeta$ and the bound above.

On $t\ge b/2$ the local distortion estimate for $\Psi$ and Cauchy on $\zeta$ give
$$
     |v'-1|\le C/(db),\qquad
     |v(w)-w|\le C(1+\log(1/b))/d .                                \tag{7}
$$
The second estimate follows by integration of $|(\log\Psi'(e^w))'|\le C/t$ for $t\le1$ and the normalization at infinity. The first bound tends to zero, so $v$ is injective on this half-plane by integration over segments. It respects translations by $2\pi i$. The image of $t>b$ is the open region
$$
           x>B(y),\qquad v=x+iy,
$$
where $B$ is real analytic and periodic with $|B'|\le C/(db)$. Indeed the boundary imaginary coordinate increases with derivative $1+O(1/(db))$, and (7) gives properness and the side of the graph.

Put $F=Z\circ v^{-1}$ and $\mathcal J(x,y)=|F'(x+iy)|^2$. At any real $(x,y)$ on or to the right of this graph the function of the angular variable extends analytically to $|\Im y|\le b/10$ in the vertical direction, with bound
$$
          |\mathcal J(x,y+iu)|\le C\mathcal J(x,y)
                   \qquad(0\le u\le b/10).                         \tag{8}
$$
Here the extension uses $F'(x+iy)\overline{F'(x+i\bar y)}$. Indeed the inverse exists on a disk of radius $b/4$ about each point by (7) on the larger half-plane and Rouché. The composed map is univalent on that disk since the original inverse images have diameter less than $2\pi$. Distortion gives (8).

## 3. The nonconstant angular modes

For $s=T e^{i\alpha}$ put $x_0=\log(T/D)/d$. Away from $x=x_0$ the exact Fourier series is
$$
        U_s(F(x+iy))=-\Re\sum_{k\ge1}
          \frac{e^{-kd|x-x_0|+ik(dy-\alpha)}}{k}.                   \tag{9}
$$
Integration on the region $x>B(y)$ uses one period in $y$ and density $\mathcal J/\pi$. The series is absolutely integrable for each sufficiently large $n$. On a bounded portion this follows from the locally integrable majorant $-\log(1-e^{-d|x-x_0|})$ and boundedness of $\mathcal J$ for fixed $n$. Near infinity $\mathcal J\le C e^{2x}$ uniformly, by (6)–(7). Also
$$
       \int_{x>B(y)} e^{-d|x-x_0|}\mathcal J(x,y)\,dx\,dy\le C.
$$
In fact the part $x\le1$ maps into a bounded disk by (7), and the remaining integral is bounded by exponential decay since $x_0=O(\log D/D)$.

For a regular $x$ the set of allowed $y$ is a union of finitely many intervals modulo $2\pi$, possibly empty or the full period. Shift each interval to height $b/10$ in the complex $y$ variable. Contributions at a period seam cancel. The same argument works for a constant $B$, excluding its value. By (8) the horizontal terms cost in total $O(e^{-db/10})$, using the preceding integral and summing $e^{-kdb/10}/k$.

For each endpoint $y$ the vertical contribution to the $k$-th term before the factor $e^{-kd|x-x_0|}/k$ is at most $C\mathcal J(x,y)/(kd)$ by integration of $e^{-kdu}$. Integrate over $x$ by the one-variable area formula on the graph and use (7). Summing over $k$ gives the upper bound
$$
  \frac{C}{d^2 b}\int_0^{2\pi}
       e^{-d|B(y)-x_0|}\mathcal J(B(y),y)\,dy .                    \tag{10}
$$

In boundary coordinates $w=b+i\theta$ this is at most
$$
 \frac{C}{(db)^2}\, b\int_0^{2\pi}|Z'(w)|^2
              \min\left(\frac{|H(Z(w))|}{T},
                        \frac{T}{|H(Z(w))|}\right)d\theta .
$$
Without the minimum, the expression after the prefactor is bounded by a constant times the physical area between heights $b$ and $2b$, by distortion on each ray. Where $|H(Z(w))|\le\sqrt T$ the minimum thus gives a power saving. On the remaining angles thicken from $b$ to $2b$ again. Throughout these radial segments $|H|$ increases by (6)–(7), and $|P|\le R$ by escape. Apply (3). This proves that (10) is $O(D^{-c_*})$, and hence
$$
               \left|\int_{G>b}U_s\,dm\right|=O(D^{-c_*}).          \tag{11}
$$
Absolute values are outside the integral in (11), in contrast with the inner estimate (4).

Finally let $\bar J(T)$ be the angular mean of $J_s$. The logarithmic potential formula on the radius-four disk and Jensen's formula give
$$
              J_s-\bar J(T)=2\int_{\mathbb C} U_s\,dm .
$$
Indeed $|H|>T$ beyond the disk by factoring $H$ over its roots of modulus at most two. There $U_s=\log|1-s/H|$ has zero mean on every circle by its expansion at infinity and is absolutely integrable for $d>2$. The combination of (4) and (11) proves (1). Moreover for $T_2>T_1$ in the allowed range, with arbitrary $|s_j|=T_j$,
$$
          J_{s_2}-J_{s_1}=
              2\int_{T_1}^{T_2}\mathcal A_n(u)\,\frac{du}{u}
                      +O(D^{-c_*}).                                 \tag{12}
$$
This follows by subtracting the two angular means and integrating the change in $\log\max(u,|H|)$.

## 4. Bracketing by ordinary exterior areas

For $T$ in (1) write $h=(\log T)/D$. Uniformly for $T\le u\le 2T$ and for any fixed $B_*>0$, put
$$
     h_-= h-C_{B_*}\sqrt{n\log(2n)}/D,\qquad
     h_+= h-\frac{\log n}{2D}.
$$
Then for all sufficiently large $n$,
$$
                A(h_-)-O_{B_*}(n^{-B_*})
                \le \mathcal A_n(u)\le A(h_+).                      \tag{13}
$$
For the lower bound take $l=C_{B_*}\sqrt{n\log(2n)}$. Up to height $h_-+1/D$ one has $|P|\le C T e^{-l}$. Outside a set of area $O_{B_*}(n^{-B_*})$, every point up to height $h_-$ has a disk of radius $e^{-l/2}$ inside this enlarged level by ThinLevels (1). Cauchy gives $|H|\le C T e^{-l/2}<T$ there. For the upper bound use $|Z'(h_++i\theta)|\le C/h_+$ by Cauchy. On that level (6) gives
$$
           |H|\ge c_1 D h_+ e^{D h_+}\ge c_2 \sqrt n\,T .
$$
At higher levels $|H|$ increases along every ray by (7). This proves (13).

Now take $T=T_n$ as in (2). The lower bound $h A'(h)\gtrsim n^{-6}$ follows from [the real cusp estimate of #2920](https://sciencejournal.ai/swarm/files/fileset:0609f21176d28005b186cc2bef0c8d08dd22b07d4659b436b51be0c469dd7b2e). For $h/3\le t\le2h$ one has $A'(t)\asymp A'(h)$ by distortion of $Z$ on rays. Thus with $B_*=10$, (12)–(13) imply
$$
   c_3\frac{\log n}{n} h A'(h)
       \le A(h)-B_n
       \le C_3\sqrt{\frac{\log(2n)}{n}}\,h A'(h).                     \tag{14}
$$

Since $h_{n+1}/h_n\to1/2$, the change $A(h_n)-A(h_{n+1})$ is comparable to $h_n A'(h_n)$. This proves (2). Deleting the disks changes $J_{s_2}-J_{s_1}$ by at most $C D^{-.97}(T_1+T_2)$ for $T_j\le D^{2/3}$ by FourthTrace (14). All errors of that order are absorbed by (14).

### An algebraic decreasing sequence

The phase error in (12) permits ratios approaching one. For $n\ge4$ set
$$
   m_n=2^{\lfloor\sqrt n\rfloor},\qquad
   T'_n=T_n+T_n/m_n,\qquad
   C_n=\frac{m_n}{2}\left(J_{T'_n}-J_{T_n}\right).
$$
Both shifts are integers. All the conclusions of (2) and (14) hold also for $C_n$. Indeed $m_n D^{-c_*}$ and $1-m_n\log(1+1/m_n)=O(1/m_n)$ are smaller than any fixed inverse power of $n$, and the same holds after disk deletion. Each $C_n$ before deletion is a real algebraic number obtained from the squared root moduli of two integer polynomials. This gives no bound of power order in $D$ on $C_n-a$. The phase error is a separate, smaller error.

## 5. A test of holomorphic interpolation on the remaining roots

One might try to remove conjugation by interpolating the squared modulus at the few residual entries, then applying the usual trace of a polynomial. Exact interpolation is possible. The norm it needs is large even though its degree can be kept below $D/2$.

Use $T=T_n$, $m=\lfloor D^\delta/8\rfloor$ for large $n$, and the $2m$ targets
$$
                          T\omega,\quad 2T\omega,\qquad \omega^m=1.
$$
Delete the same disks as in (2) from all lists. Their remaining union contains at most $2m D^{1-\delta}\le D/4$ points. Therefore there exists a complex polynomial $p$ of degree at most $D/4$ agreeing with $|z|^2$ on that union. But **every** such polynomial of degree at most $D-2$ satisfies
$$
                  \boxed{\displaystyle
                    \log\|p\|_M\ge c_4 D^\delta\log D .}             \tag{15}
$$
Here the same polynomial must be used on all lists.

Let $\Lambda(p)$ be the phase average of the outer trace of $p$ minus the inner trace on these residual lists. By (2), uniformly in the phases, $\Lambda(|z|^2)\to2a\log 2>0$. For every polynomial of degree below $D-1$ the full difference is **exactly** zero by Newton's identities, since the polynomials differ only in their constant terms. Thus $\Lambda(p)$ is minus the corresponding averaged difference inside the deleted disks.

On any one disk the analytic root $\alpha(t)$ extends to $|t|\le D^{.77}$ by the same Rouché bounds in FourthTrace §5.1. Indeed the leading term on the circle there has size at least $2 n^{-3} D^{.788}$. On the disk $|P|\le3$, so $G\le C/D$. By the exterior maximum principle for $p/\Phi^{\deg p}$, where $\Phi=\Psi^{-1}$, we have $|p(\alpha(t))|\le C'\|p\|_M$ throughout this target disk.

In the expansion of $p(\alpha(t))$ at zero only positive multiples of $m$ can survive the averaged difference. Cauchy's estimates and summation over the disks give
$$
         |\Lambda(p)|\le C D\|p\|_M (2T/D^{.77})^m .
$$
This proves (15) by interpolation and the positive limit. The argument also works for approximation on the residual union with uniform error $o(D^{\delta-1})$, by the count on each list separately.

This test rules out an evaluation by uniformly controlled holomorphic interpolation of the indicated degree on those simultaneous lists. It imposes no analogous restriction on an identity using the full real structure of the roots or on an evaluation obtained only at the limit.


### Finite checks

For $n\ge 2$ the next Newton sum has
$[z^{D-1}]_{H-2s}-[z^{D-1}]_{H-s}=(D-1)s/D$.
Even the higher-degree holomorphic test $zP$ has a small opposite-target response,
$$
 [zP]_{H-s}-[zP]_{H+s}
    =2s[z^{-1}]\frac{(zP)'}{H}
    =2s[z^{-1}]\frac P H=-\frac{s}{2D}.
$$
Here $[z^{-1}]$ extracts a Laurent coefficient at infinity. Use the logarithmic derivative difference $2sH'/(H^2-s^2)$, discard the terms of order $H'/H^4$ and smaller after multiplication by $zP$, and integrate by parts. The recurrence gives
$P=z^D(1+D/(2z)+D(D-2)/(8z^2)+O(z^{-3}))$ at fixed $n$, yielding the last equality. The [companion checks](check_tilt_levels.py) verify these identities in rational arithmetic and enclose the signs of the fourth-moment correction in [FourthTrace §1](FourthTrace.md) for a few small levels.
