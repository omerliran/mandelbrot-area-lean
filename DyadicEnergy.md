# A uniform logarithmic lower bound from three consecutive returns

Informal mathematics, December 27, 2026. Use the notation of [ExteriorTrace](ExteriorTrace.md). For $w$ in the exterior disk let $s=1/w$, $c=\Psi(w)$ and put
$$
    H_w(v)=\log\frac{1-wv}{v(\Psi(1/v)-c)}
          =\sum_{m\ge1}h_m v^m,\qquad
             h_m=\frac{F_m(c)-w^m}{m}.                               \tag{1}
$$
The singularity at $v=s$ is removable, and the branch is zero at zero. In particular
$$
      \sum_{m\ge1}m|h_m|^2=Q(s,s)
        =\log\frac1{1-|s|^2}-\int_M\frac{dm(x)}{|c-x|^2},\qquad
                       dm=dA/\pi .
$$

**The result.** There are absolute $\eta>0$ and $C<\infty$ such that, simultaneously at every external angle,
$$
 \boxed{\quad Q(s,s)\ \ge\ \eta\log\frac1{1-|s|^2}-C.\quad}          \tag{2}
$$
The same logarithmic growth holds even in finite sections, including at the boundary. More precisely, if $D\ge2$ and $1\le |w|\le1+1/D$, then
$$
    \sum_{m=1}^D \frac{|F_m(c)-w^m|^2}{m}\ge \eta\log D-C .          \tag{3}
$$
For $|w|=1$ one can use **any** $c\in M$, even if $c$ is unrelated to the angle.

The reason is the exact identity $F_{2^j}(c)=P_j(c)$ for $j\ge1$, where $P_0(c)=c$ and $P_{j+1}=P_j^2+c$. A sufficiently small logarithmic average in (1) would simultaneously fix the size and phase of three derivatives $P_j',P_{j+1}',P_{j+2}'$. The recurrence then forces $c$ close to zero, where these derivatives stay bounded.

## 1. Finding a scale with small energy on each side

The coefficients satisfy $|h_m|\le C$ in all the cases of (3). Indeed for $c\in M$ the function $f(v)=1/(\Psi(1/v)-c)$ is normalized univalent on the disk and vanishes at zero. At $1/2\le |v|<1$, Koebe quarter on the disk of radius $1-|v|$ gives $|f'/f|\le4/(1-|v|)$ since its image omits zero. Thus for $|w|=1$, the logarithmic derivative of $(1-wv)f(v)/v$ is bounded by $C/(1-|v|)$ there. Cauchy's bound on the circle $1-1/(2m)$ proves the assertion. For $|w|>1$, $h_m$ is a bounded analytic function of $1/w$ for each fixed $m$. Its radial boundary values have the same bound, so the result follows by the Poisson formula. Boundedness for fixed $m$ uses cancellation at infinity in (1) and boundedness of $\Psi$ on a bounded exterior collar.

Suppose now that (3) fails, so along a sequence $D\to\infty$ the left side is $o(\log D)$. Put $J=\lfloor\log_2 D\rfloor$ and
$$
       e_\ell=\sum_{2^\ell\le m<2^{\ell+1}}m|h_m|^2
                      \quad(0\le \ell<J).
$$
Choose $J/4\le j\le J/2$ such that for **every** interval $I$ of indices in this range of definition containing $j$,
$$
                    \sum_{\ell\in I}e_\ell\le\epsilon |I|,
                      \qquad \epsilon=o(1).                          \tag{4}
$$
Indeed choose $\epsilon\downarrow0$ sufficiently slowly that $\sum e_\ell=o(\epsilon J)$. Among intervals violating the bound select disjoint ones greedily by decreasing length. Their total length is $o(J)$ and their triples cover all the violating intervals. This leaves a suitable $j$.

Set $N=2^j$, $r=1-1/N$, $\zeta=\bar w/|w|$ and $H_0=H_w(r\zeta)$. We claim
$$
 \begin{aligned}
   |H_0|&=o(\log N),\\
   \int_{-\pi}^{\pi}|H'_w(r\zeta e^{it})|^2 dt&=o(N),\\
   |H_w(r\zeta e^{it})-H_0|&\le\delta(1+\log(1+N|t|)),
                         \qquad |t|\le\pi,\quad\delta=o(1).
 \end{aligned}                                                       \tag{5}
$$
The tail $m\ge2^J$ is negligible even after differentiation, by $|h_m|\le C$ and $2^J/N\ge\sqrt{2^J}$. The first line follows by Cauchy–Schwarz using (4) on the whole index range. For the second line use Parseval and sum
$C 2^\ell e_\ell\exp(-2\cdot 2^\ell/N)$, with $e_\ell\le\epsilon(1+|\ell-j|)$. For the last line each block contributes at most
$$
           C\sqrt{e_\ell}\min(1,2^\ell|t|)\exp(-2^\ell/N).
$$
The blocks $\ell>j$ cost $O(\sqrt\epsilon)$. Group the blocks below or at $j$ by $d=j-\ell$. Up to $d=\lceil\log_2(1+N|t|)\rceil$ use Cauchy–Schwarz and (4), giving $O(\sqrt\epsilon(1+d))$ for their sum at this cutoff. The remaining geometric tail has the same bound.

## 2. Extracting the derivatives

Write $v=r\zeta e^{it}$, $U(t)=\exp(H_w(v)-H_0)$, and $L(t)=1+N|t|$. We have $r|w|\le1-1/(2N)$ for large $D$ and
$$
     |1-wv|\asymp L(t)/N,\quad |U(t)|\le 2 L(t)^\delta,\quad
      |U(t)-1|\le2\delta(1+\log L(t)) L(t)^\delta
$$
by (5). Consequently the periodic function
$$
                        V(t)=\frac{U(t)-1}{1-wv}
$$
satisfies $\int_{-\pi}^{\pi}|V'|dt=o(N)$. In the numerator derivative term use Cauchy–Schwarz with the second line of (5) and
$$
            \int_{-\pi}^{\pi} \frac{|U|^2}{|1-wv|^2}\,dt=O(N).
$$
For the other term integrate $C\delta N^2(1+\log L)L^{-2+\delta}$, obtaining $O(\delta N)$.

The generating functions in (1) give
$$
          \frac{\exp H_w(v)}{1-wv}
          =\frac1{v(\Psi(1/v)-c)}
          =\sum_{m\ge1}\frac{F'_m(c)}{m}v^{m-1}.
$$
Use integration by parts on the Fourier coefficients of $V$ at frequencies $m-1$ with $N\le m\le4N$. The factor $r^{1-m}$ remains bounded. Thus
$$
             \frac{F'_m(c)}{m}
                   =e^{H_0}\big(w^{m-1}+o(1)\big)                    \tag{6}
$$
uniformly throughout this band. In particular $|F'_N(c)|=N^{1+o(1)}$.

## 3. The contradiction

We recall why the dyadic identity is exact. At infinity $\Phi(c)=\Phi_c(c)$ with $\Phi_c$ the dynamical Böttcher coordinate, and for $j\ge1$
$$
      \Phi(c)^{2^j}=\Phi_c(P_j(c))=P_j(c)+O(c^{1-2^j}).
$$
For instance the relative error in replacing the first quantity by $P_j$ follows by summing the logarithms of $1+c/P_i(c)^2$ for $i\ge j$, with weights $2^{j-i-1}$. Thus the polynomial part is $P_j$.

The exact recurrence for its derivative gives
$$
 \begin{aligned}
       P_j(c)&=\frac{P'_{j+1}(c)-1}{2P'_j(c)}=w^N+o(1),\\
       P_{j+1}(c)&=\frac{P'_{j+2}(c)-1}{2P'_{j+1}(c)}=w^{2N}+o(1)
 \end{aligned}
$$
by (6), since $1\le |w|^N\le(1+1/D)^N=1+o(1)$. It follows that $c=P_{j+1}(c)-P_j(c)^2=o(1)$. But when $|c|\le1/8$ the orbit stays in $|P_i|\le1/4$, so $|P'_i|\le2$ for all $i$. This contradicts (6) and proves (3). Taking $D=\lfloor1/(|w|-1)\rfloor$ for $|w|$ close to one proves (2).
