# A weak inverse-square estimate for the critical orbit

Informal proof for review, 29 December 2026. This extends [OrbitMinimum](OrbitMinimum.md) to the weak endpoint and gives a polynomial bound for the absolute weights in [LinearPhase](LinearPhase.md). The proof uses the local derivative estimate from [Cubic](Cubic.md), including its version with lower bounds on multipliers. The new argument has not been verified in Lean.

Let $f_c(z)=z^2+c$, $z_i=f_c^i(0)$ and
$$
 y_i=|z_i|,\quad S_j=\min_{1\le i\le j}y_i,\quad
 D_j=\prod_{l=1}^j 2z_l,\quad D_0=1,\quad a_i=|D_{i-1}|.
$$
Use normalized planar area $dm=dA_{\rm plane}/\pi$. With absolute constants, for $v\ge0$, $n\ge1$ and $r>0$ we prove
$$
 \boxed{\displaystyle
 m\{|c|\le2:\ \exists i\ge1,\quad
               y_i<e^{-v}(2i)^{-B}\}\le C e^{-2v},}               \tag{1}
$$
$$
 \boxed{\displaystyle
 m\{|c|\le2:\ S_n<r\}\le C(2n)^C r^2.}                            \tag{2}
$$
This exponent is sharp already for $i=1$. The ordinary second moment of the reciprocal is infinite.

At a center $b$ of exact period $n$, write $D=D_{n-1}(b)$, $A=z_n'(b)$ for the parameter derivative, and $s_b=1/(2|DA|)$. A consequence is
$$
 \boxed{\displaystyle
       \sum_{b:n} (|A|^{-2}+s_b+|D|^{-2})\le C(2n)^C .}           \tag{3}
$$
The proof also gives [a stronger selection by derivative size](DerivativeBands.md) in the first multiplier sum.

**Idea.** Work on one unit interval of $-\log S_n$ at a time. The jumps of this quantity are paid for by area in the images of inverse maps of ratios of orbit points. At exponent two the weight of a jump can exactly cancel its area cost. Summing over all possible sizes would cost too much. We use a harmonic function on each inverse disk to limit this count unless both the jump and the derivative are large. In that case an extra return or an enlarged disk at the next jump supplies an additional saving. The time ratios between consecutive selected bands control the losses, so they multiply to at most a polynomial.

## 1. Selecting the jumps and the ordinary inverse disks

It suffices to prove (2) for $r\le1$. On $|c|<1/8$ the invariant disk of radius $2|c|$ gives $y_j\ge |c|/2$ for all positive times. On $1/8\le|c|\le2$ omit the finite zero sets of the $z_j$ through $n$ and consider
$$
 d\le F_P<d+1,\quad d\ge0,\qquad
 P=\lceil\log_2 n\rceil,\quad F_p=-\log S_{\min(2^p,n)} .
$$
Call a parameter in this set an original point, in contrast to a running point on a continued inverse. Our aim on this set is to bound the integral of $e^{2F_P}$ by $C(2n)^C$, uniformly in $d$.

Use the following quantities for $0\le p\le P$, with $\Delta_p$ defined only when $p<P$,
$$
 E_p^*=F_p-128p\log2,\quad M_p^*=\max_{0\le l\le p}E_l^*,\quad
 K_p=\exp(M_p^*-E_p^*),\quad \Delta_p=E_{p+1}^*-M_p^*.
$$
Select $p$ if $\Delta_p\ge d_*$ for a sufficiently large absolute constant. Then
$$
              e^{2F_P}\le C^{P+1}
                      \prod_{p\ \mathrm{selected}}e^{2\Delta_p}
$$
by summing the increases of $M_p^*$ and using $|c|\ge1/8$. If the list is empty this suffices. At each selected band $p$ put $m=2^p$ and take the first $g$ attaining $S_{\min(2m,n)}$. Then $m<g\le 2m$ and
$$
 S_m/y_g=2^{128} e^{\Delta_p}K_p,\qquad
 S_{2^{-b}m}/S_m\ge 2^{128b}/K_p\quad(0\le b\le p).
$$
If $g$ is the **last selected endpoint**, then
$$
           d-C\log(2n)\le\log(1/y_g)\le d+1.
$$
Indeed the subsequent increases of $M_p^*$ and the remaining slope total $O(P+1)$. There is no requirement that $g=n$.

At every **earlier** selected endpoint $t$ we have $|D_t|\ge c_0>0$ at the original point. Apply the multiplier bound and (8) of [OrbitMinimum §2](OrbitMinimum.md#2-a-multiplier-bound-and-a-sum-over-visits) with the last small endpoint $g$ as horizon. Use the band start $m$ of $t$ in the local estimate since $y_i\ge16y_t$ for $i<m$ and $t\le2m$. The multiplier proof at $g$ needs just its smallness relative to $S_{2^{p_{\rm last}}}$ and boundedness through $g$.

### The ordinary chart

Use [OrbitMinimum §§1–6](OrbitMinimum.md#1-selecting-the-return-and-its-scale), with the following change to the scale. Choose the longest list in (4) there, ending at $g$. For its index $q$, choose $h\le 2^{-q}m$ attaining $\sigma=S_{2^{-q}m}$. Put $U=z_g/z_h$. Let $X$ be the smallest dyadic number at least
$$
                  X_0\max(K_p^{1/64},2^{2q}).
$$
Then
$$
 \frac{\sigma}{y_g}\ge e^{\Delta_p}\max(K_p,2^{128q}),\qquad
 \log(\sigma/y_g)\ge\Delta_p+64\log X-64\log(2X_0).
$$
Choose $X_0$ sufficiently large and then $d_*\ge64\log(2X_0)+20$. This gives all the scale requirements of that proof. In particular $K_p\le X^{64}$ gives the early-time bound in (6) there, $q=O(\log X)$, and the starting ratio is at most $X^{-64}$. The inverse and overlap arguments need no upper bound on $\sigma/y_g$ and allow a last band truncated at $n$.

Thus through the original point we obtain a holomorphic right inverse on $|U|<R=X^{-16}$ taking zero to an exact center of period $g$. All earlier marks are nonzero on this disk. The log-ratio estimates (20)–(21) there hold. For fixed $p,q,X$ choose one representative per resulting center. The full images $\Omega$ over $|U|<R/16$ have multiplicity at most $C2^q$ in this group by §6 there. On passing to the representative the original point is still in the image and the denominator modulus changes by a factor at most four. The integer height $s=\lfloor-\log|U|\rfloor$ of this point in the representative satisfies
$$
             s\ge64\log X+10,\qquad
             e^{2\Delta_p}\le C X^{-128} e^{2s}.
$$
We keep only heights actually realized by original points with the specified data. Later we will use these conventions with different normalizations of $U$.

## 2. Time ratios between successive jumps

Fix a list of selected bands $p$. Write $p^-$ and $p^+$ for the preceding and following selected bands, taking $p^-=-1$ at the start. Put
$$
 G_p=2^{p^+-p}\quad\text{or }1\text{ for the last band},\qquad
 H_p=H_*+G_p+128(p-p^-).
$$
Since the running maximum has just been achieved at $p^-+1$ and $F$ is nondecreasing, $K_p\le 2^{128(p-p^-)}$. Hence
$$
         \log K_p\le H_p,\qquad
         \prod_p (1+H_p)^C\le e^{C'P},\quad P=\lceil\log_2 n\rceil. \tag{4}
$$
The product bound follows by summing the successive gaps, for fixed $H_*$.

At the last selected band always put $A_p^*=H_p^{16}$ and call the band ordinary. At any other selected band $p$ with endpoint $t$, put
$$
       Z_p=\min(\Delta_p,\log^+|D_t|).
$$
When $Z_p<H_p^{16}$ call this band ordinary and put $A_p^*=H_p^{16}$. Otherwise call it large, and record the dyadic integer $k=k_p$ with $k\le Z_p<2k$. Put $A_p^*=k$ and $L=k^{1/4}$. In particular $k\ge H_p^{16}/2$. Thus for each selected band except the last
$$
                    \Delta_p\le 2A_p^*
              \quad\text{or}\quad \log^+|D_t|\le2A_p^*.            \tag{5}
$$
A large band will pay an extra factor $\exp(-c k^{1/4})$ in the area estimate. Its large range of labels will therefore cost only a bounded amount on summation.

Choose the constants for the ordinary adaptive charts, including $X_0$ and $d_*$, as in §1. Constants below may depend on these fixed constants. Later we take a large absolute $C_1$ in the inverse scale (10), then $H_*$ sufficiently large depending on all previous constants. Thus $L$ dominates any required fixed multiple of $H_p+\log k$ and $k$ dominates any required fixed multiple of $L+H_p$. We only use $e^{C G_p}$ losses with a fixed $C$ in the geometric estimates. We measure the gain on a logarithmic scale $L$.

## 3. Where to use the gain

Consider a large band $p$ and its successor $p'=p^+$. Abbreviate
$$
 m=2^p,\quad M=2^{p'}=Gm,\quad G=G_p,\quad H=H_p,
$$
and denote the two selected endpoints by $t,g$. Put $Y=y_t=S_{2m}$, $B=S_M$ and $S=S_m$. At the original point we have
$$
 \begin{gathered}
       B\le Y\le G^{B_0}B,\qquad S/Y\ge e^k,\qquad |D_t|\ge e^k,\\
       S_{2^{-b}m}/S\ge 2^{128b}/K_p\quad(0\le b\le p),\qquad
       y_g\le B/128 .                                               \tag{6}
 \end{gathered}
$$
For the first comparison, between $p+1$ and $p'$ each increase of $M_l^*$ is at most $d_*$, and $M_{p+1}^*=E_{p+1}^*$. Add the slope over this interval to obtain $F_{p'}-F_{p+1}\le(d_*+128\log 2)(p'-p)$. This gives a fixed $B_0$ depending just on $d_*$. Also $\log K_{p'}\le128\log G$.

If some $m<i<t$ has $y_i\le e^{-L}S$, insert an extra endpoint $i$ in band $p$ before $t$. Otherwise if some $M<i<g$ has $y_i\le e^{-L}B$, insert one before $g$ in band $p'$. The extra endpoint need not be an absolute minimum. Its chart is treated in §9. If neither is possible, use the enlarged chart constructed below at the endpoint $g$ of band $p'$. Thus each large band requests a gain at itself or at its successor. At any one band there are at most two requests. When there are two keep just the one with larger $L$. The sum of the retained $L$ is at least half the sum of the requested $L$. The chart construction only uses properties of the original parameter and does not require any particular chart to have been retained at a neighboring band.

In §§4–8 assume neither insertion was possible. In addition to (6) we have
$$
 y_i>e^{-L} S\quad (i<t),\qquad y_i\ge e^{-L}B\quad(i<g).            \tag{7}
$$
All positive-time indices are understood. At the original parameter $B=S_M$, and below we keep a fixed index $h\le M$ attaining it. Thus $B=y_h$ becomes a moving scale during continuation.

## 4. A comparison necessary for continuation

At this original parameter,
$$
                \log(S/Y)\le L+C\,2^{2G+2}\log|D_t| .              \tag{8}
$$
To see this put $r_t=\min_{1\le i<t}y_i\ge e^{-L}S$ and $a=a_t$. We have $Y\ll r_t$. The inverse of $f^{t-1}$ through $c$ exists on $B(z_t,r_t/2)$ by the list of critical values. It gives the simultaneous inverses through the earlier marks, all omitting zero except the identity at time $t$. By quarter and distortion, if $a|w|^2\le c_0 r_t$ for a sufficiently small absolute $c_0$, then
$$
 \tfrac12 a|w|^2\le |f^t(w)-z_t|\le 2a|w|^2,\qquad
                   |f^i(w)|\ge y_i/2\quad(1\le i<t).
$$
Indeed the first input after $w$ is $c+w^2$, in the image of the inverse through $c$ on a fixed small fraction of the target disk. The other inverses omit zero and their relative variations are bounded by quarter and growth.

If $r_t/Y$ exceeded $\exp(C\,2^{2G+2}\log|D_t|)$, apply these estimates starting with $w=z_t$. At successive multiples $j t$ the ratios $u_j=|z_{jt}|/Y$ satisfy $u_1=1$ and
$$
         (|D_t|/4)u_j^2-1\le u_{j+1}\le 1+|D_t|u_j^2 .
$$
They are increasing and $\log u_j\le 2^j\log(2|D_t|)$ by induction. The assumed size of $r_t/Y$ keeps the smallness condition valid through $2G$ further blocks. All other phases have modulus at least $r_t/2$. This contradicts $t<g\le 2M\le2Gt$ and $y_g<Y$. This proves (8).

At the original point there is also a separate inverse chart at time $t$ for $U_t=z_t/z_{h_0}$, where $h_0\le m$ attains $S$. Use the single first block $q=0$ of OrbitMinimum §§1–5 with $X_t$ dyadic comparable to $X_0 K_p^{1/64}$. Maximality of $q$ is not needed for an individual inverse. Its starting ratio is sufficiently small by (6), and the remaining power threshold follows from (6) as in §1. On its larger disk the function
$$
               B_t=\log(C X_t^3 |z_{h_0}D_{t-1}|)
$$
is positive harmonic by OrbitMinimum (11). In particular on any continuation from the original point for which $|\log|U_t|-\log|U_t(c_{\rm orig})||\le \varepsilon(1+\log(S/Y))$ with small $\varepsilon$, $|U_t|\le e^{-k/2}$ and the continuation still lies on this earlier inverse by the identity theorem. Here and below $S,Y$ in the reference value $\log(S/Y)$ mean the original values. Harnack then changes $B_t$ by at most $C e^{-k/2}X_t^{16}B_t(c_{\rm orig})$. The initial value is bounded by $C(\log|D_t|+\log(S/Y)+H)$. Consequently if $\varepsilon\le e^{-C_2 H}$ with a sufficiently large absolute $C_2$, (8) gives, with room to spare,
$$
                         \log |D_t|\ge 3k/4                       \tag{9}
$$
throughout that continuation. The purpose of (8) is that the available log-ratio control is initially relative. An unchecked bound on $\log(S/Y)$ would not justify persistence of this derivative.

## 5. Definition of the enlarged chart

Put $\ell_b=2^{-b}m$ and $R_b=e^L2^{64b} B$ for $0\le b\le p$. Choose a small absolute $\delta>0$ and $\lambda_q=2-1/(q+1)$ as in OrbitMinimum. Choose the largest $0\le q\le p$ for which
$$
 \begin{gathered}
   M<J_0<\cdots<J_q=g,\qquad J_b-J_{b-1}\le\ell_b\quad(1\le b\le q),\\
       y_{J_b}\le \delta\lambda_q R_b/(1+b)^2\qquad(0\le b<q).
 \end{gathered}
$$
The length-zero list always works. The factor $2^{64b}$ lies below the available $2^{128b}$ scale growth in (6). It ultimately pays the multiplicity of the lists. With $\chi=e^L2^{64q}$ use
$$
 \sigma=R_q=\chi|z_h|,\qquad U=\frac{z_g}{\chi z_h},\qquad
 X=e^{C_1 H} k^{C_1}2^q,\qquad R=X^{-16}.                          \tag{10}
$$
Rounding $X$ up to a dyadic number is harmless. At the original point $|U|\le e^{-L}2^{-64q}/128\ll R$. We claim a right inverse on $|U|<R$, omitting every earlier zero, with the log-ratio threshold and derivative bounds of OrbitMinimum (20)–(21) with $C(G+q+1)$ in place of $C(q+1)$.

Use the following running assumptions on a lift. All earlier marks are nonzero, $|U|\le2R$, $B=|z_h|\le2 S_M$ and
$$
 \begin{aligned}
  y_i/B&\ge e^{-2L} &&(1\le i<g),\\
  y_i/B&\ge e^{k/2}\max\{1,(m/(2i))^{96}\} &&(1\le i\le m),\\
  y_i/B&\ge e^{k/2} &&(m<i<t),\\
  Y/B&\le 2G^{2B_0},\quad |D_t|\ge e^{k/2},\qquad Y=y_t,\\
  y_{J_b}&\le 4\delta R_b/(1+b)^2 &&(0\le b<q).
 \end{aligned}                                                      \tag{11}
$$
They hold initially with slack by (6)–(7). They imply $S_{\ell_b}\ge e^{k/2}2^{96(b-1)}B$ and also $S_{\ell_b}\ge e^{k/2}B$, so $R_b\ll S_{\ell_b}$ uniformly. In particular $y_g<y_1$, which forces all marks through $g$ to have modulus at most two. The endpoint $J_q$ has the same smallness as the listed marks by $2R=2X^{-16}\ll\delta/(1+q)^2$.

## 6. Dynamic estimates at a running parameter

Write
$$
           \rho_j=\min_{1\le i<j} y_i a_j/a_i.
$$
We first estimate this scale by shrinking round disks during the inverse construction. All estimates in this section assume (11).

Suppose $t<j\le g$, $y_j\le e^{2L}B$, and we have the local derivative bound $|D_l|\ge e^{-C G}$ whenever $l<j$ and $y_l\le2e^{2L}B$. Then
$$
                 \rho_j\ge B e^{-12 L},\qquad
                 a_j\ge e^{k/3}/B.                               \tag{12}
$$
Indeed the indicated earlier times $l$ all exceed $m$. Within any block of $m$ consecutive times, successive such $l,l'$ satisfy $a_{l'}/a_l\ge S_m/(8y_l)\ge 2$. This follows from the inverse through $z_l$ on $B(z_{l'},S_m/2)$, by the omitted critical values through the lag and quarter. There are at most $2G+1$ blocks. Thus
$$
       \sum_{l<j:\ y_l\le 2e^{2L}B} a_l^{-1/2}
                         \lesssim (G+1)e^{L+C G}B^{1/2}.           \tag{13}
$$

Start with the disk of radius $r_0=B e^{-11 L}$ about $z_j$ and descend by square roots. At a possible obstruction from $z_l$, $l<j$, the existing inverse of $f^{l-1}$ through $z_{j-l+1}$ hits $c$ over $z_l$. If the current target radius is $r'$ and $v=(z_l-z_j)/r'$, Koebe growth after moving $v$ to zero gives
$$
                    y_{j-l}^2\le\frac{2r'}{a_l(1-|v|)^2}.
$$
Thus shrinking the radius by a relative fraction $2\sqrt{r_0/a_l}/y_{j-l}$ suffices to remove the obstruction. This bound uses the derivative $1/a_l$ of the inverse at $z_l$. All candidate times are in (13) and $y_{j-l}\ge B e^{-2L}$, so the sum of relative fractions is at most $C(G+1)e^{-5.5L+3L+CG}<1/2$. Every partial run has this same bound. We obtain simultaneous inverses on the half disk. Quarter and omission of zero give $\rho_j\ge r_0/8$. Since $\rho_j\le Y a_j/a_t$ and $a_t=|D_t|/(2Y)$, (11) proves the second claim in (12). The conclusion $a_t\ge e^{k/3}/B$ itself follows directly from (11).

**The multiplier hypothesis.** All fixed points of $f^i$, $1\le i<g$, have multiplier modulus at least $\theta^i$ with $\theta=e^{-C_3/t}$ and $C_3$ absolute. Only attracting orbits require checking. For an attracting period $l<t$, apply the single-block argument of OrbitMinimum §2 with the small mark $z_t$ and band start $m$, using $Y/S_m\ll1$. This gives $|\lambda|\ge e^{-C l/t}$ for its multiplier. For $t\le l<g$, it is enough to exclude $|\lambda|<1/4$.

To see this, the immediate basin chart $\phi_0$ of OrbitMinimum §2 has the critical point at a coordinate $\zeta$ of modulus $\le1/4$, and $P$ is the normalized degree-two return. At phase one, $c$ has coordinate $P(\zeta)$ with $|P(\zeta)|=|\zeta|^2$. The derivative of the return at $c$ is bounded absolutely by Schwarz–Pick for $P$ and Koebe distortion for the phase-one chart, since both this input and its image have modulus at most $1/16$. Thus $|D_l|\le C$, which excludes $l=t$. If $l>t$, the basin component of phase zero omits $z_t$. Quarter at the critical point in this chart and distortion on the fixed inner disk then give $y_l\le C Y$. This is at most $e^{2L} B$.

There is no shorter attracting orbit since the only finite critical point is attracted to this one. Thus the local cubic bound through $l-1$ applies with first-visit clock $m$ at each earlier mark of modulus $\le2 e^{2L}B$, since the first $m$ marks are much larger by (11). It gives $|D_i|\ge c(m/i)^3\ge e^{-CG}$ at those times. Consequently (12) applies at $j=l$, before assuming the desired multiplier assertion. It gives $|D_l|=2 y_l a_l\ge2e^{k/3-2L}$, a contradiction. This proves the multiplier hypothesis without circularity.

By the adjusted local cubic estimate used in OrbitMinimum (8) (Lean theorem $\mathtt{OrbitPower.rate\_return}$), the following holds throughout the lift,
$$
 |D_i|^{-1}\le C e^{C G}(i/u)^3
 \quad(1\le u\le i<g,\ y_l\ge16y_i\ \text{for }1\le l<u).         \tag{14}
$$
Indeed $\theta^{-i}\le e^{2C_3G}$. In particular all $j<g$ with $y_j\le e^{2L} B$ have $j\ge t$ by (11), and
$$
                            a_j\ge e^{k/3}/B                       \tag{15}
$$
by (12) or the estimate at $t$ itself.

Let $r=\min_{i<g} y_i\le B$. We need the analogues of OrbitMinimum (10),
$$
         \sum_{i<g}(r/y_i)^2 |D_i|^{-1}\le e^{C G},\qquad
                     |D_i|^{-1}\le e^{C G}\quad(y_i=r).           \tag{16}
$$
In a dyadic shell $D r\le y_i<2D r$, take the first $u$ with $y_u<128D r$. From the early-time lower estimate in (11) we have $g/u\le C G D^{1/96}$, also true if $u>m$. Equation (14) applies throughout this shell. Consecutive shell visits in any block of $u$ times at least quadruple $|D_i|$, by the inverse radius $64D r$ as in OrbitMinimum §2. The geometric sums over at most $1+g/u$ blocks, multiplied by $D^{-2}$, give a summable series uniformly up to $e^{CG}$. This proves (16).

**The common inverse at the enlarged scale.** For the first block ending at $J_0$, start at radius $4R_0$ about $z_{J_0}$, where here $R_0=e^L B$. Every candidate obstruction $z_l$ has $y_l\le e^{2L} B$, so (15) and the same blocks of length $m$ give
$$
       \sum_{l<J_0:\ y_l\le e^{2L}B} a_l^{-1/2}
                           \lesssim (G+1)e^{-k/6}B^{1/2}.
$$
The round-disk losses used above sum to at most $C(G+1)e^{L/2+2L-k/6}<1/2$. Thus the whole simultaneous inverse is defined on radius $2R_0$. In the subsequent blocks the lag to $J_b$ is at most $\ell_b$, and $S_{\ell_b}\gg R_b$. The simultaneous inverse on radius $R_b/2$ is immediate by omission of critical values. For the spatial derivatives this gives, with $W_i=\sigma a_i/a_g$,
$$
 W_i\lesssim y_i\ (i<g),\qquad
 W_{J_b}/R_b\le 2\cdot 2^{-(q-b)},\qquad
 W_1\lesssim e^{CG} r^2.                                          \tag{17}
$$
For clarity, in each block ending at $J_b$ one has $a_i/y_i\le8 a_{J_b}/R_b$ for the earlier indices in that block. In particular at $J_{b-1}$,
$$
      a_{J_{b-1}}/R_{b-1}\le32\delta\,a_{J_b}/R_b .
$$
Compose these inequalities and take the index of the minimum in (16) for the final estimate. The same argument with growth shows that the inverse to $J_{b-1}$ takes radius $\alpha R_b$ inside radius $64\delta\alpha R_{b-1}$ for sufficiently small absolute $\alpha$. This gives the simultaneous univalent maps of OrbitMinimum (13) on a fixed fraction of $\sigma$, with all constants absolute.

**Overlap of the intermediate images.** Partition the first block into at most $2G+1$ consecutive pieces of length at most $m$, keeping each later block intact. As in OrbitMinimum §3, in $|w|<\tau_*=X^{-8}$ remove the set where the image at a block endpoint $J_b$ also meets the image at a possible earlier time $v<J_b$ with $J_b-v\le\ell_b$. This removes all overlaps within each piece. Indeed an overlap at indices $i<j$ in the piece gives one at $v=J_b-(j-i)$ and $J_b$ after applying $f^{J_b-j}$. For $b=0$ the candidates satisfy $v\ge J_0-m\ge1$, and the same endpoint $J_0$ works for every first-block piece. The bound on removed area needs no factor $G$. In detail, such a $v$ has
$$
            y_v\le C R_b\left(\frac{\delta}{(1+b)^2}
                                      +\tau_* W_{J_b}/R_b\right)
                         = C R_b d_b
$$
by (17) and the motion estimates of the simultaneous inverses. Successive candidates and the endpoint have gaps at most $\ell_b$. The inverse estimate at radius $R_b/2$ gives a derivative gain $\ge1/(8C d_b)\ge2$, hence $\sum_v (W_v/W_{J_b})^2\lesssim d_b^2$. This costs $O(\tau_*^2 d_b^2)$ in area by distortion at the endpoint, independent of the number of ways to get the same $v$. Summing and using (17) gives $O(\tau_*^2(\delta^2+\tau_*^2))$. The multiplicity on the remainder is at most $2G+1+q$.

## 7. The enlarged parameter inverse and overlap

We adapt [OrbitMinimum §§4–5](OrbitMinimum.md#4-opposite-branches-and-the-dual-estimate). In the notation there $e_i$ are the basis vectors, $\mathcal L$ is the matrix of the orbit recurrence in the dual variables and $\mathcal P$ is the sum of the area norm of the pole field on the disk of radius four and the weighted coefficient norm with weights $W_i$. Its terminal column stays
$$
                 \mathcal L e_g=x(e_{h+1}-e_1)/(2z_h^2),
                   \qquad x=z_g.
$$
The right side of the transposed derivative system is now $\chi z_h e_g$. This is the correct system since the final condition is $V_g-(x/z_h)V_h=\chi z_h$, equivalent to differentiating $U=x/(\chi z_h)$. The absolute scale in the dual estimate is $\sigma=\chi y_h$.

In the row sum (16) of OrbitMinimum the term involving $x/z_h$ is bounded by
$$
             |a_h/a_g|\, |x|/y_h=(W_h/y_h)|x|/\sigma\lesssim |U|.
$$
The pole correction in (17) is bounded by
$$
      C|U|(1+|\log(|x|/y_h)|)
            \le C'X^{-16}(1+L+q+\log X)
$$
using (14) there and $\chi=e^L2^{64q}$. The bound extends to $x=0$. The initial pole argument costs $O(\tau_* e^{CG})$ from (16)–(17), in addition to the usual small shift and Koebe errors. These are small since $C_1$ is large, and all images used are in the same bounded disk as in OrbitMinimum. Indeed $\sigma=R_q\ll S_{\ell_q}\le2$ by (11), even for large $\chi$. The two-sign estimate (19) after the preceding deletion gives
$$
        \sigma |v_g|\le C(G+q+1)X^8\mathcal P((I-\mathcal L)v).
$$
Indeed the correction in the pole norm multiplied by $G+q+1$ is $o(\tau_*)$. Applying the same dual tests for ratios as there, using $W_{i+1}\lesssim y_i^2$ and $W_1\le C X^3 r^2$, gives
$$
 \left|\frac{d}{du}\log(z_i/z_j)\right|
    \lesssim (G+q+1)X^{11}(1+|\log(y_i/y_j)|),\qquad i,j<g .      \tag{18}
$$
The derivative of the parameter itself is bounded by $C(G+q+1)X^8$ from the test $e_1$. Thus any earlier log ratio threshold $L_1$ moves in the unfavorable direction by at most
$$
                    C(G+q+1)X^{-5}(1+|L_1|)                      \tag{19}
$$
on a lifted segment, as in OrbitMinimum (21).

These bounds continue all of (11) with strict room. Indeed compare $z_h$ to each mark through $M$, compare the earlier marks and $z_t$ to $z_h$ at their stated thresholds, and compare the listed marks $J_b$ to $z_h$ at thresholds of magnitude $O(1+|\log\delta|+L+b+\log(1+b))$. For $i\le m$ the initial lower bound for $y_i/B$ follows from $S/Y\ge e^k$, $Y\ge B$, and the lower bound with power 128 and denominator $K_p$ evaluated at the next dyadic time at least $i$. Its log is at least $k-H+128\log^+(m/(2i))$. For $m<i<t$ the starting lower bound is $k-L$ on the log scale. The errors in (19) leave both stated margins. Finally take the ratio $z_t/z_{h_0}$ and use (8)–(9). Choosing $C_1$ sufficiently large gives exactly the relative error needed there, so the derivative $|D_t|$ too has strict slack. This last step uses the earlier inverse at $t$ independently of how the gain requests were assigned.

There is no earlier zero lost at a finite limit. Indeed $\sigma\ge B\ge r$, $a_g\le4^{g-1}$, and $r 4^{-g}\le W_1\le C e^{CG}r^2$ by (17). The parameter derivative gives limits along segments, the local inverse still exists, and continuation gives a holomorphic right inverse through the original parameter over the whole disk of (10), as in OrbitMinimum §5.

For fixed bands, $k,q$ and the scale (10), take one representative per resulting center. The full images over $|U|<R/16$ have multiplicity at most $C G 2^q$. Here are the details. The same-period argument of OrbitMinimum §6 works since $B$ is within a factor two of $S_M$ throughout and $\chi$ is common in the group. Thus at an original parameter the representative choice changes the denominator modulus by a factor at most four. If representatives of periods $j<j'$ with $j'-j\le\ell_q/2$ meet, then $q<p$. Transfer the earlier list to the later original point via the contact. For each listed mark compare with **each** mark of time at most $M$, starting at the threshold $\delta\lambda_q e^L2^{64b}/(1+b)^2$ in modulus. Two applications of (19) cost less than $\log(\lambda_{q+1}/\lambda_q)$ in the log, since $(G+q+1)X^{-5}(1+L+q+|\log\delta|)=o((q+1)^{-2})$. At the contact $y_j/S_M\le\chi R/8$. Transferring this last inequality with the weaker starting threshold $\delta\chi/(2(1+q)^2)$ allows the extra mark $j$ in the list for $j'$, contradicting maximality. Hence distinct periods at a common point are separated by more than $\ell_q/2$. They lie in an interval of length $M=Gm$, proving the overlap bound.

## 8. How many heights must be paid for?

Use the representative inverse in the coordinate $v=16U/R$. Its full image $\Omega$ is over the unit disk in $v$ and it extends over radius 16. Koebe distortion shows that the area of the restriction $|U|\le e^{-s}$ is at most
$$
                   C X^{32}e^{-2s}m(\Omega).
$$
A bounded additive decrease of $s$ costs a constant. We multiply this area fraction by the jump weight $e^{2\Delta_p}$, using bounds valid for every witness of the height. We sum over heights for each representative, then multiply by the group overlap and sum the groups. We explain how to compose these costs in §9.

### Ordinary charts at a nonfinal jump

Suppose the endpoint at $p$ uses the ordinary chart of §1. It can belong to a large band. Write $t$ for its time. If $\Delta_p\le2A_p^*$, the sum
$$
 \sum_{s\ge64\log X+10}
         C X^{32} e^{-2s}
              \min(e^{4A_p^*},C X^{-128}e^{2s})
             \le C'X^{-96}(1+\log X+A_p^*)
$$
suffices, by splitting at $s=64\log X+2A_p^*$.

For witnesses on the other side of (5), $-C\le\log|D_t|\le2A_p^*$ by §1. On the whole representative disk the function
$$
              V=\log(C X^3|z_h D_{t-1}|)
$$
is harmonic and positive for a sufficiently large absolute $C$. All factors are nonzero and [OrbitMinimum (11)](OrbitMinimum.md#3-a-common-inverse-disk-and-an-overlap-bound) gives $|z_h|/|D_{t-1}|\le C'X^3 |z_h|^2$. At a witness
$$
                V=s+3\log X+\log|D_t|+O(1).
$$
Harnack bounds its difference from the value at the chart center by $C X^{16}e^{-s}V$. This is bounded absolutely when $s\ge16\log X+\log(1+A_p^*)+C$, since also $s\ge64\log X+10$. Thus only $O(1+A_p^*+\log X)$ heights are possible, counting smaller integers directly. For each, the weighted area fraction is at most $C X^{-96}$. In both cases sum with overlap $C2^q$ over all $q$ and all dyadic $X$ using $2^q\le X^{1/2}$. This costs at most $C(1+A_p^*)$.

### Enlarged charts at a nonfinal jump

Now consider a retained enlarged chart at band $p'$ coming from $p$, in the notation of §§3–7. Its height $s=\lfloor-\log|U|\rfloor$ at the representative obeys
$$
 \begin{gathered}
        s\ge L+64 q\log 2-O(1)\ge64\log X+10,\\
        e^{2\Delta_{p'}}\le C e^{2s}e^{-2L}2^{-128q}.
 \end{gathered}                                                      \tag{20}
$$
These follow from $y_g\le B/128$ and the initial ratio $B/y_g=e^{\Delta_{p'}} K_{p'}2^{128}$, allowing the factor four for representatives. The number of heights at a given representative is at most
$$
                         C(1+A_{p'}^*+\log X+H).
$$
Indeed a short rise $\Delta_{p'}\le2A_{p'}^*$ gives an interval of this length in (20), because $\log K_{p'}\le128\log G$. For the other side of (5) use the positive harmonic function $\log(C X^3|\chi z_h D_{g-1}|)$ on the larger disk. Positivity follows from (17) since $r\le B\le\sigma$, with $X^3$ absorbing $e^{CG}$. Its value at the original witness is $s+3\log X+\log|D_g|+O(1)$ exactly as above. Thus the identical Harnack count works.

Multiplying (20) by the Koebe area factor $C X^{32}e^{-2s}$, the number of heights, and the overlap in §7, and summing over $q\ge0$, gives at most
$$
 C(1+A_{p'}^*)e^{-2L} e^{C H} k^{C}
                \sum_{q\ge0} (1+q)2^{(32+1-128)q}
             \ \le\ C(1+A_{p'}^*) e^{-L}.                        \tag{21}
$$
All constants in the exponent and powers are fixed before $H_*$ is increased. This is the gain for a retained enlarged chart. Only actual labels realized by the original parameters are used, even when their restrictions are enlarged to estimate area.


### The last selected jump

At this jump there is no derivative restriction at the witness. For either kind of representative, put $U=z_g/(\chi z_h)$, with $\chi=1$ in an ordinary chart. The function $\log(3/|z_h|)$ is positive harmonic on $|U|<R$. Its value at the center is at most $C n$. Indeed the center has exact period $g\le n$, so $|z_h|\ge c g^{-3}4^{-g}$ there by the cubic estimate. Thus for $s\ge16\log X+\log(2n)+C$, Harnack gives
$$
             s=\log(\chi |z_h(\text{chart center})|)
                         +\log(1/y_g)+O(1).
$$
By §1 this gives only $O(\log(2n))$ such heights per representative, or $O(\log(2n)+\log X)$ in total. Use the ordinary weight bound of §1 or (20). The same group sums therefore work with one extra factor $C\log(2n)$ for the entire path. An incoming gain from (21) is retained.

## 9. Inserting an endpoint and multiplying the estimates

For an inserted endpoint $i$ at band $b=p$ or $p'$, write $u=2^b$. Then $u<i\le2u$ and $y_i\le e^{-L}S_u$. Use the same adaptive charts as for an ordinary endpoint, with $g=i$ and $X$ the smallest dyadic number at least $X_0\max(K_b^{1/64},2^{2q})$. Here $q$ is maximal for this endpoint in the **original** list of OrbitMinimum (4). For the original denominator attaining $S_{2^{-q}u}$ we have
$$
  \frac{S_{2^{-q}u}}{y_i}\ge e^L\max(1,2^{128q}/K_b)
       \ge e^L (X/(2X_0))^{64}/K_b.
$$
Since $\log K_b\le C H$, this gives a representative height $s\ge64\log X+3L/4$. All the assumptions needed for OrbitMinimum §§1–6 follow as in §1. Specifically the power comparison with $S_u$ is unchanged, $y_i\ll S_u$ gives the endpoint and multiplier tests, and the list ends at $i$. In those sections no inequality between $y_i$ and marks of times in $(u,i)$ is needed. The inverse (12) there uses strict decreases of the minimum **before** the endpoint and the smallness of the endpoint relative to $S_u$. Maximality of the list at $i$ proves overlap just as before. There is no jump weight for this extra chart. Sum its area factors $C X^{32}e^{-2s}$ over these heights, then use multiplicity $C2^q$ and the convergent group sums. The resulting multiplier is at most $C e^{-L}$.

### Nesting

Use the normalized coordinate $v_i=16U_i/R_i$ for each chart, with inverse $\psi_i$ on the disk of radius 16. Keep only tuples realized by a common witness. The endpoints are in strict time order, possibly with two in the same band. Thus every earlier numerator and denominator is nonzero throughout each later inverse disk.

For two consecutive charts the image of $|v_{i+1}|<2$ lies in $|v_i|<1/4$ in the earlier chart. Indeed for an earlier ordinary or inserted chart take the log-ratio threshold $-48\log X_i$ at the common witness. Apply OrbitMinimum (21) or (19) on the later chart, retaining at least the bound $|U_i|\le X_i^{-40}$. For an earlier enlarged chart take an absolute upper threshold for the log modulus of the raw ratio $z_g/z_h$, since $s\ge\log\chi-O(1)$. On twice the later image this gives $|U_i|\le C/\chi\ll R_i/64$ by (10). In both cases composition with the earlier inverse is the identity locally at the witness, hence on the whole connected later disk of radius two. In particular the transition is univalent and omits zero.

Koebe quarter on radius one about any point of the unit disk gives
$$
                \left|\frac{d}{dv_{i+1}}\log(U_i\circ\psi_{i+1})\right|\le 4 .
$$
Further transitions contract hyperbolic distances on the unit disk by $1/4$ by Schwarz–Pick applied after scaling the output by four. Thus on a full image $\Omega_b$ the oscillation of $\log|U_i|$ is at most $C_0 4^{-(b-i-1)}$ for $i<b$. For one step use the Euclidean diameter, and for the rest use the bounded hyperbolic diameter after the first transition.

### Integrating the weights

Fix the selected bands, their ordinary or large status, the $k_p$ of the large bands, the kind and location of their requests and which one to retain in each conflict. Beyond the choice of the $k_p$ this costs $C^{P+1}$ choices.

On this part of the original set bound the product of the jump weights by a sum over realized paths. Each path includes its groups, representatives and heights. Its summand is a product of the upper weights in §8 times the indicators of the restrictions $\Omega_i\cap\{|U_i|\le e^{-s_i}\}$, with unit weight for an inserted chart. Include the side of (5) in each label, charging a fixed factor.

Fix a prefix and sum the possible final charts. Even with restrictions already relaxed by a fixed amount, the last restriction has area at most $C X^{32}e^{-2s}$ times its full area. Its full image lies inside the relaxed restrictions of all earlier charts, relaxing by $C_0 4^{-(b-i-1)}$ at index $i$ when removing index $b$. This follows from the oscillation estimate and the original common witness. The total relaxation per chart is bounded by $4C_0/3$. Thus we may sum the full areas inside the relaxed earlier intersection using just the group multiplicities, after summing the height bounds for each representative. Only actual last choices for this prefix need nesting. The multiplicity estimate may count all representatives of the group. This leaves an integral over the relaxed prefix restrictions, to which the same removal applies. The procedure preserves the strict ordering even with two endpoints in the same band.

The resulting bound including the cost of the last selected endpoint is
$$
   C^{P+1}\log(2n)
      \prod_{p\ \mathrm{selected}} (1+A_p^*)
      \prod_{p\ \mathrm{large}}\exp(-k_p^{1/4}/2).
$$
Indeed each retained request gains the factor in (21) or its inserted counterpart, and the retained $L$ sum to at least half the requested total. On summation each ordinary band costs at most $C(1+H_p)^{16}$ and each large band costs at most
$$
             C\sum_{k\ge1\ {\rm dyadic}}(1+k)e^{-k^{1/4}/2}<\infty.
$$
Together with (4) and §1 this proves
$$
 \boxed{\displaystyle
 \int_{\{1/8\le|c|\le2,\ d\le F_P<d+1\}} e^{2F_P}\,dm\le C(2n)^C.}  \tag{22}
$$
All choices used for a fixed $n,d$ give at most finitely many labels. Indeed the indices are bounded, $S_n\ge e^{-d-1}$, $|D_t|\le4^n$ at selected endpoints, and representative choices reduce to finitely many centers. Alternatively one may use the same covering estimates for outer area.

## 10. Consequences

Sum the area bounds $C(2n)^Ce^{-2d}$ from (22) over $d=\log(1/r)+j$, $j\ge0$, and include the small disk treated in §1. This proves (2). To obtain (1), group indices by $2^{l-1}<i\le2^l$, $l\ge0$. Use (2) at horizon $2^l$ with threshold $e^{-v}2^{-Bl}$ and choose $2B$ larger than the polynomial exponent.

For fixed $n$ each simple zero $b$ of $z_n$ gives a local inverse over a disk of small radius $r$, with normalized image area $r^2|z_n'(b)|^{-2}+o(r^2)$. The zeros lie strictly inside the disk of radius two, since at modulus two only $-2$ has bounded orbit and it is not periodic from zero. The inverse images are disjoint for small $r$. Thus (2) bounds $\sum_{b:n}|A|^{-2}$ by a polynomial. Using
$$
                   A/D=\sum_{i=0}^{n-1}D_i(b)^{-1}
$$
and the cubic estimate on all proper prefixes gives $|A/D|\le C n^4$. This proves (3) without any lower bound on $|A/D|$. Simplicity also follows directly by reducing the monic integral polynomial $z_n$ modulo two, where its derivative is one.

Only the use of weak area in (2) allows passage to arbitrarily small radii at fixed $n$. An estimate $C_\epsilon(2n)^{C_\epsilon}r^{2-\epsilon}$ at that step would lose the entire conclusion about the infinitesimal areas. The [derivative band argument](DerivativeBands.md) uses the intermediate chart estimates as well as (3).
