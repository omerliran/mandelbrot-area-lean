# Quantitative concentration of the first multiplier sum

Informal proof for review, 29 December 2026. Use the notation of [SparsePeriods](SparsePeriods.md). For $f_c(z)=z^2+c$ and $z_i(c)=f_c^i(0)$, write $b:n$ for roots of $z_n$ of exact period $n$. At these centers use
$$
 D_j=\prod_{i=1}^j 2z_i,\quad D_0=1,\quad D=D_{n-1},\quad
 A=z_n',\quad \tau=A/D,\quad s_b=\frac1{2|D A|}.
$$
The derivative in $A$ is in the parameter. All logs without a subscript are natural. Write $m=dA_{\rm plane}/\pi$, $a=m(M)$.

**Claim.** There are absolute constants $c,C>0$ such that, for $n\ge2$ and $0\le L\le n\log4$,
$$
 \boxed{\displaystyle
  \sum_{\substack{b:n\\ L\le \log|D|<L+1}}
           (s_b+|D|^{-2}+|A|^{-2})
       \le \exp\left(C\log^2(2n)-c L^2/n\right).}                  \tag{1}
$$
In particular, for a sufficiently large absolute $C_*$ the full tail with
$\log|D|\ge C_*\sqrt n\log(2n)$ is summable over the periods. In the logarithmic formula of [LinearPhase](LinearPhase.md), we can keep just $\exp(O(\sqrt n\log(2n)))$ centers at period $n$. [LocateCenters](LocateCenters.md) explains how to find the relevant roots with a slightly enlarged cutoff. The linear angular coefficient is still unevaluated.

The proof uses large decreases of the minimum modulus of the orbit. A decrease by a factor $e^d$ costs essentially $e^{-2d}$ in parameter area. We keep track of which spatial scales have already been used to obtain that factor. Among the other scales we exploit holes in $M$. A tree entropy argument lets the holes at overlapping ranges of depths all contribute. This method does not require estimates of terminal derivative products.

## 1. Parameter annuli

Let $g_b$ be the inverse multiplier map on the unit disk of the component centered at $b$. It is univalent with $|g_b'(0)|=s_b$. Use
$$
 E_b=\{g_b(v): 1/(20n)<|v|<1/(10n)\}.
$$
These sets are disjoint, $m(E_b)\gtrsim s_b^2/n^2$ and $|c-b|\lesssim s_b/n$ on $E_b$ by distortion. Fix a band $L\le\log|D|<L+1$ with $L\ge0$, and set
$$
 P=\lceil\log_2 n\rceil,\qquad y_i(c)=|z_i(c)|,\qquad
 S_j(c)=\min_{1\le i\le j} y_i(c).
$$
For all $c\in E_b$ we have
$$
   |c|\ge1/8,\qquad S_{2^P}(c)\ge e^{-C n},\qquad
                       S_{2^P}(c)\le C e^{-L}.                     \tag{2}
$$
The small disk lies in the period-one component, as is seen from contraction on $|z|\le1/4$. For each $1\le i\le 2^P$, the function $z_i(g_b(v))$ has no zero on $|v|<1$ except at $v=0$ for $n\mid i$, by the unique superattracting parameter in the component. For these multiples divide by $v$. The value then has modulus $1/(2|D|)$ at the origin, since $z_{kn}'(b)=A$ for every positive integer $k$. All the resulting holomorphic functions have modulus at most two, by Schwarz in the divided case. In the other cases the value at zero has modulus at least $e^{-C n}$ by $|D_j|\ge(j+1)^{-3}$ from [Cubic](Cubic.md) and the upper bound $|D_{j-1}|\le4^{j-1}$, reducing the index modulo $n$. Harnack applied to the logarithm of two divided by each modulus now changes that logarithm by at most $O(1)$ in the tested annulus. Restoring $v$ where necessary proves (2), using $i=n$ for the last inequality.

## 2. One large decrease

We detail the specialization of [OrbitMinimum, §§1–5](OrbitMinimum.md) needed here. Set $X=2^{P+C_0}$ for a sufficiently large fixed positive integer $C_0$. For a dyadic time $m_0=2^p$, $0\le p<P$, choose
$$
 h\le m_0,\quad g\le 2m_0,\qquad
 y_h=S_{m_0},\quad y_g=S_{2m_0},\qquad
 \Delta=\left\lfloor\log_2(S_{m_0}/S_{2m_0})\right\rfloor.
$$
Use the first minimizer on ties. When $\Delta\ge64\log_2 X$ we have $g>m_0$. Then
$$
              U=z_g/z_h,\qquad R=X^{-16}
$$
has a holomorphic right inverse through the given point on $|u|<R$. The image is in $|c|\le2$. All $z_i$ for $1\le i<g$ are nonzero there. Along any straight segment in this coordinate any upper or lower threshold $L_0$ for $\log(y_i/y_j)$ with $1\le i,j<g$ persists with error
$$
                       C X^{-4}(1+|L_0|).                          \tag{3}
$$

Here are the required changes to the earlier proof, whose equation numbers we prefix by OM. Take just one block $q=0$, $J_0=g$, with $\sigma=y_h$ and $S=S_{m_0}$. Require at a running parameter $y_i>0$ for $i<g$ at positive times, $|U|\le2R$ and $S\le\sigma\le2S$. The other threshold in OM(6) is automatic since $m_0\le X$. All marks through $g$ have modulus at most two by the escape comparison. For the multiplier bound through $g-1$ of OM §2, an attracting period $l<g$ has a phase mate of $g$ at $i=g-l$ if $l>m_0$, and otherwise at the last positive $i\le m_0$ in that phase. Then $\lceil i/l\rceil\ge g/(4l)$ and $y_g/y_i\le4R$. This suffices for the disk argument giving OM(8). Taking first-visit index one gives $|D_i|^{-1}\lesssim X^3$ for $i<g$. With $r=\min_{1\le i<g} y_i$ this gives OM(10) simply by summing at most $X$ terms.

Use the spatial derivatives $A_i=D_{i-1}$ here. The record argument OM(12) applies at $g$ because $y_g\le S/128$ and $m_0<g\le2m_0$. Thus $W_i=\sigma |A_i/A_g|\lesssim y_i$ for $i<g$ and $W_1\lesssim X^3 r^2$, taking an index $i$ with $y_i=r$ and using $1/|A_i|=2r/|D_i|$.

For the simultaneous inverse branches we can afford the loss of a factor $g$. Write $w_i=z_i+(\sigma A_i/A_g)v_i$ and define
$$
         v_1=\xi,\quad v_{i+1}=v_i+\frac{\sigma A_i}{2z_i A_g}v_i^2 .
$$
This gives $w_{i+1}=f_c(w_i)$ and the coefficients of $v_i^2$ are bounded. For $|\xi|\le c_1/g$ with $c_1$ small, induction gives $|v_i|\le2|\xi|$ and $v_i=\xi+O(g|\xi|^2)$. On a smaller disk $v_i'=1+O(g|\xi|)$ by Cauchy. Each $v_i$ is univalent there because its derivative has positive real part. Each $w_i$ is then univalent by its invertible affine relation to $v_i$. The image of $v_g$ covers a disk of radius $c_2/g$ by Rouché. Composing the $w_i$ with this last inverse gives the branches in OM §4 through the indicated marks, with the relative errors $O(g|w|)$ in the normalized coordinate $w$ for both displacement and derivative.

On the testing annulus of radius $X^{-8}$ in OM §4 this error is small. Use OM(14)–(19) with no deletion. In OM(16) $|A_h/A_g|\lesssim1$ as above, and in OM(18) the other poles still cost $O(X^{-8}X^7)=O(X^{-1})$. For each sign in OM(19) the integral of the sum on the right costs at most $3g e$ by univalence and change of variables, where $e$ is the pushforward defect norm of OM(17). The final term costs at most $e$. Thus $X^{-8}\lesssim g e$, and the additive error $O(g X^{-16}(1+\log X))$ in this inequality from OM(17) is $o(X^{-8})$. This proves the dual estimate OM(15) with $g$ in place of $q+1$. Invertibility and the ratio derivative argument OM(20) give the derivative bound $C X^{12}(1+|\log(y_i/y_j)|)$. Integration on the coordinate disk as in OM(21) gives (3).

Comparing $y_h$ with all marks through $m_0$ from threshold zero keeps $\sigma<2S$. The inequality $r4^{-g}\le W_1\lesssim X^3r^2$ prevents loss of any earlier mark at the end of a lift. The bound on the parameter derivative in OM §5, now $O(g X^8)$, gives limits at endpoints, hence the continuation there proves the claim.

## 3. Counting the cost of all the decreases

For a point $c$ of the union of the annuli in our band, list the selected times $p_i$ from §2 in increasing order, with indices $1\le i\le l$. By (2) and telescoping,
$$
         \sum_i\Delta_i\log 2\ge L-O(\log^2(2n)),
           \qquad \Delta_i=O(n),\quad l\le P.                      \tag{4}
$$
Indeed each of the $P$ omitted or rounded terms loses at most $64\log_2 X+1$.

Normalize the preceding right inverses by the coordinates $v_i=16 U_i/R$, calling them $\psi_i$ on $|v_i|<16$. Put $\Omega_i=\psi_i(\{|v_i|<1\})$, $b_i=\psi_i(0)$ and $r_i=|\psi_i'(0)|$. We have $c\in\Omega_i$ and
$$
 e^{-C n}\le r_i=\frac{R|z_{h_i}(b_i)|}{16|z'_{g_i}(b_i)|}\le 2,
 \qquad B(b_i,r_i/4)\subset\Omega_i\subset B(b_i,C r_i).            \tag{5}
$$
Use exact period $g_i$ at $b_i$, the earlier mark bound as in §1, $|z'_{g_i}(b_i)|\lesssim4^{g_i}$, and distortion on the larger disk. For fixed $(p_i,g_i,h_i)$ the different images $\Omega_i$ are disjoint. Any intersection gives equal coordinate values and identical inverse germs since $U_i$ is the same function.

Throughout $\Omega_{i+1}$ one has $|U_i|\le2^{1-\Delta_i}$. In fact the earlier marks have index less than $g_{i+1}$, so use (3) in this later chart from the common point $c$, with threshold $-\Delta_i\log2$ and error $O(X^{-4}(1+\Delta_i))<\log 2$. By the identity theorem $\psi_i(16U_i/R)$ agrees with the parameter on this whole set. The bound holds at $c$ itself also in the last chart.

Use dyadic depths
$$
 k_i=\lfloor-\log_2 r_i\rfloor,\qquad
 \ell_i=\Delta_i-16\log_2 X-C_3,\qquad t_i=k_i+\ell_i ,
$$
with a large fixed integer $C_3$ and $C_0$ chosen large enough that $\ell_i>0$. Koebe growth gives $|c-b_i|\lesssim 2^{-t_i}$ and puts the whole next image, if present, in that same bound. Since the image contains a disk of radius $r_{i+1}/4$, choosing $C_3$ large gives $k_{i+1}\ge t_i$. Thus the depth intervals $[k_i,t_i)$ are disjoint. Call them forced intervals and write
$$
                 L_*=\sum_i\ell_i,\qquad
                 L_*\log 2\ge L-O(\log^2(2n)).                    \tag{6}
$$
The data lists $(p_i,g_i,h_i,\Delta_i,k_i)_i$ number at most $\exp(O(\log^2(2n)))$ since each entry has $O(n)$ possibilities. The identities of the inverse branches are **not** included in the list.

Fix a list. For an integer $T\ge0$ set $t_0=-2$ and $k_{l+1}=\max(T,t_l)$. Call $[t_i,k_{i+1})$ for $0\le i\le l$ the free intervals. After choosing $i$ branches, all corresponding points fit in boundedly many squares of side $2^{-t_i}$, using $|c|\le2$ initially. In a fixed translated dyadic grid, at most
$$
                           C 4^{k_{i+1}-t_i}                      \tag{7}
$$
descendants at depth $k_{i+1}$ meet these points. For $i<l$ each such square meets only boundedly many possible next images. They are disjoint for the specified data, have area $\gtrsim4^{-k_{i+1}}$ and fit in a fixed enlargement of the square by (5). Recurse after choosing that branch. At the last stage multiply by the area of a final square. The product telescopes to at most $C^{l+1}4^{-L_*}$, absorbing the initial factor. The same count works for subsets by keeping just descendants meeting the subset at every stage.

Summing over the lists and using (6) gives
$$
          m\left(\bigcup E_b\right)
                   \le \exp(-2L+C\log^2(2n)).                      \tag{8}
$$
Thus $\sum |A|^{-2}=4\sum |D|^2s_b^2\le\exp(C'\log^2(2n))$ on the band by §1. Since $|\tau|\le n^4$ by the cubic bound and $\tau=\sum_{j<n}D_j^{-1}$, the identities
$$
      s_b=\tfrac12|\tau|\,|A|^{-2},\qquad |D|^{-2}=|\tau|^2 |A|^{-2}
                                                                    \tag{9}
$$
give the same estimate for both other weights. For $|D|\le1$ use directly $\sum s_b^2\le m(M)$ by the univalent area formula. Summing over $O(n)$ bands proves
$$
     \sum_{b:n} (s_b+|A|^{-2}+|D|^{-2})
                       \le \exp(C\log^2(2n)).                      \tag{10}
$$

## 4. Holes at free depths

For (1) it remains to treat $L\ge C_4\sqrt n\log(2n)$, since below this threshold (10) absorbs the requested gain after increasing $C$. By the [uniform transversality estimate](OrbitSpectrum.md#7-transversality-at-every-center), $|\tau|\ge\exp(-C\sqrt{n\log(2n)})\ge e^{-L/4}$ for $C_4$ sufficiently large. Thus $s_b\le e^{-7L/4}$. If only the $s_b$ and $|D|^{-2}$ estimates are desired, one may omit that transversality result entirely. Simply discard $|\tau|<e^{-L/4}$ with cost at most $\exp(C\log^2(2n)-L/4)$ by (9) and (10).

We need a Green lower bound deeper than the scale $e^{-L}$. Write $x_k(c)=z_{kn}(c)$. Near zero,
$$
            f_c^n(w)=z_n(c)+D_{n-1}(c)w^2+O(w^4).
$$
For $k\ge2$ the difference $x_k-x_{k-1}$ has order exactly $k$ at $b$, with
$$
      [(c-b)^k](x_k-x_{k-1})=D A^2(2D A)^{k-2}
                                  =\frac{(2D A)^k}{4D}.             \tag{11}
$$
This follows at $k=2$ by substitution and then the next difference is the current one times a germ with linear term $2D A(c-b)$ and zero constant.

Set $T=\lfloor3L/(2\log2)\rfloor$, $R_j=2^{-j}/16$ for $0\le j<T$. Let $G$ be the Green function of $M$ with pole at infinity, zero on $M$, and write $M_c(R)=\max_{|w-c|\le R}G(w)$. Cauchy on the circle of radius $s_b e^{L/8}$ about $b$ using (11) at $k=10$ gives
$$
       \max |x_{10}-x_9|\ge e^{10L/8}/(4|D|)\ge e^{L/4-1}/4>20
$$
for $C_4$ large. Some parameter there of modulus at most three has an iterate beyond ten. The escape estimate $|f_c(z)|\ge |z|^2/2$ from then on gives $G\ge 2^{-10n}$ there. Since $|c-b|\lesssim s_b/n$ on $E_b$ and $s_b e^{L/8}\le e^{-13L/8}$, even the smallest $R_j$ covers that circle about $b$ when measured from $c$. Thus $M_c(R_j)\ge2^{-10n}$ for all these levels.

By telescoping, all but at most $L/(16\log 2)$ levels obey
$$
                   \log\frac{M_c(2R_j)}{M_c(R_j)}\le C_5 n/L.      \tag{12}
$$
The [geometric lemma of SparsePeriods, §3](SparsePeriods.md#3-holes-forced-by-the-parameter-derivative) gives $\gtrsim n/L$ disjoint exterior disks of radius $r=c_6(L/n)R_j$ in $B(c,2R_j)$, for a sufficiently small fixed $c_6$. The distances of their centers from $c$ are separated by at least $8r$ as in that proof.

Use the nine dyadic grids translated by vectors in $\{0,1/3,2/3\}^2$ and take half-open squares. At each such depth $j$ some grid puts $c$ at distance at least $2^{-j}/3$ from the edges, so that all the disks lie in its square $Q$. Set
$$
                    H=\lceil\log_2(C_7 n/L)\rceil
$$
for a large absolute $C_7$. Pick one depth-$H$ descendant of $Q$ with closure in each disk, and let $\sigma_Q$ be uniform on the chosen descendants. A subsquare at relative depth $k$, $1\le k\le H$, contains at most $C(1+2^{-k} n/L)$ of them, since the corresponding center distances lie in an interval of length at most $\sqrt2\,2^{-j-k}+2r$. Therefore
$$
                 \sigma_Q(P')\le C 2^{-k}
                  \quad(P'\text{ of relative depth }k\le H),        \tag{13}
$$
where the left side counts the mass below $P'$. The chosen squares miss $M$. Call a square admitting such a distribution deficient. A single witness $c$ suffices.

## 5. The entropy cost at overlapping depths

Take a forest of $K$ root squares and a nonempty selection of depth-$d$ leaves meeting $M$. If each selected leaf has at least $u$ deficient ancestors at relative depths $j\le d-H$, then
$$
                   \#\text{selected leaves}\le
                          K 4^d \exp(-c\,2^{-H}u).                 \tag{14}
$$

Give the selected leaves uniform probability $\nu$. At a visited node $P'$ let $p_i$ be the four conditional child probabilities and put
$$
 d(P')=\sum_{i=1}^4 p_i\log(4p_i)
                  \ge\sum_{i=1}^4(\sqrt{p_i}-1/2)^2.
$$
Take $0\log0=0$. This follows by applying $-\log x\ge1-x$ to $x=(4p_i)^{-1/2}$ with weights $2p_i$ on positive entries. Put $d(P')=0$ at unvisited nodes and denote the deficit at the random depth-$j$ node by $d_j$.

For a visited deficient node $Q$ at depth $j$, put $F(P')=\sqrt{4^k\nu(P')/\nu(Q)}$ on its descendants at relative depth $k$. Then $F(Q)=1$ and $F=0$ at the descendants selected by $\sigma_Q$. With $\widehat P'$ the immediate parent, summing over the children of each parent gives
$$
 \sum_{P':\,\mathrm{depth}_Q(P')=k}4^{-k}
         (F(P')-F(\widehat P'))^2\le \mathbb E_\nu[d_{j+k-1}\mid Q].
$$
Indeed each parent contributes its conditional mass times the squared discrepancy in the previous display.

Telescope along the paths of $\sigma_Q$. Cauchy–Schwarz using $\sum_{P'}\sigma_Q(P')^2\le C2^{-k}$ at level $k$ gives
$$
       1\le C \sum_{k=1}^H
                    2^{k/2}\sqrt{\mathbb E_\nu[d_{j+k-1}\mid Q]}.
$$
Divide by $2^{H/2}$, square and use Cauchy–Schwarz with the summable weights $2^{(k-H)/2}$. This yields
$$
       c\,2^{-H}\le
         \sum_{k=1}^H 2^{(k-H)/2}\mathbb E_\nu[d_{j+k-1}\mid Q].
$$
Multiply by $\nu(Q)$ and sum over deficient $Q$ and depths. The coefficient sum for each expected deficit is bounded by the same geometric series, even when all the blocks overlap. Consequently
$\sum_{j<d}\mathbb E_\nu d_j\ge c'2^{-H}u$.
The entropy of the leaf distribution is the log count. By the chain rule this entropy is at most $\log K+d\log4-\sum_{j<d}\mathbb E_\nu d_j$, proving (14).

## 6. Combining the two costs

Keep a list as in §3. If $L_*\log2\ge9L/8$, the factor $4^{-L_*}$ already improves $e^{-2L}$ by $e^{-L/4}$. Otherwise at least $3L/(8\log2)-1$ levels of $[0,T)$ are free. Trim the last $H$ depths of each free interval to keep its full witness blocks inside it. This loses $O(\log^2(2n))$ levels. Even dropping the exceptions of (12), each point has $\gtrsim L$ levels left, taking $C_4$ sufficiently large.

Choose one of the nine grids for each point with $\gtrsim L$ deficient levels among these. Group by grid and by counts $u_i$ of such levels in each free interval. This costs $\exp(O(\log^2(2n)))$ choices. In (7) keep the terminal squares of each interval that meet the grouped points with the already chosen branches. Each such square has at least $u_i$ deficient ancestors inside this interval, by any of its witness points. Apply (14) to replace (7) by
$$
           C\,4^{k_{i+1}-t_i}\exp(-c\,2^{-H}u_i).
$$
The count of branches at the next step is unchanged. After multiplication the gain is $\exp(-c' L^2/n)$ since $2^{-H}\gtrsim L/n$ and $\sum u_i\gtrsim L$. The case of large $L_*$ gives this as well since $L\le n\log4$. Summing all the counts therefore improves (8) to
$$
       m\left(\bigcup E_b\right)\le
                        \exp(-2L+C\log^2(2n)-cL^2/n).               \tag{15}
$$
All cover estimates also hold for outer area so the auxiliary branch choices pose no measurability issue. Converting to weights as in (8)–(10) proves (1).

## 7. Consequences and scope

For sufficiently large $C_*$, summing over unit bands with $\log|D|\ge C_*\sqrt n\log(2n)$ costs $O(\exp(-c_*\log^2(2n)))$ by (1). The number in the complementary range is at most
$$
   e^{2C_*\sqrt n\log(2n)}\sum_{b:n}|D|^{-2}
                       \le\exp(O(\sqrt n\log(2n)))
$$
by (10). In particular
$$
 a=\lim_{N\to\infty}\frac{-1}{2\log N}
       \sum_{n<N}(1-n/N)
       \sum_{\substack{b:n\\\log|D|<C_*\sqrt n\log(2n)}}
                                     \frac{\bar b}{D A}.
$$
Indeed the absolute values deleted including the factor $1/2$ are at most $2s_b$, summable over all deleted centers, and so vanish after division by $\log N$.

We also get, for $0\le\theta\le1/2$,
$$
     \limsup_{n\to\infty}\frac1n
             \log\sum_{b:n}s_b^{1-\theta}\le C'\theta^2 .
$$
For $|D|\ge1$ use $s_b^{-1}\le 2n^4|D|^2$ and maximize $2\theta L-cL^2/n$ in (1). For smaller $|D|$ use (10) and the same elementary inequality. This is an upper bound on an exponential rate. It does not determine the coefficient of logarithmic growth in the signed sum. A finite expression for that coefficient remains the goal.
