# A polynomial change of variable for all the critical returns

Informal proof, 1 January 2027. We use the Gaussian calculation of [DepthBlock](DepthBlock.md). In that calculation the shorter orbit appears with temperature multiplied by $q^2$ at the $q$th odd square. A spatial derivative of the same critical orbit removes this dependence. The change of variable also gives a coupling of the entire infinite sequence of returns.

Use $dm=dA/\pi$, $P_0(c)=c$, $P_{i+1}=P_i^2+c$, $f_c(z)=z^2+c$, $h=4^{-m}$, $m\ge1$, and the polynomials
$$
  Q_m(c)=\frac{1-P_m(c)/2}{c+2},\qquad
  J_m(c)=(f_c^m)'(c)=\prod_{i=0}^{m-1}2P_i(c),\qquad
  R_{m,k}=J_m P_{k(m+1)-1}\quad(k\ge1).
$$
In particular $R_{m,1}=J_{m+1}/2$. Put
$$
     C_*=\left(\frac{8}{3\pi^2}\right)^4
              \left(\frac2\pi\right)^6(1-2^{-14})\zeta(14)
              =\frac{174752}{492567075}.
$$

## 1. One heat integral at the same temperature

For every fixed $t>0$, if $1\le K=o(m)$ or $K=m+1$, then
$$
 \boxed{\displaystyle
    h^8\int_{\mathbb C}|Q_m J_m|^6 e^{-t|R_{m,K}|^2}dm
        =C_*\int_{\mathbb C} e^{-t|P_{K-1}(w)|^2}dm(w)+o(1).}          \tag{1}
$$
For $K=1$ the limit is $C_*/t$. Arbitrary fixed $K$ and growing $K$ are both allowed. These are polynomial Gaussian moments with a positive weight.

There is a second version with no restriction on $K$. Use the chordal distance
$$
    \chi(z,z')=\frac{|z-z'|}{\sqrt{1+|z|^2}\sqrt{1+|z'|^2}}
$$
with its continuous interpretation at infinity, and use
$$
 \omega(x)=(1+|x|^2)^{-3},\qquad
 d\nu_m(c)=h^8 |Q_m(c) J_m(c)|^6\omega(R_{m,1}(c))\,dm(c).
$$
Then
$$
 \boxed{\begin{aligned}
    (R_{m,1})_*\nu_m &\longrightarrow C_*\omega\,dm
                           &&\text{in total variation},\\
    \int \sup_{k\ge1}\chi\left(R_{m,k}(c),
                   P_{k-1}(R_{m,1}(c))\right)d\nu_m(c)
                              &\longrightarrow0 .&
 \end{aligned}}                                                       \tag{2}
$$
The supremum is **inside** the integral. In particular one may test at a different time for each value of the first mark. The first line holds also with both measures restricted to $M$ **before** pushing the first one forward. For example,
$$
    (R_{m,1})_*(\mathbf1_M\nu_m)
                  \longrightarrow C_*\mathbf1_M\omega\,dm .
$$

## 2. A bound that accounts for zeros of the derivative

For either the left side of (1) or the measure in (2) put $n=K(m+1)-1$, taking $K=1$ in the latter case. Write $Y=|P_n|/h$, $u=|hJ_m|$. The integrands against $dm$ have the form
$$
            h^{-4}|hQ_m|^6 u^6 B(uY),\qquad
          B(v)=e^{-tv^2}\ \text{or}\ (1+v^2)^{-3}.
$$
We have $u^6B(uY)\lesssim Y^{-6}$ when $Y>0$. Also
$$
  |hQ_m|\le C (1+|P_n|)\min(1,h/|c+2|).
$$
This follows by the orbit bound and the removable value in the scaled cosine limit of [DepthBlock §4](DepthBlock.md#4-proof-of-the-identity-between-depths). When $|P_n|>\sqrt h$, the last two estimates bound the integral by
$$
 C h^{-4}\cdot h^2\cdot h^3=O(h).
$$
Indeed the integral of the sixth power of the minimum over the plane is $O(h^2)$ and $(1+|P_n|)^6Y^{-6}\lesssim h^3$.

For $Y\le h^{-1/2}$ all earlier marks have modulus at most two, hence $u\le1$. On $Y\le L\le h^{-1/2}$ the integral of $h^{-4}|hQ_m|^6$ alone is at most $C(1+L^2)$ by (6) of DepthBlock with $y=Lh$ and its annular summation. Concretely use the disk $|c+2|\le h$ first and then scales $\delta=4^i h$ with $i\ge1$, where the sixth power gains $O((h/\delta)^6)$. The fixed outer region costs $O(h^2)$. For fixed $L$ this bound is tight on compact annuli in $x=(c+2)/h$, since the integral inside $|x|\le\epsilon$ has upper limit $O(\epsilon^4+L^2\epsilon^2)$. Dyadic summation with $Y^{-6}$ now makes the large-$Y$ tail uniformly small. In particular spurious zeros of $J_m$ cannot contribute a further positive mass.

## 3. Comparing the first and later returns

Write $T=3\pi^2/8$. In the fixed-label charts of DepthBlock take $x_{jq}=Tq^2 4^{-j}$, $p=m+j+1$, $J=J_{p-1}(b)$ at the real center $b$, $\Delta=(J P_{p-1}'(b))^{-1}$ and $c=b+\Delta w$. We have $\Delta/h^2\to x_{jq}4^{-j}$. At $j=0$,
$$
    hQ_m(c)\to\frac1{Tq^2},\qquad
    hJ_m(c)\to u_q=(-1)^{(q+1)/2}\frac2{\pi q},\qquad
    \frac{J_m(c)}{J}\to1                                            \tag{3}
$$
locally uniformly in $w$. To verify the last two limits, $hJ_m(-2+hx)$ is locally bounded in $x$. Indeed $P_i(-2+hx)=2+O(4^{i-m})$ on a fixed $x$ disk for $1\le i\le m$ by applying the locally bounded cosine approximants on the smaller disk at scale $4^{-i}$ and using their value at zero. Multiplication gives the boundedness, and Cauchy's estimate transfers the value at $b$ in [DepthBlock (8)](DepthBlock.md#3-the-surviving-parameters-in-one-chart) to the whole chart. Thus $R_{m,1}(b+\Delta w)\to w$ with its derivative.

For (1) the bound of §2 allows restriction to $|P_n|\le Lh$ up to an arbitrarily small error. The selection of DepthBlock §§2–4 therefore applies. The condition on the terminal mark removes every fixed $j\ne0$ since $p\nmid K(m+1)$ eventually. For bounded $K$ the comparison holds on the full bounded $w$-disk. For $K\to\infty$ the restart bounds the exterior part there by $o(1)$ in area, and attraction gives the comparison on almost every $w\in M$. Thus on the surviving $j=0$ disks,
$$
      R_{m,K}=\frac{J_m(c)}{J}\left(P_{K-1}(w)+o(1)\right).
$$
The model value on the right is bounded on each such disk when $K$ is bounded, and on $M$ for arbitrary $K$. As in DepthBlock, for growing $K$ the model Gaussian has negligible integral on the exterior. The limiting factor of $dm(w)$ from the change of variables is
$$
             a_q=(Tq^2)^{-4}(2/(\pi q))^6 .
$$
To handle the cutoff rigorously, use a continuous truncation in $|P_n|/h$, pass to the finite list of fixed disks, then remove it. For growing $K$ its removal on each fixed disk over $M$ follows from $|P_{K-1}|\le2$. The summed model tails are small by the uniform bound on $I_{K-1}(t)$ and $\sum a_q=C_*$. Together with §2 this proves (1).

## 4. Branches in the first coordinate

Put $X_m=R_{m,1}$. The first marginal in (2) has density $\omega(x)\rho_m(x)$, where at a regular value
$$
 \rho_m(x)=\sum_{X_m(c)=x}|B_m(c)|^2,\qquad
            B_m(c)= h^4\frac{(Q_m(c)J_m(c))^3}{X_m'(c)} .             \tag{4}
$$
The denominator is the derivative of the **whole** product $J_mP_m$. This is just change of variables over the inverse branches. For fixed $q$ and any bounded $x$ disk, (3) gives an inverse branch $c_{m,q}(x)$ with $(c_{m,q}(x)-b)/\Delta\to x$ locally uniformly, by applying Rouché on a larger fixed disk in $w$. On it
$$
     B_m(c_{m,q}(x))\longrightarrow (-1)^{(q+1)/2}\sqrt{a_q}.         \tag{5}
$$
Indeed $X_m'\Delta\to1$ and $\Delta/h^2\to Tq^2$. The contribution of each finite list thus converges uniformly on that disk. All remaining branches have small integrated weight after choosing a sufficiently large disk and list. To see this, apply §2 with $n=m$ and then use the simple zeros of the scaled cosine for $P_m$ on the retained compact annulus. The condition $|P_m|\le Lh$ confines the retained part to bounded charts at $j=0$. Taking a large enough target disk includes their images, and on each such chart (3) gives eventual injectivity on any fixed disk. This proves convergence in $L^1(\omega\,dm)$, hence the first assertion of (2).

## 5. Uniformity over the whole sequence

On one of the fixed branches above, use the moving scale $J'=J_m(c_{m,q}(x))$ and the return map
$$
      Y\longmapsto J' f_c^{m+1}(Y/J')
             =x+Y^2+O(h|Y|^4).                                     \tag{6}
$$
The constant term is $X_m(c)=x$ exactly and the quadratic term is exact by the spatial derivative at $c$. On compact disks the remainder follows by evolving the input displacement $Y^2/(J')^2$ through $m$ steps of $f_c$. The orbit from $c$ stays within modulus two since $|P_m|=O(h)$. At step $i$ the discrepancy is $O(4^i h^2 |Y|^2)$, and after summing the squared discrepancies and multiplying by $J'$ one gets (6). Its successive iterates of zero are precisely $R_{m,k}(c)$.

For almost every $x\in M$, (6) converges along the entire orbit uniformly in $k$ by the contraction argument of [DepthBlock §3](DepthBlock.md#3-the-surviving-parameters-in-one-chart) and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean). For a compact subset of $\mathbb C\setminus M$ the corresponding assertion in the chordal distance holds in measure. Here it is essential to bound the **union** over all later return times. Fix a large $i$ and $d=2^{i-1}$. On a neighborhood of this compact set the unscaled mark $u=f_c^{i(m+1)}(0)$ satisfies
$$
                u/h \longrightarrow P_{i-1}(x)/u_q
$$
with its derivative for fixed $i$. As in the restart of DepthBlock, cover the compact set by $O(d^2)$ disks of small radius $c_0/d$ on each of which $u$ stays in a sector of width $\pi/2$, has modulus at least $h e^{\gamma d}$ and has lower Lipschitz bound $h e^{\gamma d}$ for some fixed $\gamma>0$. The comparison uses $P_{i-1}(x)\sim\Phi(x)^d$ on the exterior as $i$ grows, then $m$ large at fixed $i$. Since $|c'_{m,q}(x)|\lesssim h^2$, the difference quotient in parameter at the very next step has modulus at least $c_1 e^{2\gamma d}$.

If **any** $k>i$ satisfies $|R_{m,k}|\le R$, the unscaled terminal value has modulus at most $C_q R h$. Stop at the first sufficiently small mark after the restart, using threshold at least $C_q R h$. The cell bounds only require (4) of DepthBlock up to this first stop. The available terminal mark supplies that estimate. The sum in (5) there already runs over every possible number of visits and every length list, so no factor counting the possible terminal times occurs. The enhanced difference quotient gives area $O_{q,R}(h^4 e^{-4\gamma d})$ in $c$ per disk, hence total area $O_{q,R}(d^2 e^{-4\gamma d})$ in $x$ by the branch derivative estimate. The constants can also depend on the compact set.

The model orbit escapes uniformly on this compact set. Choose $R$ large so all pairs of values of modulus above $R$ are close in chordal distance, then take $i$ large, then use the uniform comparison of the first $i$ marks as $m$ grows. The preceding bound proves the claim. Exhaust the exterior by compact subsets and use (4)–(5) with the small integrated tail from §4. This proves the second line of (2).

Finally on each branch over a fixed disk $|x|<R$ with $R>3$, almost every $x\in M$ gives $c_{m,q}(x)\in M$ eventually, by the trapping disk in (6) and boundedness at multiples of $m+1$. The total $x$-area mapping into $M$ tends to $a$. Indeed $(c_{m,q}(x)-b)/\Delta\to x$ with derivative tending to one, and [TipMass §4](TipMass.md#4-a-local-area-limit-with-a-restart-after-escape) gives local $L^1$ convergence of the indicator in the affine coordinate. Equivalently sandwich the image by slightly smaller and larger fixed disks in that coordinate. Thus the $x$-area on which the indicators disagree tends to zero. Apply (5) and the same integrated tail bound to get the restricted total variation statement.

## 6. A rate for the first coordinate and a rational trace

Here is a quantitative version of the first assertion of (2) without restricting to $M$. The second estimate treats target zero separately since an almost-everywhere change of variables misses individual targets.
$$
 \begin{aligned}
       \int\omega(x)|\rho_m(x)-C_*|\,dm(x)&=O(mh),\\
       h^8\sum_{P_m(b)=0}\frac{Q_m(b)^6 J_m(b)^4}{P_m'(b)^2}
                         &= C_*+O(mh).                         \tag{7}
 \end{aligned}
$$
The same answer holds on taking the absolute value of each summand. The displayed sum itself is rational at every $m$. The rate concerns the known constant $C_*$, with no corresponding rate asserted here for the area.

### The growing list of real centers

Set $L=\epsilon(mh)^{-1/2}$ with a sufficiently small fixed $\epsilon>0$. The $\nu_m$ mass outside
$$
                    |c+2|\le Lh,\qquad |P_m|\le Lh                  \tag{8}
$$
is $O(L^{-2})$. Indeed for $n=m$ in §2, on an annulus $\delta/4\le|c+2|\le\delta$, $\delta\ge h$, a band $U/2<Y\le U$, $1\le U\le h^{-1/2}$, costs
$$
           O\big((h/\delta)^2 U^{-6}+(h/\delta)^4 U^{-4}\big)
$$
by (6) of DepthBlock. Include $Y\le1$ in the first band and use the same bound for the inner disk with $\delta=h$. Sum both geometric tails and add $O(h)$ from §2.

In this subsection let $z=(c+2)/h$ and take
$$
 A_m(z,y)= f_c^m(c+hy),\qquad U_m(z)=\partial_y A_m(z,0)=hJ_m(c),
                 \qquad v^2=2z/3+y .
$$
The two-variable estimate needed below is
$$
       A_m(z,y)=2\cos v + O(mh S^2),\qquad S=1+|z|+|y|,
       \qquad S\le C_1 L,\quad |\Im v|\le C_0 .                       \tag{9}
$$
We first fix the constants $C_0,C_1$ and then choose $\epsilon$ small. The cosine is entire as a function of $v^2$.

Put $\delta=hz$, $a_0=-c-hy$, $a_{i+1}=a_i^2+c$, $b_i=2\cos(2^{i-m}v)$, so $a_m=A_m(z,y)$. The adjusted error $E_i=a_i-b_i+\delta/3$ satisfies
$$
 E_0=O(h^2 S^2),\qquad
 E_{i+1}=(a_i+b_i)E_i+\delta(4-a_i-b_i)/3 .
$$
Here $|b_i|\le2+C'4^{i-m}$ and $|2-b_i|\lesssim 4^i h S$. Move $-\delta E_i/3$ from the inhomogeneity into the multiplier. While $\sum_{i<j}|E_i|\le1$, products of multipliers on subintervals of length $k$ through step $j$ are bounded by $C''4^k$ because $m|\delta|=o(1)$. The remaining forcing has size $O(4^i h^2 S^2)$. Thus $|E_j|\lesssim(j+1)4^j h^2 S^2$. Their sum is at most $C'''mh S^2\le C'''C_1^2\epsilon^2$, closing the induction and proving (9).

To check the strip condition for $|z|\le L$ and $|P_m|\le\sqrt h$, write $u=\sqrt{2z/3}$. For $|z|\le1$ the bound is immediate. Otherwise choose $j<m$ with $\eta/4\le |s|\le\eta$ at $s=4^{j-m}z$ and small fixed $\eta>0$. The same comparison through step $j$ gives $P_j(c)=2\cos\sqrt{2s/3}+O(mh|z|)$ since all the imaginary parts of $2^{i-m}u$ are bounded up to $j$. Also $|\Im P_j|\lesssim\sqrt{h|z|}$ by the comparison preceding DepthBlock (4), and $|P_j|\le2$ by escape. The model function of $s$ has negative real derivative at zero. Its real-symmetric analytic inverse near two, compared first at $\Re P_j$, gives
$$
          |\Im s|\lesssim \sqrt{h|z|}+mh|z|,\qquad
          \Re s\ge -C'mh|z|.
$$
For the second inequality the imaginary displacement makes only a quadratic real error. The lower bound on $|s|$ forces $\Re s$ positive and bounded below. Thus $|\Im u|\lesssim\sqrt h\,|z|+mh|z|^{3/2}=o(1)$.

### Inverse branches and their error

Take $t_q=Tq^2$ and
$$
    H_m(z)=U_m(z) A_m(z,0)=h X_m(c),\qquad
    H(z)=-2\frac{\sin u}u\cos u .
$$
We have $H(t_q)=0$ and $H'(t_q)=1/t_q$. For $|z|\le L$ and $|P_m|\le\sqrt h$, (9) gives $|\cos u|\lesssim\sqrt h+mh(1+|z|)^2$. By $|\cos(a+ib)|^2=\cos^2 a+\sinh^2 b$, the point $z$ lies in a disk $|z-t_q|<\gamma q$ with $q\le C_2\sqrt L$ odd positive. Fix a generous $C_2$, then a small $\gamma>0$, and finally $\epsilon$ sufficiently small for this containment.

On $|z-t_q|<4\gamma q$, $|y|<4\gamma q$ for these labels, the hypotheses of (9) hold with fixed constants since $\sqrt{2t_q/3}=\pi q/2$. Put $e_q=mh q^4$. By (9) and Cauchy estimates with radii comparable to $q$, on $|z-t_q|\le2\gamma q$ we have
$$
 \begin{aligned}
   A_m(z,0)-2\cos u &= O(e_q),\qquad U_m(z)+\sin(u)/u=O(e_q/q),\\
   H_m(z)-H(z)&=O(e_q/q),\qquad H_m'(z)-H'(z)=O(e_q/q^2).
 \end{aligned}
$$
In the product estimate both $U_m$ and the model derivative are $O(1/q)$. Also $H''=O(q^{-3})$ on the smaller disk by the same bounds.

For $|z-t_q|=\gamma q$ the linear term of $H$ has modulus $\gamma q/t_q$, dominating the quadratic remainder $O(\gamma^2/q)$ if $\gamma$ is small. We have $e_q\le C_2^4\epsilon^2$ and for $|x|\le L$, $qh|x|\lesssim hL^{3/2}=o(1)$. Thus Rouché gives exactly one simple branch of $H_m(z)=hx$ in each disk. There, absorbing the quadratic Taylor remainder yields
$$
 \begin{aligned}
   |z-t_q|&\lesssim q(e_q+qh|x|),\\
    hQ_m &=t_q^{-1}\big(1+O(e_q+qh|x|)\big),\\
    U_m &=u_q\big(1+O(e_q+qh|x|)\big),\\
    h^2 X_m'&=H_m'(z)=t_q^{-1}\big(1+O(e_q+qh|x|)\big).
 \end{aligned}                                                       \tag{10}
$$
Here $|u_q|=2/(\pi q)$, the derivative in $z$ of $-\sin u/u$ is $O(q^{-2})$, and $|2\cos u|\lesssim |z-t_q|/q$. Thus (5) holds with relative error $O(e_q+qh|x|)$. Since $\sum a_q(q^4+q)<\infty$, the summed errors after squaring are $O(mh+h|x|)$, of integral $O(mh)$ against $\omega\,dm$. These branches contain every point of (8) since $Lh\le\sqrt h$ and there $|hJ_m|\le1$. The remaining mass is $O(L^{-2})$. The model tails in $q$ and $x$ cost $O(L^{-13/2})$ and $O(L^{-4})$ respectively. Summing (4) proves the first line of (7).

### At zero

Every zero of $P_m$ is simple by monicity and $P_m'\equiv1\bmod2$. At zeros of $J_m$ the amplitude $B_m$ in (4), extended by a limit, is zero since the multiplicity of $X_m$ at such a zero of order $r$ is at most $r+1$. The remaining zeros of $X_m$ are precisely exact period $m+1$ centers $b$. There
$$
       X_m'(b)=J_m(b)P_m'(b),\qquad
       B_m(b)^2=h^8 Q_m(b)^6 J_m(b)^4/P_m'(b)^2 .
$$
The branches just constructed are real at $x=0$ by uniqueness and conjugation. They have nonzero $J_m$ and their squared amplitudes sum to $C_*+O(mh)$ by the same calculation.

To control the other centers use [the multiplier derivative at a center](CenterResidues.md#recovering-a-complete-inverse-multiplier-from-poles), $2g_H'(0)=1/X_m'(b)$, for the component $H$ centered at $b$. On $\delta/4\le|b+2|\le\delta$ the sum of $|g_H'(0)|^2$ is $O(\delta^4)$ near the tip. Indeed the disjoint Koebe disks about the centers of radii $|g_H'(0)|/4$ lie inside $M$, avoid $-2$, and are contained in the disk of radius $2\delta$ about $-2$. Apply the [fourth-power area bound](TipMass.md#5-the-limit-at-the-tip). Elsewhere use disjointness in $M$. Since $|J_m|\le h^{-1}$ and $Q_m(b)=1/(b+2)$, the sum of $|B_m(b)|^2$ on such an annulus is $O((h/\delta)^2)$. Summing for $|b+2|>Lh$ proves the second line of (7), since the centers closer than $Lh$ were all accounted for. Smaller-period roots have zero summands. The finite sum without absolute values is the trace of the displayed rational function of $c$ in $\mathbb Q[c]/(P_m)$, where $P_m'$ is invertible. This proves rationality.

### A polynomial of degree at most four

An alternative weight removes the division by $X_m'$ altogether. Put
$$
             B_m^\sharp(c)=(hQ_m(c))^2(hJ_m(c))^3 .
$$
For every fixed $R>0$, uniformly on $|x|\le R$, we have
$$
   \sum_{X_m(c)=x}|B_m^\sharp(c)|^2=C_*+O_R(mh),\qquad
   \sum_{X_m(c)=x}B_m^\sharp(c)^2=C_*+O_R(mh).
$$
Both sums count multiplicities, including at critical values. The second sum is a rational-coefficient polynomial in $x$ of degree at most four. Indeed the degree of $X_m$ is $2d-1$ and that of the squared insertion is $10d-10$ with $d=2^m$. Newton's recurrence for the power sums bounds the target degree by $\lfloor(10d-10)/(2d-1)\rfloor$.

For the proof, (10) gives the same approximation for $B_m^\sharp$ as for $B_m$ on the listed branches. Elsewhere if $|P_m|>\sqrt h$, use $|hJ_m||P_m|=h|x|$ and $|hQ_m|\lesssim1+|P_m|$ to obtain $|B_m^\sharp|^2\lesssim_R h^3$. If $|P_m|\le\sqrt h$ but $|c+2|>Lh$, then $|hJ_m|\le1$ and $|B_m^\sharp|^2\lesssim L^{-4}$. All other roots lie on the list by the proof of (10). Multiplying these tail bounds by the total number of roots, less than $2h^{-1/2}$, costs $o(mh)$. This proves both claims. In particular
$$
              h^{10}\sum_{P_m(b)=0} Q_m(b)^4 J_m(b)^6=C_*+O(mh).
$$
The other roots of $X_m$ contribute zero. The [exact checks](check_depth_block.py) compare the two trace calculations at zero.


### The leading correction and the dependence on the target

Write $S_m(x)$ for the degree-at-most-four polynomial above. With two explicit constants
$$
 \begin{aligned}
  D_1&=\sum a_q t_q=(8/3)^3 2^6 \pi^{-12}(1-2^{-12})\zeta(12)
                       =5528/4209975,\\
  D_2&=\sum a_q\left(-7+(-1)^{(q-1)/2}\pi q\right)
                       =-14384317/10508097600
 \end{aligned}
$$
we have, uniformly on bounded $x$ disks,
$$
 S_m(0)=C_*-\tfrac53 mh D_1+O(h),\qquad
 S_m(x)-S_m(0)=hD_2 x+o(h).
$$
The first expansion through the $mh$ term holds for the sum of absolute squares on every such disk. For $D_2$ use the Fourier sine series of the Bernoulli polynomial $B_{13}$ at $1/4$, obtained by successive integration by parts. In particular
$\sum_{q\ {\rm odd}>0}(-1)^{(q-1)/2}q^{-13}=-2^{12}\pi^{13} B_{13}(1/4)/13!$.

To prove the first expansion, let $\sigma=mh/6$, $r=2z/3+y$ and $v_i=2^{i-m}v$. In the proof of (9) put
$$
       L_i=r\partial_r b_i=-v_i\sin v_i,\qquad L_{i+1}=2b_i L_i.
$$
Expand the adjusted error as
$$
   E_{i+1}=2b_i E_i+\tfrac23\delta(2-b_i)+(E_i-\delta/3)^2 .
$$
Subtract $-i\delta L_i/6$ from $E_i$, with $i$ the time index. The new linear forcing is $O(|\delta||v_i|^4)$ because the quadratic terms of $\tfrac23(2-b_i)+L_{i+1}/6$ cancel. This bound also holds for $|v_i|\ge1$ in the fixed strip. Products of $2b_i$ over $k$ steps are $O(4^k)$, so the total cost through time $m$ is $O(h S^3)$ from this forcing, $O(h S^2)$ from $E_0$ and $O(h S^2+m^2 h^2 S^4)$ from the squares by the bound after (9). Here $m^2 h S=o(1)$, so
$$
      A_m(z,y)=2\cos\sqrt{(1-\sigma z)r}+O(h S^3).
$$
Indeed the change of $r$ is bounded and the second derivative of $2\cos\sqrt r$ is bounded on the enlarged strip. The linear term is $-m\delta L_m/6$.

On the same disks as (10) put $\tilde z=z(1-\sigma z)$ and $U(z)=-\sin u/u$. Differentiation in $y$ by Cauchy's estimate, and multiplication using the rough bounds from (9), give
$$
     U_m(z)=(1-\sigma z)U(\tilde z)+O(hq^5),\qquad
     H_m(z)=(1-\sigma z)H(\tilde z)+O(hq^5).
$$
At a branch with $|x|\le R$, $\tilde z$ stays within $2\gamma q$ of $t_q$ by (10) and $\sigma q^3=o(1)$. Linear comparison at the zero of $H$ gives $|\tilde z-t_q|=O_R(hq^7)$. Since $1/z=(1-\sigma z)/\tilde z$, it follows that
$$
    t_q h Q_m=1-\sigma t_q+O_R(hq^6),\qquad
    U_m/u_q=1-\sigma t_q+O_R(hq^6).
$$
In the first estimate one can also use $A_m(z,0)=hx/U_m(z)$. Both normalized quantities are bounded by (10) even when the error estimates are large. Raising them to powers four and six thus gives $a_q(1-10\sigma t_q+O_R(hq^6))$ for the squared amplitude. Summing uses $\sum a_q q^6<\infty$. The omitted model tails are $o(h)$ and the other roots cost $O_R(h^{5/2}+m^2 h^{3/2})=o(h)$ as above.

To find the variation in $x$, on each listed branch $\partial_x z=h/H_m'(z)$. The derivative in $z$ of
$$
             ((1-A_m(z,0)/2)/z)^4 U_m(z)^6
$$
is $O(a_q/q)$ by Cauchy's estimate on the larger disk, so its $x$ derivative divided by $h$ is $O(q a_q)$. At fixed $q$ the latter derivative tends to
$$
    a_q t_q\left(-4/t_q-2(2\cos u)'(t_q)+6U'(t_q)/U(t_q)\right)
        =a_q\left(-7-\tfrac43 t_q u_q\right).
$$
Here $u=\sqrt{2z/3}$, and both primes denote differentiation with respect to $z$. Integrate from zero to $x$, sum by the summable bound, and use the $o(h)$ cost of all unlisted roots. This proves the second expansion.

## 7. Resolvents with no conjugated labels

For a bounded disk $D$ in the $\zeta$ plane and $1\le s<2$, define
$$
      \mathcal R_{m,k}(x,\zeta)
        =\sum_{X_m(c)=x}\frac{B_m(c)^2}{\zeta-R_{m,k}(c)} .
$$
At generic arguments this is a rational function over $\mathbb Q$, the algebra trace in the quotient by $X_m(c)-x$. Then
$$
    \int\omega(x)\sup_{k\ge1}
     \left\|\mathcal R_{m,k}(x,\cdot)
         -\frac{C_*}{\,\cdot-P_{k-1}(x)}\right\|_{L^s(D)}dm(x)
                        \longrightarrow0 .                           \tag{11}
$$
In fact (5) and the proof of (7) permit replacement of $|B_m|^2$ by $B_m^2$ with summed absolute error $O(mh)$ in $L^1(\omega\,dm)$. On the indicated branches the limiting amplitudes are real, and on all others the error is at most twice the positive weight. The map $v\mapsto(\zeta-v)^{-1}$ into $L^s(D)$ is bounded and uniformly continuous for spherical distance, with value zero at infinity. This follows by local integrability of $|z|^{-s}$ and continuity of translations in $L^s$ on bounded disks. Apply (2), first with the positive weights and the triangle inequality before taking the supremum. Then make the replacement. This proves (11).

The distinction between (7) and (11) matters for the area. The first trace has an independent evaluation from the real branches in (9). In the second, already the branch over a general $x$ retains the full critical orbit of $x$. Thus (11) transfers that orbit to rational functions without evaluating its integral over $x$. Neither the full sequence estimate nor the Gaussian identity has supplied a finite expression for $a$.
