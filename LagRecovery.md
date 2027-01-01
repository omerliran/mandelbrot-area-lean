# Recovering the area at a single algebraic zero

Informal proof, January 2027. We study the transition between convergence and divergence in [LagTransition](LagTransition.md). Extend the formula for the principal part to real shifts $\ell>1$ using that note's expression for $Q_{n,\ell}$. For noninteger shifts this is a rational interpolation in $\ell$. We do not use a Fourier orthogonality claim at noninteger frequency. Write
$$
        A_n(\ell)=1-\sum_{k=1}^{d-2} k z_{k,\ell}^2,\qquad
        a=|M|/\pi,\qquad d=2^n.
$$
The finite powers used to compute $z_{k,\ell}$ at infinity make $A_n$ a rational function of $\ell$ over $\mathbb Q$. It has no poles for real $\ell>1$ since $H_n(\ell)<0$ there.

**Claim.** For all sufficiently large $n$ there is a unique real zero $\ell_n$ of $A_n$ in the interval $[n/13,n/10]$. It is simple and algebraic, and
$$
          \boxed{\displaystyle
            a=\lim_{n\to\infty}-\frac{A_n'(\ell_n)^2}{A_n''(\ell_n)}.} \tag{1}
$$
The derivatives are in the shift. Section 6 also gives a version using only rational samples where $A_n$ is negative. The mechanism is a positive contribution of the cut at one real zero of the translated amplitude. Its size depends on the derivative of the exterior map at the cusp scale, which cancels in (1).

The algebraic degrees and number of input coefficients grow with $n$. Locating the zero still uses the moving sum. The result does not evaluate the area in the finite expression language.

## 1. A real zero of the amplitude

Keep the definitions $f,x_*,\lambda_*=x_*/(2\pi)$ in [LagTransition](LagTransition.md), $b=1/4$ and $N=n+\log n$. Near $\lambda_*$ let $y=h(\lambda)$ be the simple solution of $f(2\pi\lambda,y)=0$ near $1$. Thus
$$
       h(\lambda_*)=1,\qquad
       \kappa=h'(\lambda_*)=-2\pi f_x(x_*,1)/f_y(x_*,1)>0,\qquad
       \sigma=1-\lambda_*\kappa>0
$$
by LagTransition (5). The rational search interval contains $\lambda_* n$ in its interior by $2/7<x_*^2<1/3$.

For the next four sections suppose $\ell/n\to\lambda_*$. In the strip coordinate $p(u)=b-1/(4u^2)=\Psi(w)$ use the variable
$$
          v=-4\pi^2 u^2/n^2=\frac{\pi^2}{n^2(\Psi(w)-b)} .
$$
Write the amplitude $D_n$ also as a function of $w$. By [LagProfile (1)](LagProfile.md#1-the-attracting-side) it has the exact factorization
$$
        D_n(w)=(y_n^2-v)V_n(v)                                      \tag{2}
$$
on a fixed thin complex neighborhood of $[0,1]$ in $v$, with $y_n>0$, $y_n\to1$ and $V_n$ nonzero with bounded analytic logarithm, real on the real segment. Indeed write $\ell\pm u=\ell\pm i n\sqrt v/(2\pi)$ in the formula for $D_n$. Evenness removes the root choice, and the functions converge locally uniformly to the holomorphic extension of $f(x_*,\sqrt v)/f(x_*,0)$.
The limit has a simple zero at $1$ and is strictly positive on $[0,1)$. Rouché's theorem and real symmetry give (2), with the quotient converging on a slightly smaller neighborhood. Holomorphic dependence also holds in $\ell/n$ near $\lambda_*$, with a complex zero when necessary. In particular
$$
       n y_n=N h(\ell/N)+O(1),\qquad
                    \frac{d(n y_n)}{d\ell}=\kappa+o(1) .            \tag{3}
$$
For the first formula, the numerator in the zero equation after multiplying by $-N/2$ is $f(2\pi\ell/N,ny_n/N)+O(1/n)$ by LagProfile (1). For the derivative use local analytic convergence and simplicity.

Let
$$
    c_0=b+\frac{\pi^2}{n^2 y_n^2},\qquad
    R=\Phi(c_0),\qquad H=d\log R,\qquad \Phi=\Psi^{-1}.
$$
This $H$ is a rescaled exterior height, distinct from the function $H_n$ of LagProfile. By (2) there,
$$
          H\asymp 2^{n-ny_n}=\exp(o(n)).
$$
In particular for $\ell=\lambda_* n+\Delta$, $\Delta=O(\log n)$,
$$
         \log H=-(\log 2)(\sigma\log n+\kappa\Delta)+O(1).           \tag{4}
$$
On $|w|\ge\exp(1/d)$ the variable $v$ approaches the segment $[0,1]$ uniformly in distance by the strip bound and LagProfile (3). Thus $R$ is the only possible zero in this part of the exterior.

## 2. The size of derivatives on the real ray

For small $\epsilon>0$ we have
$$
                 \operatorname{dist}(b+\epsilon^2,M)\asymp\epsilon^3 .
$$
For the upper bound use the main cardioid at radius $\epsilon^2$ about $b$, at angle $2\arcsin\epsilon$. For the lower bound, follow the real iteration $s_{-1}=-1/2$, $s_{j+1}=s_j+a_j$, $a_j=s_j^2+\epsilon^2$ until the first $s_J\ge3$. Then $J=O(1/\epsilon)$ by LagProfile §2, $\sum_{j<J}a_j=O(1)$ and
$$
           a_{j+1}/a_j=(1+s_j)^2+\epsilon^2\ge1/4.
$$
A complex displacement in parameter of size at most $\delta\epsilon^3$ changes the orbit. Denote the modulus of its change divided by $a_j$ by $e_j$. Since $0\le1+2s_j\le a_{j+1}/a_j$ we have
$$
              e_{j+1}\le e_j+4 a_j e_j^2+\delta\epsilon^3/a_{j+1}.
$$
The sum of $\epsilon^3/a_{j+1}$ up to the exit is bounded by $(J+1)\epsilon=O(1)$. Starting with $e_{-1}=0$ a bootstrap gives $e_j\le C\delta$ through the exit for fixed sufficiently small $\delta$. Indeed take $C$ larger than twice the bound for that sum, then choose $\delta$ so the total of the quadratic terms with this bound is at most $C\delta/2$. All exit values still escape.

Use $c(t)=\Psi(e^{t/d})$ on the positive real axis and write
$$
         Q(t)=n^3 t c'(t),\qquad
         B(t)=n t\frac{d}{dt}D_n(e^{t/d}).
$$
For $|\log t|=o(n)$ we have $c(t)=b+(\pi^2+o(1))/n^2$ by LagProfile (2). The quarter theorem applied to both charts shows that $(e^{t/d}-1)\Psi'(e^{t/d})$ is comparable to the distance to $M$, hence to $n^{-3}$. Differentiating (2) in $v$ and using $dv/dc=-n^2 v^2/\pi^2$ gives
$$
        Q(t)\asymp1,\qquad
        B(t)=\left(\frac{-f_y(x_*,1)}{2\pi^2 f(x_*,0)}+o(1)\right)
                       Q(t)\asymp1 .                               \tag{5}
$$
The estimates apply uniformly whenever the indicated bound on $|\log t|$ is uniform. At $t=H$ we abbreviate $Q=Q(H)$, $B=B(H)$. Differentiating $c(H)=c_0$ with respect to the lag using (3) now gives
$$
              \frac{dH}{d\ell}=-(2\pi^2\kappa+o(1))H/Q .             \tag{6}
$$
If $t/H\to1$, then $Q(t)/Q\to1$ by local distortion on a disk about $R$ of radius comparable to $R-1$. The corresponding ratio of $B$ values tends to one by (5).

## 3. One cut in the coefficient calculation

For bounded $H$, $A_n(\ell)\to a$. To see this use the proof of LagProfile §4 with the enlarged radius $\exp(C/d)$ for a sufficiently large fixed $C>2\sup H+2$. The factor $y_n^2-v$ in (2) is $(y_n^2)(\Psi(w)-c_0)/(\Psi(w)-b)$. On that exterior $|\Psi(w)-c_0|\gtrsim n^{-3}$ by the quarter theorem at $R$ on the disk of radius $(R-1)/2$ and (5). Thus the factor has modulus $\gtrsim1/n$ when $|\Psi(w)-b|\lesssim n^{-2}$, and for sufficiently large multiples of $n^{-2}$ in the denominator it is already separated from zero. Its argument has absolute value at most $\pi$. Indeed $\Psi$ preserves the upper and lower halves by univalence and real symmetry, and the real ratio is negative only on $(1,R)$. This proves the logarithm bounds of LagProfile, including the small-strip-variable bound by the same Cauchy estimate. The change from $r^k\le e$ to $r^k\le e^C$ is harmless.

Now suppose $H\to\infty$. Choose $r=\exp(t_0/d)$ with $1<t_0<2$, and cut the logarithm of $D_n$ along $[r,R]$ on $|w|\ge r$. The factorization (2) gives arguments $+\pi$ and $-\pi$ on the upper and lower lips. Put $\alpha=k/d$. Deforming the coefficient contour gives
$$
 \begin{aligned}
    z_{k,\ell}-b_k&=I_k+J_k,\\
   I_k&=-\frac1{2\pi i d}\int_{|w|=r} w^k\Psi'(w)
                             \frac{D_n(w)^\alpha-1}{\alpha}\,dw,\\
   J_k&=\frac{\sin(\pi\alpha)}{\pi k n^3}
         \int_{t_0}^H e^{\alpha t} Q(t)
            \left(\frac1n\int_t^H B(s)\frac{ds}{s}\right)^\alpha
                                   \frac{dt}{t}>0 .                 \tag{7}
 \end{aligned}
$$
Here $b_k=[w^{-k}]\Psi$. The upper lip is traversed from $R$ to $r$ in a positive circuit of the slit. The minus sign in the coefficient formula therefore gives a positive integral. We used $w=e^{t/d}$ along the slit and integrated (5) from the zero.

We can choose $t_0$ with
$$
                         \sum_{k\le d-2} k |I_k|^2=o(1).             \tag{8}
$$
On the annulus of candidate circles the same bounds on $\log D_n$ hold on both sides of the cut as for bounded $H$ above. Indeed $|w-R|\ge(R-1)/2$ there eventually. Write $L=\log D_n$. As in the proof of LagProfile §4, for any fixed $1<s<5/2$,
$$
    \int_{\exp(1/d)<|w|<\exp(2/d)}
                  |\Psi'|^2(e^{s|L|}-1)^2\,dm=o(1).
$$
Use $|\Re u|\le1/2$ and $|u|\gtrsim n$ only on a physical set of area $O(n^{-5})$ there. On the rest use dominated convergence with the bound for $|u|\le\epsilon n$.
Some circle therefore has angular integral $o(d)$. On this circle expand $(D_n^\alpha-1)/\alpha=\sum_{j\ge1}\alpha^{j-1}L^j/j!$. For each $j$ apply angular Parseval to $\Psi' L^j/j!$, whose angular norm is $s^{-j}o(\sqrt d)$ by the same bound. The factors $r^{k+1}\sqrt k/d$ are $O(d^{-1/2})$. Summing the norm bounds over $j$ gives (8).

## 4. The energy of the cut

For $H\ge2\log n$ define
$$
        T=H-\log(nH)+\log B,\qquad
        E=\frac{Q^2 e^{2T}}{4 n^6 H^2 T^3}.
$$
For $H<2\log n$ define $E=0$. Then, as long as $\ell/n\to\lambda_*$,
$$
         \boxed{\displaystyle A_n(\ell)=a-E+o(1+E).}                \tag{9}
$$
In the larger range $T\asymp H$ and $E\asymp e^{2H}/(n^8 H^7)$. In particular if
$$
       H=4\log n+\tfrac72\log\log n+w,\qquad w=O(1),
$$
then
$$
                 E=(1+o(1))\frac{Q^2 B^2}{4\cdot4^4\cdot3^3}
                               e^{2w}.                             \tag{10}
$$
The bounded factors $Q$ and $B$ need no individual limits here.

To prove (9) it remains to consider $H\to\infty$. By (5), (7), and $\sin(\pi\alpha)/k\le\pi/d$, for $0<\beta\le1$
$$
       \sum_{k/d\le\beta} k J_k^2
            \lesssim n^{-6}\log^4(2H)
                         \exp(2\beta\max(H-\log n,0)).             \tag{11}
$$
Indeed replace the inner integral without $1/n$ by $O(\log H)$ and bound the exponential by its value at $H$. Throughout the note sums over $k$ are restricted to $1\le k\le d-2$. This proves vanishing cut energy below $2\log n$.

For $H\ge2\log n$ and $1/2\le\alpha<1$ we have uniformly
$$
       J_k=(1+o(1))\frac{Q}{n^3 H}
             \frac{\sin(\pi\alpha)}{\pi k} e^{\alpha T}
                     \frac{\Gamma(1+\alpha)}{\alpha^{1+\alpha}} .   \tag{12}
$$
Put $v=H-t$. For $v$ in a fixed bounded interval, $Q(t)/Q\to1$ and
$\int_t^H B(s)\,ds/s=(1+o(1))Bv/H$ uniformly, by (5) and distortion. After scaling out $Q e^{\alpha T}/H$, the integrand in (7) tends to $e^{-\alpha v}v^\alpha$ in the sense of a uniform difference there. For $0\le v\le H/2$ it is dominated by $C(1+v)e^{-v/2}$. For $v\ge H/2$ its integral is $O(H^2\log^2(2H)e^{-H/4})$. This proves (12).

Squaring and summing in this upper half gives a factor $Q^2/(n^6 H^2)$ times
$$
     (1+o(1))\frac1d\sum_{k/d\ge1/2}
          \frac{e^{2\alpha T}}\alpha
           \left(\frac{\sin(\pi\alpha)}\pi
                       \frac{\Gamma(1+\alpha)}{\alpha^{1+\alpha}}\right)^2
                   \sim\frac{e^{2T}}{4 T^3}.
$$
Indeed the prefactor of the exponential divided by $(1-\alpha)^2$ extends continuously with value one at $1$. In $u=T(1-\alpha)$ the mesh $T/d$ tends to zero and the remaining integral is $\int_0^\infty u^2e^{-2u}du=1/4$. A constant multiple of $u^2 e^{-2u}$ controls the tails of the Riemann sums.

The ratio of the low-frequency bound (11) for $\beta=1/2$ to $E$ is $O(nH^7\log^4(2H)e^{-H})=o(1)$ uniformly for $H\ge2\log n$. Thus the energy is $(1+o(1))E$ and the cross term with $b_k$ is $o(\sqrt E)$, by splitting at $d/2$ and using $\sum_{k\ge d/2}k|b_k|^2\to0$. Together with (8) and the area theorem this proves (9). It applies to arbitrary sequences by taking subsequences with bounded $H$ or $H\to\infty$.

## 5. The local shape and the derivative formula

The proofs of [LagTransition (1)](LagTransition.md#1-statement) off the threshold use only positivity and analytic estimates in the real shift, and hold unchanged for real $\ell>1$. For large $n$ the function $A_n$ is therefore negative at $n/13$ and positive at $n/10$, since $a\ge3/8$ from the main cardioid. In particular it has a zero. Choose any sequence of real shifts $\ell$ in that interval with $A_n(\ell)$ in a fixed compact subinterval of $(-\infty,a)$. The off-threshold result forces $\ell/n\to\lambda_*$. By (9), $E$ stays bounded above and away from zero. Its comparison with $e^{2H}/(n^8 H^7)$ forces
$$
                   H=4\log n+\tfrac72\log\log n+O(1).               \tag{13}
$$
Indeed first $H\asymp\log n$, and substitution gives (13). From (3) this implies $\ell-\lambda_* n=O(\log n)$ by the positive derivative of $h$ and $n y_n-n=O(\log\log n)$. Then (4) gives
$$
     \ell=\lambda_*n-\frac{\sigma}{\kappa}\log n
             -\frac{\log\log n}{\kappa\log 2}+O(1).
$$
For bounded real $z$, putting $q=A_n(\ell)$, we claim that
$$
       A_n\left(\ell+\frac z{\log n}\right)
          =a-(a-q)\exp(-\gamma_n z)+o(1),\qquad
            \gamma_n=\frac{16\pi^2\kappa}{Q}\asymp1 .               \tag{14}
$$
Indeed the logarithmic derivative in (6) is bounded, so over this interval $H$ changes by $O(1)$ and the ratios of both $Q$ and $B$ to their starting values tend to one by (5) and distortion. Integrating (6) again gives a change in $H$ of $-8\pi^2\kappa z/Q+o(1)$. Now use (9) and (10). The error is uniform on each compact real $z$ interval.

To differentiate (14) we give a complex bound. For $|z|\le K$ fixed complex, the denominator $H_n(\ell+z/\log n)$ stays nonzero by LagProfile (1). The simple zero in (2) changes by $O_K(1/(n\log n))$ in $v$. The physical zero therefore changes by $O_K(n^{-3}/\log n)$, smaller than its distance to $M$ by §2. The corresponding exterior zero $R_z$ satisfies
$$
                 |R_z-R|\lesssim_K (R-1)/\log n\lesssim_K 1/d
$$
by inverse distortion and (13). It is the only zero outside $\exp(1/d)$ by (2).

For the perturbed amplitude $D_{n,z}$ use a cut along the ray to $R_z$. The logarithm has bounded imaginary part off this cut on $|w|\ge\exp(1/d)$. To see this divide $D_{n,z}$ by $1-R_z/w$. Outside $|w-R|<(R-1)/4$, the quotient differs from its unperturbed counterpart by a relative $O_K(1/\log n)$ by (2), since $|y_n^2-v|\gtrsim1/n$ there by the quarter theorem as in §3. This comparison extends through the disk by the maximum principle after removing the zeros. The original quotient has a logarithm with bounded imaginary part since the logarithms of $D_n$ and $1-R/w$ have the same cut and bounded arguments.

The bound $\log n+O_K(1)$ for the modulus of the logarithm on the inner annulus still holds. So does $|\log D_{n,z}|\lesssim |u|^2/n^2$ for sufficiently small $|u|/n$ there. For the latter, during the perturbation from $0$ to $z$, the cut points with $|w|\ge\exp(1/d)$ have arguments $O_K(1/d)$ and satisfy $|\Psi(w)-b|\asymp n^{-2}$, as shown just below. Thus for small $|u|/n$ the small logarithm cannot change sheets. The same circle selection as for (8) now applies.

Indeed write $w=e^{t/d+i\arg R_z}$ on the new cut. Here $1\le t\le H_z=d\log|R_z|=H+O_K(1)$. Distortion on a bounded number of disks of radii comparable to $t/d$ along the small arc from $e^{t/d}$ gives
$$
       |\partial_t\Psi(w)|\lesssim_K\frac1{n^3t},\qquad
       |\Psi(w)-c(t)|\lesssim_K n^{-3}.
$$
This uses (5), and proves the stated location of the cut. By (2) it follows that $|\partial_t D_{n,z}|\lesssim_K1/(nt)$ on the cut. Integration from $H_z$ gives $|D_{n,z}|\lesssim_K n^{-1}\log(H_z/t)$. The power jump has modulus $2|\sin(\pi\alpha)|\,|D_{n,z}|^\alpha$ since the zero is simple.

Thus (11) holds as an upper bound with $H_z$. In the upper half of the block, repeating the majorant argument in (12) gives
$$
       |J_k(z)|\lesssim_K\frac{1-\alpha}{k n^3 H_z}
               \exp\big(\alpha (H_z-\log(nH_z))\big).
$$
Its energy is bounded by the same Riemann-sum estimate and (13). We have proved that $\sum k|z_{k,\ell+z/\log n}|^2$ is locally bounded, hence so is the holomorphic expression $A_n(\ell+z/\log n)$.

Every subsequence has a further subsequence on which both $q$ and $\gamma_n$ converge, with $\lim\gamma_n>0$. By normality and uniqueness from real values, (14) therefore holds with any fixed number of derivatives, with errors tending uniformly to zero on compact $z$ disks. In particular at any such lag
$$
               A_n(\ell)-\frac{A_n'(\ell)^2}{A_n''(\ell)}
                         \longrightarrow a .
$$
All zeros in our search interval are simple with positive derivative for sufficiently large $n$, since (14) with $q=0$ gives this along any sequence of zeros. There cannot be two consecutive simple upward crossings of a continuous real function without a zero between them. The function is rational, its endpoints have opposite signs, and it has no poles in the interval. This proves uniqueness and (1).

## 6. Three rational evaluations

The derivative and root search can both be avoided. In $[n/13,n/10]$ take any $\ell$ on the grid $\mathbb Z/n$ with $-1<A_n(\ell)<0$. Such a point exists for all large $n$. In fact the grid point immediately below the zero, strictly below if the zero itself is a grid point, has negative value by uniqueness. Its distance from the zero is at most $1/n$, so its value tends to zero by (14).

Let $m$ be the integer with $2^m\le n<2^{m+1}$, and set
$$
         q=A_n(\ell),\qquad q_\pm=A_n(\ell\pm 1/m).
$$
Then
$$
            \boxed{\displaystyle
                a=\lim_n\frac{q_+q_--q^2}{q_++q_--2q}.}             \tag{15}
$$
Indeed $(\log n)/m\to\log 2$, so (14) gives
$q_\pm=a-(a-q)e^{\mp t_n}+o(1)$ with $t_n=\gamma_n(\log n)/m$ bounded above and bounded away from zero. Thus $(a-q_+)(a-q_-)=(a-q)^2+o(1)$, and $q_++q_--2q=-2(a-q)(\cosh t_n-1)+o(1)$ is separated from zero. This proves (15) using only uniform convergence on real intervals once a grid point has been selected. Even its existence follows without differentiability by applying the intermediate value theorem at level $-1/2$ and rounding to the grid in (14).

## 7. What local information leaves undetermined

The factor $a$ in (14) comes from the original Laurent norm. The following comparison makes this separation exact. Fix an integer $m\ge2$ as large as desired and perturb the coordinate for taking residues by
$$
          W_s(c)=c+s\frac{(c-b)^m}{c^{m+1}},\qquad s\in\mathbb R .
$$
Since $M$ contains the open disk of radius $1/4$ about zero, the map $W_s$ is univalent off $M$ for sufficiently small $|s|$. Indeed the perturbation divided by $s$ is a polynomial in $1/c$ with bounded difference quotients for $|c|\ge1/4$. Thus $\Psi_s=W_s\circ\Psi$ parametrizes the exterior of a compact set with normalized area
$$
         a_s=1-\sum_{k\ge1}k([w^{-k}]\Psi_s)^2 .
$$
This strictly concave quadratic varies with $s$, since the added Laurent function has a nonzero coefficient at $w^{-1}$. Finiteness of its squared norm also follows by subtracting two maps of finite norm.

Keep the **same** $D_n(w)$ throughout, but replace $z_{k,\ell}$ by
$$
        -\frac1k[w^{-k-1}]\Psi_s'(w) D_n(w)^{k/d}.
$$
Then (9) holds with $a_s$ in place of $a$ and the same $E$. Indeed the constant Laurent norm becomes $1-a_s$. The integral on the inner circle includes the extra bounded factor $W_s'(\Psi(w))$. On the cut that factor is uniformly $1+o(1)$ because $c(t)\to b$ uniformly there and $W_s'(b)=1$. Since the unperturbed integrand of $J_k$ is positive, every such integral changes by at most $o(1)$ times its original size.

Thus the zero of the amplitude, the dominant cut energy and arbitrarily many derivatives of $W_s$ at the cusp can all be shared while the level needed for (1) varies. The perturbed residues do not come from the quadratic uniformization in the original physical coordinate. An argument using that global condition could still determine the level. The local asymptotics alone leave it free.

## 8. A formula for the loss from a few orbit values

There is no need to know the exterior map to measure the loss near the zero in (1). At any real shift with $\ell/n\to\lambda_*$ and (13), take $C=c_0$ from §1. Thus $C$ is the real zero with $n^2(C-b)\to\pi^2$ of the rational function
$$
    K_\ell(c)=\frac{H_n(\ell+u)+H_n(\ell-u)}{2H_n(\ell)},
    \qquad u^2=-\frac1{4(c-b)} .
$$
It is unique in a sufficiently small fixed neighborhood in the scaled variable by (2). Define
$$
       Y=P_n(C),\quad Z=P_n'(C),\quad U=K_\ell'(C),\qquad
                       h_n=\sum_{j=1}^n\frac1j .
$$
We obtain
$$
        \boxed{\displaystyle
           a=A_n(\ell)+\frac{U^2 Y^6}{108h_n^3 Z^4}+o(1).}           \tag{16}
$$
In particular taking $\ell=\ell_n$ leaves only the displayed quotient on the right. The selection of $\ell_n$ still depends on all coefficients.

Indeed $P_n(\Psi(w))-w^d$ has modulus at most three on the exterior by [SlitTrace §2](SlitTrace.md#2-roots-on-a-moving-annulus). Apply this with $w=e^{t/d}$ in $\Re t>0$ and use Cauchy's estimate at $H$. Then
$$
       Y=e^H+O(1),\qquad Z c'(H)=e^H+O(1/H),\qquad U c'(H)=B/(nH).
$$
Substituting $c'(H)=Q/(n^3 H)$ gives
$$
       E=\frac{Q^2 B^2 e^{2H}}{4n^8 H^4 T^3}
           =(1+o(1))\frac{U^2Y^6}{4T^3 Z^4} .
$$
By (13) we have $T/(3h_n)\to1$, proving (16). In the same way the right-hand quotient at any fixed level $A_n(\ell)=q<a$ tends to $a-q$. Thus just knowing the scale (13) allows a range of limiting losses.
