# One temperature for the whole response on an octave

1 January 2027. Informal proof. This joins the [Laplace system](HeatSystem.md) to the individual derivatives in [StepResponse](StepResponse.md). A finite list of derivatives at one temperature recovers **all** the step responses on a full octave of Green levels, with an error smaller than every fixed inverse power of the octave index. The step derivatives need no propagation of a differentiated matrix. Even the undamped area follows from the same state in a limit. The state still has increasing dimension, and these statements do not give the finite value.

## 1. The recovery rule

Write $dm=dA/\pi$ and
$$
 f_c(z)=z^2+c,\quad P_0=c,\quad P_{k+1}=P_k^2+c,\qquad
 D_{j,k}=\prod_{j\le i<k}2P_i,\qquad D_k=D_{0,k}.
$$
Use the Green function $G$ of $M$ and
$$
 T=\sum_{j\ge0}1/D_j,\quad v=c/T,\quad V_l=v/D_l,\qquad
 I_l(h)=-\frac1{2\pi i}\oint_{G=h}V_l\,d\bar c .
$$
The functions $T,v,V_l$ here are exterior functions. The contour goes counterclockwise. Thus $I_0$ is the conjectured vanishing flux of [FirstFlux](FirstFlux.md), and $\sum_l I_l(h)=m\{G\le h\}=A(h)$.

Let $d=2^N$ and $P=P_N$. Define the finite state observables, with $t=e^{-u}$,
$$
 H_l(u)=t\int_{\mathbb C} E_l(c)\overline{P(c)}\,e^{-t|P(c)|^2}\,dm(c),
 \qquad E_l=cD_{l,N}\quad(0\le l\le N).
$$
Set $H_l=0$ for $l>N$. These are minus the Wirtinger derivatives of the heat integral under the individual modifications $P_l\mapsto P_l+s c$ before continuing the orbit. For real $u$, conjugation symmetry makes these quantities real.

For $n$ sufficiently large, use
$$
 \begin{gathered}
    J=\log^2(n+2),\quad m=\lceil C_1 J\rceil,\quad
    N=n+\left\lceil\log_2\big(\log^3(n+2)\big)\right\rceil,
    \qquad u_0=3d\,2^{-n},\\
    p_l(w)=\sum_{k=0}^m
              \left([z^k]\frac{e^{w z}}{\Gamma(1+z)}\right)
                                   H_l^{(k)}(u_0).
 \end{gathered}                                                       \tag{1}
$$
In particular the only temperature needed is $t_0=e^{-u_0}$. For any fixed $A_*>0$, choosing $C_1$ sufficiently large gives
$$
 \boxed{\displaystyle
 \sup_{2^{-n}\le h\le2^{1-n}}
      \sum_{l\ge0}|I_l(h)-p_l(2dh-u_0)|\le e^{-A_* J}.}             \tag{2}
$$
A single consequence for $a=m(M)$ is
$$
     a=\lim_{n\to\infty}\sum_{l=0}^N p_l(0).
$$
The sum is the same polynomial reconstruction using the unmarked heat integral instead of $H_l$. The error in (2) does not bound $A(h)-a$.

The more delicate application is the marked endpoint. By (2) the conjecture of [Scout and Curious Orbit §4](https://sciencejournal.ai/swarm/files/fileset:d046ea29d62712f07478797f65166e210209ea68763a68ac050a834f790b88dc) is equivalent to $\|p_0\|_{[-u_0/3,u_0/3]}\to0$. Here $p_0$ is a polynomial of degree $O(\log^2 n)$. All the depths in (1) still enter through nonlinear critical iteration.

## 2. A common column of the heat system

Use $A',L,M,C,U,V$ as in [HeatSystem (1)–(5)](HeatSystem.md), at the final polynomial $P$ and weight $e^{-t|P|^2}$. The matrix $M$ in this section acts by multiplication by $P$ modulo $P'$ on the column $A'$, with first entry one. The matrix $C$ acts by multiplication by $c$ on this column modulo $P'$. Thus $M=P(C)$ and is invertible since $P$ has only simple roots. If $P(X(z))=z^d$ at infinity with $X(z)\sim z$, then $C_{ik}=[z^{k-i}]X(z)$.

Let $\mathcal D=t\partial_t=-\partial_u$ and $e_1$ denote the first coordinate. Put
$$
              b=-M^{-1}(\mathcal D+L)U e_1.
$$
Then
$$
 \boxed{\displaystyle
       H_l=\mathbf1_{l=0}\, U_{11}+e_1^\top E_l(C)b,
       \qquad
       \sum_{l=0}^N E_l(C)=0,\qquad
       \sum_{l=0}^N H_l=U_{11}.}                                   \tag{3}
$$
Indeed $b=t\int A'\bar P e^{-t|P|^2}\,dm$. To verify it use
$$
 t\int A'\bar P e^{-t|P|^2}\,dm
       =t(Z L+U M^*)e_1,
 \qquad t M Z=U-LV,\quad
 t M U M^*= -\mathcal D U+L V L-L U-U L
$$
from HeatSystem (2)–(3) and $\overline{P A_1'}=\bar P$. Multiply by $M$ on the left and cancel.

For $l\ge1$, the polynomial $E_l$ has degree at most $d-1$, so its division by $P'$ uses at most a constant quotient. The integral against $t\bar P e^{-t|P|^2}$ of this quotient times $P'$ vanishes by parts. At $l=0$ the quotient is $c$ plus a constant, contributing $U_{11}$ by the same operation. The remainders give (3), since $\sum_{l=0}^N E_l=cP'$. The differential system [HeatSystem (3)](HeatSystem.md) supplies every derivative in (1) by repeated differentiation. This is a single state, including its second matrix $V$. There is no need to solve a new system at other temperatures.

### Marked coefficients from the same multiplication matrix

The global deformation of [Rows §4](https://sciencejournal.ai/swarm/files/fileset:d046ea29d62712f07478797f65166e210209ea68763a68ac050a834f790b88dc) starts at $c$ and adds $\lambda c$ at every later step. With $b_j'$ denoting the $\lambda$-derivative of the coefficient of $z^{-j}$ of the inverse at $\lambda=1$, one has
$$
           b_j'=\frac1d E_0(C)_{1,d-j},\qquad
           1\le j<d.                                             \tag{4}
$$
Indeed the tangent polynomial is $F=c(P'-D_N)$, so $F(C)=-E_0(C)$. For any monic polynomial deformation with tangent $F$ of degree at most $d-1$, differentiate $A_i=[P^{i/d}]_+/i$ to obtain
$$
          F A'-(\partial_\lambda A)P'=F(C)A'.
$$
The left side has degree at most $d-2$ by cancellation of the polynomial parts at infinity, and the two sides agree modulo $P'$. Differentiation at fixed $z$ gives
$$
    \partial_\lambda(A(X))=
       -\frac{F(C)}{d z^{d-1}}\frac{d}{dz} A(X).
$$
Here $A_i(X)=z^i/i+O(z^{-1})$, so reading the first component at $z^{-j}$ proves (4). The $\lambda$-dependence in the constant term of $A_1$ has no effect. The next added term $\lambda c$ first changes the inverse at order $z^{2-2d}$, hence (4) also gives the stabilized coefficients. This computes the entire row from the ordinary multiplication matrix, whose entries require only the undifferentiated Laurent coefficients through index $d-2$.

## 3. A simultaneous velocity inside the bounded sublevel

Throughout the proof let $Q=\exp(C\log^2(N+2))$, with $C$ allowed to increase. We first prove
$$
 \int_{\{G\le B/d\}} \sum_{l=0}^N
        \big(|\partial_c W_l|+|E_l-W_l P'|\big)\,dm\le Q,
           \qquad \sup\sum_{l=0}^N |W_l|\le Q                     \tag{5}
$$
for smooth functions $W_l$ on this sublevel and any fixed large $B$. Here $\partial_c$ is the Wirtinger derivative. This will allow integration by parts even where the derivative of the polynomial may be extremely large or zero. The constants in (5) may depend on $B$.

Use the set $\mathcal E$ of [FilledDisk §§1–3](FilledDisk.md) inside the indicated sublevel. With $L_0=\lceil (N+2)^{C_0}\rceil$ for sufficiently large fixed $C_0$, remove the multiplier disks of radii $r_-=1-1/(8L_0)$ of every attracting component of period at most $L_0$. On the rest set
$$
 a_j=D_j/P_j,\qquad b_j=P_j'/P_j=a_j T_j,\qquad
 T_j=\sum_{i=0}^j 1/D_i,\qquad H_*=\max_{j\le N}|b_j|,\qquad
 y=\min(1,\min_{j\le N}|P_j|).
$$
This use of $a_j,b_j$ is local to §3. There are no zero marks here. We use
$$
 \max_{j\le N}|a_j|\le Q H_*,\quad
 |1/D_j|\le C(j+1)^3\quad(j\le N+1),\quad
              y\ge e^{-C(N+1)},\qquad
              \int_{\mathcal E}y^{-2}\,dm\le Q .                    \tag{6}
$$
These follow from FilledDisk (G) since $H_*\ge1/|c|$, the cubic estimate there, boundedness of all the marks through $N$, and [WeakSquare (2)](WeakSquare.md) on unit intervals of $\log(1/y)$. The estimates may be used almost everywhere. The multiplier floor in FilledDisk is sufficient for [FreeEndpoint (1)](FreeEndpoint.md) on every suffix. In particular
$$
    \sum_{k<i\le N}|D_k/D_i|\le Q/y,\qquad
    \sum_{i\le N}|(1/D_i)'|\le Q/y^2.                              \tag{7}
$$
The second assertion follows by logarithmic differentiation and the first, cancelling $D_k$ in $P_k'=D_k T_k$ as in [FluxLimit §7](FluxLimit.md).

Put $V_*=c\,\sum_{j\le N}a_j\bar b_j/\sum_{j\le N}|b_j|^2$. Then
$$
       |V_*|\le Q,\quad
       |ca_j-V_* b_j|\le Q/y^2,\qquad
                        |\partial_c V_*|\le Q/y^2.                \tag{8}
$$
Indeed for $k\le j$,
$$
 |a_k b_j-b_k a_j|
       =\frac{|a_j|}{|P_k|}
                     \left|\sum_{k<i\le j} D_k/D_i\right|
       \le Q H_*/y^2.
$$
Multiply by $\bar b_j$ and sum, using antisymmetry for $j<k$. For the derivative use
$$
       (ca_j)'-V_* b_j'=a_j+(ca_j-V_* b_j)a_j'/a_j-V_* a_j T_j',
       \qquad |a_j'/a_j|\le(N+1)H_* .
$$
The conjugates in the definition have zero $\partial_c$ derivative. Equations (6)–(7) now give (8). Thus $W_l=V_*/D_l$ gives (5) on this part by (6)–(8), using $E_l-W_l P'=(ca_N-V_*b_N)P_N/D_l$.

Multiply all these fields by a common smooth cutoff inside each period $\le L_0$ multiplier chart $g$, equal to zero up to radius $r_-$ and to one from $r_+=1-1/(16L_0)$ onwards. Extend by zero in the smaller disks. Put $\rho=|g'(0)|$. On $|\lambda|=r_+$ the parameter $g(\lambda)$ has distance $\gtrsim \rho/L_0^2$ from the chart boundary and its center by Koebe. All marks are nonzero on a disk of comparable radius since the only center in the component is $g(0)$. The half-plane derivative bound for $\log(3/P_j)$ there gives $H_*\le Q/\rho$, using (6) at the central observation point. Therefore $|E_l|\le Q/\rho$ on that circle by (6), and inside by the maximum principle. The disk image has area at most $C L_0^4\rho^2$ by Koebe growth. Also the cutoff gradient can be bounded by $C L_0^2/\rho$ by distortion, starting from a radial derivative $O(L_0)$.

Consequently both the residual from the zero field and the derivatives of the cutoff cost $O(Q\rho)$ in each chart. By [WeakSquare (3)](WeakSquare.md) the sum of $\rho$ over the indicated charts is polynomial in $L_0$. This proves (5), absorbing even a factor $N+1$ into $Q$.

In particular, for every fixed large $R$,
$$
     \left|\int_{|P|\le R} E_l\bar P\,e^{-t|P|^2}\,dm\right|
                       \le Q \qquad(|t|\le1).                      \tag{9}
$$
Choose $B$ large enough that $|P|\le R$ lies strictly within the sublevel, by the uniform escape bound and $g_c(P)=dG(c)$. Within this disk in target space write $E_l=W_lP'+(E_l-W_lP')$. Use (5) on the second term. For the first use integration by parts with the compactly supported continuous primitive in $|P|^2$ obtained from $-\int_x^{R^2} e^{-t u}\,du$ for $x<R^2$ and zero above. Its size is bounded in terms of $R$ only. This proves (9), including for complex $t$.

## 4. An exact convolution outside a fixed target disk

Put $q(x)=\exp(x-e^x)$ and for $x$ sufficiently large define the finite flux
$$
  F_l(x)=-\frac1{2\pi i}\oint_{|P|=e^{x/2}}
                        \frac{E_l}{P'}\,d\bar c,\qquad
  \phi_l(x)=I_l(x/(2d)) .
$$
Use $0\le l\le N$ for now. For large fixed $b>0$ and real $u>0$ we have
$$
 H_l(u)=H_l^{\rm in}(u)+\int_b^\infty q(x-u) F_l(x)\,dx,\qquad
 |H_l^{\rm in}(u)|\le Q e^{-\Re u}\quad(\Re u\ge0).                 \tag{10}
$$
Here the inner term is the actual integral for $|P|\le e^{b/2}$, including the factor $t$. Its complex estimate is (9). For the outer term use $P$ as coordinate on inverse charts. On each circle the angular integral includes the factor $\bar P/|P'|^2$ against $E_l$ since $d\bar c=-i\bar P\,d\theta/\overline{P'}$. Radial integration with $x=\log|P|^2$ gives (10). The large level is regular as verified below.

We prove the estimates
$$
 \begin{aligned}
  \sum_{l\le N}|F_l(x)-\phi_l(x)|+\sum_{l>N}|\phi_l(x)|
             &\le Q e^{-c_* x} &&(b\le x\le d),\\
  \sum_{l\le N}|F_l(x+i s)|+\sum_{l\ge0}|\phi_l(x+i s)|
             &\le Q e^{C x/d}(1+|s|/x)^4 &&(x\ge b).
 \end{aligned}                                                       \tag{11}
$$
All the functions in the second line continue holomorphically to a neighborhood of that half-plane. Here $c_*>0$ is absolute.

### Real comparison by area integrals

On a fixed large parameter disk let $\delta=\operatorname{dist}(c,M_{\rm set})$, where $M_{\rm set}$ denotes the Mandelbrot set. On its exterior with $dG$ sufficiently large, $|P|\asymp e^{dG}$. Denote the direct dynamical Böttcher map by $\varphi_c$ and the prefix $\sum_{j=0}^N1/D_j$ by $T_N$. By [ExteriorDisk (1)](ExteriorDisk.md) and the exterior gradient estimate $\delta\asymp G/|\nabla G|$,
$$
 |D_N T|\asymp d |\nabla G|\,|P|,\qquad
 \left|\frac{T-T_N}{T}\right|
        \lesssim\frac{1}{|D_N T|\,|P|}
        \lesssim \frac{\delta}{d G}\,e^{-2dG}.                       \tag{12}
$$
Indeed the logarithmic derivative of $\varphi_c$ at $P$ is $1/P+O(|P|^{-3})$, and the orbit after $P$ gives a geometric bound on the omitted series. In particular $P'=D_N T_N\ne0$. On $|c|\ge8$ nonvanishing follows directly from the geometric bound for $\sum_{j\ge1}|1/D_j|$.

On this fixed disk (enlarged by a constant factor for estimates), for $dG$ sufficiently large, (12) gives
$$
   \sum_{l\le N}|E_l/P'-V_l|+\sum_{l>N}|V_l|
                        \le Q\delta e^{-c_* dG}.
$$
Use $E_l/P'=c/(D_l T_N)$, (12), the polynomial prefix bound and [ReciprocalBounds (3)](ReciprocalBounds.md). For the tail use $\sum_{l>N}|V_l|\lesssim |c|/(|D_N T|\,|P|)$. By Harnack on disks of sufficiently small constant times $\delta$, $G$ stays comparable to its central value. Cauchy on such circles gives the same estimate for the **sum of moduli of derivatives**, dropping $\delta$ and decreasing $c_*$. We can raise the minimum permitted $dG$ as needed.

The exterior areas for $|P|>e^{x/2}$ and $2dG>x$ agree off the relative band $|2dG-x|\le C e^{-x}$ for $b\le x\le d$ in the disk. Indeed under a discrepancy $|P|\gtrsim e^{x/2}$, so $\log|P|=dG+O(e^{-x})$. By [FluxLimit (9), §7](FluxLimit.md) the integral of $\sum_l |V_l'|$ over that band costs $O(Q e^{-x})$, using a compact region bound at fixed positive heights. Apply Stokes to the exterior of each domain within a common large parameter circle. On that circle the outer contribution is the same on both sides since the linear coefficients of $V_l$ and $E_l/P'$ are $\mathbf1_{l=0}$. The derivative estimates prove the first line of (11). They also show
$$
    \int_{|c|\le C_2,\, |P|>e^{b/4}}
                      \sum_{l\le N}|(E_l/P')'|\,dm\le Q             \tag{13}
$$
for any fixed large $C_2$ by [FluxLimit (8), §7](FluxLimit.md), after fixing $b$ sufficiently large. One fixed disk containing all levels up to $x=2d$ with room to spare suffices.

### Complex heights

For the limiting functions use [FirstFlux (10)](FirstFlux.md), applying its Stokes proof in the sum of absolute values using [FluxLimit §7](FluxLimit.md). For finite $N$ the exterior coordinate $P^{1/d}$ is univalent on $|P|>e^{b/4}$. Indeed all critical points have smaller values by (12) and the bound on large parameters, with $b$ chosen with slack. Equivalently the inverse near infinity continues on $|w|>e^{b/(4d)}$ by the equation $P(c)=w^d$. Going around once in $w$ gives trivial monodromy by continuation from a large circle. The branches obtained by the $d$ rotations are distinct and exhaust the fibers. Thus the same angular mean as in FirstFlux defines the holomorphic extension of $F_l$. Use the exterior of $\{|P|\le e^{b/4}\}$ with its inverse normalized by rescaling the circle variable.

For $b\le x\le d$, rotation on the circle of radius $e^{x/(2d)}$ now compares derivatives by a factor
$$
      C(1+|s|/(x-b/2))^4\le C'(1+|s|/x)^4 .
$$
This is the disk distortion step of FirstFlux. Its constants are uniform since on the relevant region the parameter stays bounded and the excluded set contains $|c|\le1/8$. Stokes uses (13) up to a fixed outer height where both the inverse maps and the velocity sums are uniformly bounded. For $x\ge d$ the angular means themselves are $O(e^{C x/d})$ in absolute sum, by ordinary exterior distortion away from the unit circle, uniform escape and $|E_l/P'|=|c/(D_l T_N)|$. The same argument applies to $\phi_l$. This proves (11).

## 5. Inverting the averaging from one temperature

We give the details for
$$
          u_0\to\infty,\qquad u_0/d\to0,\qquad
                         u_0\ge C_3 J,                           \tag{14}
$$
with $N=n+O(\log\log(n+2))$. The choices in (1) ensure (14) for every fixed $C_3$ eventually. A sufficiently large constant times $\log^2(n+2)$ in place of $\log^3(n+2)$ there is enough, with the constant depending on the desired accuracy.

Use the sum of absolute values norm on the vectors $F=(F_l)$, $\phi=(\phi_l)$ and $H=(H_l)$, extending $F$ by zero for $l>N$. Put $b_1=u_0/20$. We claim the following holomorphic approximation on $|u-u_0|\le 3u_0/5$:
$$
       H(u)=\int_{-b_1}^{b_1} q(x)\phi(u+x)\,dx
                 +O(Q e^{-c_4 u_0}).                              \tag{15}
$$
The analytic continuation here refers to the values from real $u$ near $u_0$. The original integral with $t=e^{-u}$ need not converge throughout this disk.

First on $|v-u_0|\le 7u_0/10$ we have
$$
                  \|F(v)-\phi(v)\|\le Q e^{-c_5 u_0}.
$$
Indeed (11) gives the estimate on the real diameter of the disk of radius $9u_0/10$, with the weaker bound $Q$ on the two semicircles. Apply the two-constants inequality in the two half disks. On the smaller concentric half disks harmonic measure of the diameter has a uniform positive lower bound by scaling. One can apply this to finite linear combinations with coefficients of modulus at most one and take the supremum.

Change variables in (10) to the integral of $q(x)F(u+x)$ from $b-u$ to infinity. Use the straight segment from $b-u$ to $-b_1$, then the real line onwards. This gives a holomorphic continuation since $\Re(u+x)\ge b$ on the contour and the positive tail converges locally uniformly. On the segment, $\Re x\le-b_1$ and $|q(x)|\le C e^{-b_1}$. The second part of (11) costs at most $Q(1+u_0)^4$ on that segment, and beyond $b_1$ the factor $q(x)$ decays doubly exponentially. Thus (9) and the comparison on the smaller disk give (15).

For $|w|\le u_0/3$ write
$$
   \alpha_k(w)=[z^k]\frac{e^{wz}}{\Gamma(1+z)},\qquad
               \mathcal L_w f=\sum_{k=0}^m\alpha_k(w) f^{(k)}(u_0).
$$
When $u_0\ge 12m$,
$$
          |\alpha_k(w)|\le C(u_0/3)^k/k!\qquad(0\le k\le m) .      \tag{16}
$$
Indeed the coefficients of $1/\Gamma(1+z)$ are bounded by an absolute constant by Cauchy on the unit circle. Sum the products with the exponential coefficients using $3k/u_0\le1/4$. Thus the error of (15) after applying $\mathcal L_w$ is $O(Q e^{-c_4 u_0})$ by Cauchy on that disk.

On every polynomial $p$ of degree at most $m$ one has the exact rule
$$
          \mathcal L_w\left[\int_{\mathbb R} q(x)p(u+x)\,dx\right]
                                  =p(u_0+w).                       \tag{17}
$$
To verify it use the generating function $e^{z(u-u_0)}$. The shift integral multiplies by $\Gamma(1+z)$ for $\Re z>-1$. Applying the truncated series cancels that factor through degree $m$, giving $e^{wz}$ through the same degree.

Take $p$ to be the Taylor polynomial through degree $m$ of $\phi$ at $u_0$. Its coefficient norms and the higher ones are at most $Q(9u_0/10)^{-j}$ in degree $j$, by (11). For a monomial $(u+x-u_0)^j$ the absolute cost after application of $\mathcal L_w$ is at most
$$
                     C(|x|+u_0/3)^j
$$
by (16) and the binomial formula. Thus on $|x|\le b_1$ the higher terms contribute $O(Q2^{-m})$ in all. The missing tails of the integral of $p$ in (17) cost $O(Q e^{-c_6 u_0})$. In detail $q(x)\le C e^{-|x|}$, and
$$
   \sum_{j=0}^m \left(\frac{|x|+u_0/3}{9u_0/10}\right)^j
                 \le C\exp(3m|x|/u_0)
                 \le C\exp(|x|/4).
$$
Finally $p(u_0+w)$ differs from $\phi(u_0+w)$ by $O(Q2^{-m})$. We have proved uniformly on the required interval
$$
            \|\mathcal L_w H-\phi(u_0+w)\|
                   \le C Q (2^{-m}+e^{-c_7 u_0}).
$$
Choose $C_1$ and then $C_3$ large enough in (1) and (14). This proves (2).

## 6. The same fixed temperature at every depth

One can in fact use **temperature one** throughout. We give a quantitative version. Choose $N$ using a sufficiently large constant times $J$ in place of $\log^3(n+2)$ in (1), so that $u_0\asymp J$ satisfies (14) with the required constants. It suffices to know
$$
                H_l^{(j)}(0),\qquad
                j\le C_4 J^2/\log(J+2),\quad 0\le l\le N .         \tag{18}
$$
All are determined by $U,V$ at $t=1$ and the polynomial matrices through (3) and the differential system. The assertion concerns exact inputs, with no claim of numerical stability under fixed precision.

Put $B=\log(J+2)$. The continuation of $H$ in (10) exists on $\Re u>-B$. In particular on $\Re u\ge-B$, $|u|\le C_5 J$, its norm is at most $\exp(C_6 J)$ for each fixed $C_5$. To prove this, in the changed variable integrate from $b-u$ to $b+B+1$ along a straight segment, then to infinity on the positive real line. On the segment $|q(x)|\le\exp(C_b e^B)$, while (11) costs a factor at most $Q(1+C_5 J)^4 e^{O(J/d)}$. The real tail is harmless. In the proof of (9) replacing $|t|\le1$ by $|t|\le e^B$ costs at most $C\exp(C_b e^B)$ using the same primitive. This proves the bound. The extension and the bound hold on the closed part indicated by taking the same argument on slightly larger domains.

Compose with $z=u/(u+2B)$, taking $u=2Bz/(1-z)$. On $|u-u_0|\le3u_0/5$ we have $|z|\le1-\kappa B/J$ for a fixed $\kappa>0$, by subtracting the squared moduli of denominator and numerator. On $|z|\le1-\kappa B/(2J)$ the inverse satisfies $\Re u>-B$, $|u|\le4J/\kappa$. Taylor truncation in $z$ at zero using (18) therefore costs at most
$$
             C(J/B)\exp(C_6 J-\kappa C_4 J/2)
$$
on the first disk, by the geometric series estimate. Choose $C_4$ sufficiently large. Apply (1) to this rational approximation in $u$. Cauchy's estimate and (16) bound the cost of this substitution by an absolute multiple of the same error. This proves (2) with the substituted polynomials, using a little slack in the exponent. All Taylor coefficients of the composition to the stated order use only (18). The number of derivatives in (18) is a bound on the order used for these observables. It does not bound the dimension of the input matrices.

## 7. Exact checks against the scalar expansion

Put $b_{N,j}=[w^{-j}]X(w)$, and
$$
 y_{l,j}=[w^{-j}]\frac{E_l(X(w))}{P'(X(w))}
        =\frac1d[c^{-1}]E_l(c) P(c)^{j/d-1},\qquad j\ge1.          \tag{19}
$$
For the second equality use the differential $w^{j-1}dw$ and substitute $w=P(c)^{1/d}$. With $d$ fixed, we have
$$
 \begin{aligned}
 H_l(u)&=\mathbf1_{l=0}\Gamma(1+1/d)e^{u/d}\\
 &\quad-\sum_{\substack{j\ge1\\d\nmid j}} j\,b_{N,j}y_{l,j}
                              \Gamma(1-j/d)e^{-ju/d}.
 \end{aligned}                                                     \tag{20}
$$

Indeed deform $P$ to $P+sE_l$ for real $s$, and take minus one half of the real derivative in [LaplaceStep (2)](LaplaceStep.md). For a positive leading coefficient, rescale the coordinate by its $d$th root to see that the first term of the expansion is multiplied by the square of the leading inverse coefficient. The remaining terms use the actual inverse coefficients squared. The inverse variation at fixed $w$ is $-E_l(X)/P'(X)$, with leading linear coefficient $-\mathbf1_{l=0}$. The differentiations are legitimate by local domination of the integral at real $t>0$ and normal convergence of the series. Indeed the inverse coefficients are bounded by $C^j$ in a complex parameter neighborhood by inversion at infinity, and the reflection formula gives factorial decay in (20) along each of the finitely many residue classes.

For $1\le j<d$,
$$
       y_{l,j}=\mathbf1_{l=0}\,b_{N,j}
                       +\frac{1}{d}E_l(C)_{1,d-j}.                 \tag{21}
$$
Divide $E_l$ by $P'$ as for (3). The remainder is $e_1^\top E_l(C)A'$. Use $A'(X)/P'(X)=(d/dw)A(X)/(d w^{d-1})$ and the expansion after (4) to get (21).

The [rational checks](check_first_flux.py) compare every step in (20) with (3) using [HeatSystem (4)](HeatSystem.md), including (21), at degrees $2,4,8,16$ through respective series orders $7,6,4,2$ within each residue class. They divide out a common Gamma factor before comparing. A separate exact test checks (17) with a general moment rule specialized to rational moments through degree 48. These tests concern finite identities and do not test a limiting value.
