# Conjugation at the centers and the missing area

Informal argument, December 27. Use $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{m+1}=P_m^2+c$, $D=2^m$, and $m\ge2$. To avoid confusion between the integer $m$ and normalized area, all integrals use the differential $dm(c)$. Write
$$
 \Psi(w)=\sum_{j\ge-1} b_j w^{-j},\qquad b_{-1}=1,\quad b_0=-1/2,
 \qquad \Phi=\Psi^{-1}
$$
for the parameter uniformizations. The Faber polynomial $F_l$ is the polynomial part of $\Phi^l$ at infinity. Use $f_l=F_l'/l$ for $l\ge1$. Put
$$
   u_{m,j}=\sum_{P_m(z)=0}\bar z\,\frac{f_{D-j}(z)}{P_m'(z)},
                     \qquad -1\le j\le D-1 .
$$
This uses **only centers**, with one copy of each center whose least period divides $m+1$. The polynomial is monic integral with derivative one modulo two, so the roots are simple.

Here is a distinction from [Scout's unpaired residues](https://sciencejournal.ai/swarm/files/fileset:9282e0d04b4fa7f0af0ec714587cde0e01a98c2ec22214d1e93ce9e5a4da231a). We retain conjugation of the root label. Let $I_m$ be the polynomial of degree less than $D$ interpolating $I_m(z)=\bar z$ on the centers in this list. I obtain
$$
    I_m=\sum_{j=0}^{D-1}u_{m,j}F_j,\qquad
    u_{m,-1}=\sum_{j=1}^{D-1}j b_j u_{m,j},
                   \qquad F_0=1.                                   \tag{1}
$$
For each $\epsilon>0$ there is $C_\epsilon$ such that
$$
        \boxed{\ \sum_{j=-1}^{D-1}(D-j)|u_{m,j}-b_j|^2
                                   \ \le C_\epsilon D^\epsilon .\ }  \tag{2}
$$
In particular the limit at any fixed index is rational. For **every** fixed $0<\alpha<1$ put $N=\lfloor D^\alpha\rfloor$. Then
$$
 \begin{aligned}
        u_{m,-1}&\longrightarrow 1,\\
        \sum_{1\le j\le N}j b_j u_{m,j}&\longrightarrow 1-a,\\
        \sum_{N<j<D}j b_j u_{m,j}&\longrightarrow a .
 \end{aligned}                                                       \tag{3}
$$
The last pairing is with a vector of squared norm $\sum_{N<j<D}j b_j^2$ tending to zero. In particular the Dirichlet weights of the interpolants satisfy
$$
       \sum_{N<j<D}j|u_{m,j}|^2\ \ge\
       \frac{(a-o(1))^2}{\sum_{N<j<D}j b_j^2}\ \longrightarrow\infty .
                                                                    \tag{4}
$$
Thus the failure to commute summation with the center limit persists even if an exponentially growing initial part is taken together. Sections 4 and 5 give an interpretation by moving the roots and another one by sampling the critical orbit. I have no finite evaluation of the remaining pairing.

## 1. Two exact identities at infinity

The logarithmic expansion for the Faber polynomials gives
$$
 \frac1{\Psi(w)-z}=\sum_{l\ge1}f_l(z)w^{-l},\qquad
 \frac{w\Psi'(w)}{\Psi(w)-z}=\sum_{l\ge0}F_l(z)w^{-l}.
$$
These follow also by Laurent residues and integration by parts. The critical recurrence gives
$$
       P_m(\Psi(w))=w^D+O(w^{1-D})\quad(w\to\infty),
       \qquad F_D=P_m.                                               \tag{5}
$$
Indeed in the telescoping product for $\Phi^D/P_m$ the first factor is $(1+c/P_m^2)^{1/2}$ and the later terms are of still lower order. These formulas make all inputs to $u_{m,j}$ except the roots rational and finite. Even $b_{D-1}$ requires only the germ $P_m^{1/D}$ at infinity, since the relative error there starts at order $1-2D$.

By interpolation at simple roots,
$$
     \frac{I_m(\Psi(w))}{P_m(\Psi(w))}
        =\sum_{P_m(z)=0}\frac{\bar z}{P_m'(z)(\Psi(w)-z)} .
$$
Multiply by (5). In degrees $-1$ and higher the left numerator has coefficients $[w^j]I_m(\Psi)=u_{m,j}$, since the error from (5) starts at $w^{-D}$. Matching the nonnegative degrees gives the first part of (1). Equivalently the underlying polynomial identity in two variables is
$
      \frac{P_m(c)-P_m(z)}{c-z}
                 =\sum_{j=0}^{D-1}F_j(c)f_{D-j}(z).
$
To verify it, take the divided difference in the second generating function. For the second part of (1), multiply the first generating function by $w\Psi'(w)$ to get
$$
                    P_m=\sum_{j=-1}^{D-1}(-j)b_j f_{D-j}.            \tag{6}
$$
Evaluate on the centers and pair with $\bar z/P_m'(z)$. In particular the cancellation occurs for each center separately. A second exact identity, now using $\Psi/(\Psi-z)=1+z/(\Psi-z)$, is
$$
          \frac{J(P_m)}D=\sum_{j=-1}^{D-1}b_j u_{m,j},
                \qquad J(H)=\sum_{H(z)=0}|z|^2                      \tag{7}
$$
with multiplicities. Replacing the weight $1$ by $-j$ in this pairing makes it vanish, while the infinite pairing with $u_{m,j}$ replaced by $b_j$ equals $a$.

## 2. A norm bound for all the tests together

Given complex $x_j$ for $-1\le j<D$, set
$$
       f=\sum_{j=-1}^{D-1} x_j f_{D-j},\qquad
       E^2=\sum_{j=-1}^{D-1}\frac{|x_j|^2}{D-j},\qquad
       K_t=\{G\le t\},\quad G=\log|\Phi|\text{ off }M,\quad G|_M=0.
$$
For a primitive $H=\sum_j x_j F_{D-j}/(D-j)$ write
$$
          H(\Psi(w))=\sum_j\frac{x_j}{D-j}w^{D-j}
                              +\sum_{l\ge1} y_l w^{-l}.
$$
Integrating $\bar H\,dH/(2\pi i)$ on the exterior level of height $t>0$ gives
$$
     \|f\|^2_{L^2(K_t)}+\sum_{l\ge1}l|y_l|^2e^{-2lt}
        =\sum_j\frac{|x_j|^2}{D-j}e^{2(D-j)t}
        \le e^{2(D+1)t} E^2 .                                      \tag{8}
$$
The inequality holds at $t=0$ by monotone convergence of the second term and continuity from above of the first.

Fix $B=\log 8$. On $K_{B/D}$ we also have $\sup |f|\le C D^2 E$. For example the distance to the level $2B/D$ is at least $cD^{-2}$. To see this, $1/\Psi(1/z)$ is normalized univalent on the disk since $0$ is interior to $M$. The distortion theorem gives $|\Psi'(w)|\gtrsim |w|-1$ close to the unit circle, using the disk about zero in $M$. Koebe quarter applied in the exterior on disks of radius $e^{2B/D}-e^{B/D}$ proves the distance bound. Now apply the submean inequality and (8) with $t=2B/D$.

By [the critical minimum estimate, (26)](OrbitMinimum.md#9-the-sharp-range-for-exponential-moments), for each $1<s<2$,
$$
          \|1/P_m\|_{L^s(K_{B/D})}\le C_s(m+1)^{B_s}.
$$
Outside $|c|\le2$ the orbit has modulus at least two and the levels here have bounded area. With $s'=s/(s-1)$, interpolation between the two bounds for $f$ gives
$$
        \int_{K_{B/D}}|f/P_m|\,dm
            \le C_s(m+1)^{B_s}D^{2(1-2/s')} E .
$$
The exponent can be taken arbitrarily small and positive. The comparison test $\mathbf1_{\mathbb C\setminus M}f/\Phi^D$ has norm in $L^1(K_{B/D})$ bounded by $C E$ by (8).

On the remaining exterior use $|P_m(\Psi(w))-w^D|\le3$, from (5), boundedness of the critical orbit on $M$ and the maximum principle. Thus
$$
             |1/P_m-1/\Phi^D|\le C e^{-2DG}.
$$
On $B+k<DG\le B+k+1$, $k\ge0$, (8) bounds the $L^2$ norm of $f$ by $C e^{(1+1/D)k}E$. The square root of the area is at most $C e^{k/D}$ by (8) with constant polynomial one. Summing the geometric series proves, for every $\eta>0$,
$$
     \left\|\frac f{P_m}-\mathbf1_{\mathbb C\setminus M}
                        \frac f{\Phi^D}\right\|_{L^1(\mathbb C)}
                                    \le C_\eta D^\eta E .           \tag{9}
$$

## 3. Computing the exterior pairing

Integrate (9) first over a disk of radius $R$ containing $K_{B/D}$. The two terms separately may not be integrable at infinity. On the disk, partial fractions give
$$
        \int_{|c|\le R}\frac{f}{P_m}\,dm
                    =R^2 x_{-1}-\sum_j x_j u_{m,j}.
$$
Here the disk integral of $1/(c-z)$ is $-\bar z$. For the exterior term use the boundary integral with integrand $\bar c\, f(c)\Phi(c)^{-D}dc/(2\pi i)$, first avoiding $K_t$ and then letting $t$ decrease to zero. The outer boundary again gives $R^2x_{-1}$. On the inner boundary in positive orientation use (8) to find the limit
$$
         \lim_{t\downarrow0}\frac1{2\pi i}\oint_{|w|=e^t}
                        \overline{\Psi(w)}\,w^{-D}\,d(H(\Psi(w)))
           =\sum_j x_j b_j-\sum_{l\ge1}l y_l b_{D+l}.
$$
Indeed each matched power has its radial weight $e^{-2jt}$ or $e^{-2(D+l)t}$. The second sum converges absolutely and has modulus at most $E$ by (8) and the area theorem $\sum_{j\ge1}j b_j^2=1-a$. Subtract the two disk calculations. We have proved
$$
          \left|\sum_j x_j(u_{m,j}-b_j)\right|\le C_\eta D^\eta E
$$
for every vector, proving (2) by duality. In particular, for $N$ as above,
$$
    |u_{m,-1}-1|^2+\sum_{1\le j\le N}j|u_{m,j}-b_j|^2
                       \le C_\epsilon \frac{N D^\epsilon}{D-N}.
$$
Take $\epsilon<1-\alpha$, and use Cauchy–Schwarz and (1) for (3) and (4). The estimate controls the error in taking the initial part together. The discarded area series still has its own tail.

## 4. A derivative of a root sum at zero displacement

For $1\le N<D$ use the finite polynomials
$$
       T_{m,N}=\sum_{j=-1}^N(-j)b_j f_{D-j},
       \qquad B_{m,N}=P_m-T_{m,N}.
$$
By (6), $\deg B_{m,N}\le D-N-2$, with the zero polynomial allowed. Define $J$ as in (7). For real $t$ we get
$$
 \boxed{\ \frac12\frac{d}{dt}\bigg|_{t=0} J(P_m+t B_{m,N})
        = \sum_{P_m(z)=0}\bar z\,\frac{T_{m,N}(z)}{P_m'(z)}
        =1-\sum_{j=1}^N j b_j^2 +O_\eta(D^\eta\sqrt{N/(D-N)}) .\ }   \tag{10}
$$
Differentiate the simple roots. The displayed sum is real by conjugation symmetry. The error follows from the estimate for $x_j=-j b_j$ up to $N$ and zero after, since $E^2\le(1+N)/(D-N)$. Thus the derivative tends to $2a$. At $N=D-1$ the derivative vanishes identically. For a fixed finite $N$ the limit on the right of (10) is rational.

A stronger conclusion for $N=\lfloor D^\alpha\rfloor$ is
$$
        \left\|B_{m,N}/P_m-\mathbf1_M\right\|_{L^1(\mathbb C)}
        \le C_\eta D^\eta\sqrt{\frac{1+N}{D-N}}
                 +C\left(\sum_{j>N} j b_j^2\right)^{1/2}.             \tag{11}
$$
Indeed (9) handles the cost to replace $T_{m,N}/P_m$ by the exterior test. On the exterior, in $w$ coordinates, the test times $\Psi'(w)$ equals
$$
       \sum_{j=-1}^N(-j)b_j w^{-j-1}
                  -\sum_{l\ge1} l y_l w^{-D-l-1}.
$$
The second sum has $L^2$ norm at most $E$ by (8). Subtract $\Psi'(w)$ from the first sum. The remainder has squared norm $\sum_{j>N}j b_j^2$. To return to $L^1$ in parameter area, multiply the absolute errors by $|\Psi'|$. On $1<|w|\le2$ use Cauchy–Schwarz. For the unbounded part, each error starts at order $w^{-3}$ or lower for large $m$. An exterior Laurent series starting there is bounded on $|w|\ge2$ by $C|w|^{-3}$ times its exterior $L^2$ norm, by Cauchy–Schwarz on its coefficients. This proves (11).

In particular for each $h\in C_c^1(\mathbb C)$ the same moving-root weights satisfy
$$
           \sum_{P_m(z)=0}h(z)\frac{T_{m,N}(z)}{P_m'(z)}
                            \longrightarrow \int_M \bar\partial h\,dm .
$$
This follows by partial fractions and the Cauchy–Pompeiu formula since $B_{m,N}(z)=-T_{m,N}(z)$ at the roots.

There is also a statement at finite displacement. On every fixed compact real interval $I$,
$$
          J(P_m+tB_{m,N})-J(P_m)\longrightarrow 2a\log|1+t|
                         \quad\text{in } L^1(I,dt).                 \tag{12}
$$
For $z\in\mathbb C$ let $k_z(t)=\log|1+tz|$. On $I$ this is continuous in $z$ as an $L^1$-valued function, by local integrability and translation continuity of the real logarithm together with dominated convergence for the imaginary offset. At zero this follows directly from the power series. Also $\|k_z\|_1\le C_I |z|$, using the series for small $|z|$ and factoring off $z$ for large $|z|$. Consequently for $W=B_{m,N}/P_m$, (11) gives convergence of $k_{W(c)}$ to $k_{\mathbf1_M(c)}$ in the joint $L^1$ space. On $M$ use continuity at one and uniform integrability, and on its complement use the displayed linear bound. The planar integral of $k_{W(c)}$ is half the difference in (12) by the [equal-degree disk identity](CollisionRoots.md#7-the-root-statistic-and-a-local-version). This proves (12) without interchanging a limiting derivative with an integral.

## 5. Which critical values are in the high indices?

For each fixed $0<\delta<1$, put $R=\lfloor\delta D\rfloor$. The following approximation is in $L^2(M)$,
$$
           P_m(c)=-\sum_{r=1}^R (D-r)b_{D-r}\, f_r(c)+o(1).          \tag{13}
$$
In (6) apply (8) to the omitted terms. Their squared norm is at most
$$
              \frac1{D+1}+\sum_{1\le j<D-R}\frac{j^2 b_j^2}{D-j},
$$
which tends to zero by domination by a constant depending on $\delta$ times $j b_j^2$. The error also tends to zero uniformly on compact subsets of $M^\circ$ by the submean inequality. One may thus take $R=o(D)$ along a sufficiently slow diagonal. No assertion about an arbitrary such diagonal follows.

For example take $m=k!+s$ with $s$ a fixed integer. By [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) and bounded convergence, the left side tends in $L^2(M)$ to the point of the attracting cycle obtained at phase $s+1$ from the critical point. Here the phase means the limit of $f_c^{kp+s+1}(0)$ as $k\to\infty$ for the actual period $p$. Fix **two distinct** offsets $s_1,s_2$ and take the difference of their two polynomials on the right of (13). Its limiting function is zero on precisely the components whose periods divide $|s_1-s_2|$, up to a null set. In particular the last part of the coefficient list retains the actual orbit phases.

The partial sums in (10) yield the ordinary area series with an exponentially small additional error in $m$ for fixed $\alpha<1$. Thus forming that derivative alone does not accelerate its convergence or supply an independent finite value. A calculation using the exact cancellation (1) would have to control the high-index pairing in (3) independently.
