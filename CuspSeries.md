# Two transfer series at the main cusp

Informal proof for review, December 31, 2026. This checks what happens to the signed inverse-square estimate of [DoublingCorrection](DoublingCorrection.md) near the real escape channel at $1/4$. On an open region both series have diverging moments, including the square integral one might try to estimate using the two inverse Böttcher maps. The **logarithmic derivative of their ratio** stays controlled on the same region. At the natural scale the two series have a common factor with infinitely many zeros which cancels in the ratio.

Write $f_c(z)=z^2+c$, $x_j=f_c^j(c)$ and $d_j=(f_c^j)'(c)$ for the complex spatial derivative. Put
$$
    F_s(t,c)=\sum_{j\ge0}\frac{t^j}{d_j^s}\quad (s=1,2),
       \qquad R=F_2/F_1.
$$
Throughout we take
$$
   c=\tfrac14+\epsilon^2+i v\epsilon^3,\qquad
       0<\epsilon<\epsilon_0,\qquad -v_0<v<v_0                       \tag{1}
$$
with $v$ real and $\epsilon_0,v_0>0$ sufficiently small absolute constants. This region $\mathcal H$ consists of escaping parameters. The series are entire in $t$ and nonvanishing for $|t|<1$ by escape and [OrbitOrders](OrbitOrders.md#4-the-pointwise-logarithm-from-escaping-disks).

## 1. The limiting functions

There is one constant $A>0$ independent of $s$ and $v$ such that, locally uniformly for $z$ in the **whole complex plane**, uniformly for the indicated $v$,
$$
 \begin{aligned}
   \epsilon^{2s+1} F_s(e^{-\epsilon z},c)
    &\longrightarrow A^s I_s(z),\qquad
          I_s(z)=\int_0^\pi e^{-zu}\sin^{2s}u\,du,\\
   I_1(z)&=\frac{2(1-e^{-\pi z})}{z(z^2+4)},\qquad
   I_2(z)=\frac{12}{z^2+16}I_1(z).
 \end{aligned}                                                       \tag{2}
$$
All removable singularities are filled in. In particular on compact subsets of $\Re z>0$,
$$
 \boxed{\displaystyle
       \epsilon^2 R(e^{-\epsilon z},c)\longrightarrow
          \frac{12 A}{z^2+16},\qquad
       \epsilon\,t\frac{\partial_t R}{R}\bigg|_{t=e^{-\epsilon z}}
               \longrightarrow \frac{2z}{z^2+16}.}                  \tag{3}
$$
The formulas for the integrals follow by integrating twice by parts, using
$(\sin^{2s}u)''=2s(2s-1)\sin^{2s-2}u-4s^2\sin^{2s}u$. The limiting quotient in (3) need not describe the quotient near a **common zero** on the imaginary axis.

## 2. Real passage through the cusp

First put $v=0$. Set $y_j=x_j-1/2$, $a_j=y_j^2+\epsilon^2$ and stop at the first $L$ with $y_L\ge4$. Then
$$
   y_0=-1/4+\epsilon^2,\qquad y_{j+1}=y_j+a_j,\qquad
   a_{j+1}=a_j(1+2y_j+a_j).
$$
We have $y_L\le21$, $\sum_{j<L}a_j\le22$ and $1+2y_j\ge1/2$. Hence
$$
     B_j=\frac{a_j}{d_j}=a_0\prod_{k<j}
               \left(1+\frac{a_k}{1+2y_k}\right)\asymp1
              \qquad (0\le j\le L).                                \tag{4}
$$
At $\epsilon=0$, the same real recurrence increases to zero from below. Define $A=\lim_{j\to\infty} B_j(0)$, positive and finite by (4) and the convergent sum of increments. For every choice of indices with $\epsilon\downarrow0$, $j\to\infty$ and $y_j\to0$, one has $B_j\to A$. Indeed, keeping the first $K$ factors, the log of the remaining product is at most $2(y_j-y_K)$. Take the two limits in that order.

Use the phase $u_j=\pi/2+\arctan(y_j/\epsilon)$. The addition formula and $1+y_j>0$ give
$$
               u_{j+1}-u_j=\arctan\frac{\epsilon}{1+y_j}.
$$
The increments are comparable to $\epsilon$ through the stopping step, so $L=O(1/\epsilon)$. Their differences from $\epsilon$ are $O(\epsilon |y_j|+\epsilon^3)$. By Cauchy–Schwarz and $\sum_{j<L} y_j^2\le22$,
$$
       \sup_{0\le j\le L}|u_j-j\epsilon|=O(\sqrt\epsilon),
          \qquad L\epsilon\longrightarrow\pi .                     \tag{5}
$$
In particular $\epsilon^2/d_j=B_j\sin^2 u_j$ up to and including $L$. On every compact subinterval of $0<j\epsilon<\pi$ this differs from $A\sin^2(j\epsilon)$ by $o(1)$ uniformly. At both ends it is uniformly small as the subinterval increases to $(0,\pi)$, by (4)–(5).

## 3. Stability on an open set

Keep $y_j,a_j,d_j,L$ in the real calculation fixed and write $\Delta_j$ for the change in $y_j$ when we restore $iv\epsilon^3$. Then $\Delta_0=iv\epsilon^3$ and
$$
  \Delta_{j+1}=(1+2y_j)\Delta_j+\Delta_j^2+iv\epsilon^3 .
$$
On dividing the iterated identity by $d_j$, for $j\le L$ we get
$$
   \frac{|\Delta_j|}{a_j}\le C\left(
       |v|\epsilon^3\sum_{k\le j}a_k^{-1}
       +\sum_{k<j}a_k\left|\frac{\Delta_k}{a_k}\right|^2\right).
$$
Here we used (4) and $d_{k+1}\ge d_k/2$. The first expression inside the parentheses is at most $C'|v|$ by $L=O(1/\epsilon)$ and $a_k\ge\epsilon^2$. The second is at most $22\max_{k<j}|\Delta_k/a_k|^2$. Induction, choosing $v_0$ small after the constants, gives $|\Delta_j|\le C'' |v|a_j$.

The perturbed derivative $\widehat d_j$ therefore satisfies
$$
    \frac{\widehat d_j}{d_j}=
          \prod_{k<j}\left(1+\frac{2\Delta_k}{1+2y_k}\right)
             =\exp(O(|v|)),
$$
with the complex logarithm chosen factor by factor. The ratio tends to one uniformly on compact subintervals of the scaled time $(0,\pi)$. Indeed the first $K$ factors tend to one by continuity, and the log of the tail has modulus at most $C |v|(y_j-y_K)$ as in §2. We can arrange $\Re(\widehat d_j^{-s})\ge d_j^{-s}/2$ for $s=1,2$ and all $j\le L$.

The perturbed $x_L$ has modulus above four by decreasing $v_0$ once more, since $a_L$ is bounded absolutely. All these parameters escape. The tail $j>L$ of each series is $O(1)$ on bounded $z$ sets as $\epsilon\to0$ by $|d_L|\asymp 1$, the subsequent growth of the spatial derivative and (5). It follows from the Riemann sum on $0\le j\epsilon\le L\epsilon$ that (2) holds, including local uniformity. This proves (3) by differentiation.

## 4. A sharp integrability test on this region

With $dm=dA/\pi$ use coordinates $(\epsilon,v)$ in (1), whose real Jacobian is $2\epsilon^4$. By (2) at zero, for every real $p>0$,
$$
 \boxed{\displaystyle
    \int_{\mathcal H}|F_s(1,c)|^p dm(c)<\infty
                        \quad\Longleftrightarrow\quad p<\frac5{2s+1}.} \tag{6}
$$
In particular $F_1(1,\cdot)$ is not square integrable and $F_2(1,\cdot)$ is not even integrable on this region. The thresholds concern this region only. Further singularities elsewhere could lower the global thresholds.

There is a consequence for [the two exterior maps](MarkContact.md#1-the-two-exterior-maps). Let $c=\Psi(w)$ be the inverse parameter map and $\psi_c$ the dynamical inverse, so $\psi_c(w)=c$. Here $\psi'_c$ always differentiates the **dynamic argument**. We have
$$
             F_1(1,c)=\frac{\psi'_c(w)}{\Psi'(w)}.                 \tag{7}
$$
Indeed the total derivative of $x_j(c)$ equals $d_j\sum_{k=0}^j 1/d_k$ by the recursion. Differentiate $x_j=\psi_c(w^{2^j})$ in $c$ and use
$d_j\psi'_c(w)=2^j w^{2^j-1}\psi'_c(w^{2^j})$ from spatial differentiation. The parameter derivative of $\psi_c$ at $w^{2^j}$ tends to zero for fixed $|w|>1$ by the Laurent expansion at infinity, and $|d_j|\to\infty$. This proves (7). Thus even on a bounded exterior collar,
$$
     \int_{\Psi^{-1}(\mathcal H)}
                  |\psi'_{\Psi(w)}(w)|^2dm(w)=\infty.
$$
Equivalently the holomorphic $E$ of [MarkContact (3)](MarkContact.md) satisfies $\int_{|s|<1}|E(s)|^4dm(s)=\infty$, since $E(1/w)^2=\psi'_{\Psi(w)}(w)$ and $w$ stays bounded. This rules out applying a uniform area bound for individual dynamical maps directly to their moving diagonal.

## 5. A local angular bound from two positive-radius estimates

Here is an analytic observation applicable beyond (1). Let $F$ be zero-free and holomorphic on the unit disk, $F(0)=1$. Suppose for some $a\ge0$, $0\le e\le1$ and $C\ge2$ that for $0<h\le1$,
$$
  C^{-1}(e+h)^{-a}\le |F(1-h)|\le
   \sup_{|t|\le1-h}|F(t)|\le C(e+h)^{-a}.                           \tag{8}
$$
Then for $t=(1-h)e^{i\theta}$, $|\theta|\le\pi$, putting $U=1+|\theta|/h$,
$$
    h\left|\frac{F'(t)}{F(t)}\right|
                 \le C_0 U(\log C+a\log(2U))                       \tag{9}
$$
with an absolute constant $C_0$.

For $b=4(h+|\theta|)\le1/2$ use the disk of center $(1-b)e^{i\theta}$ and radius $b-h/2$. The positive real point $1-b$ is at distance at most $b/4$ from the center. On this disk the harmonic function
$$
         H(\zeta)=\log C-a\log(e+h/2)-\log|F(\zeta)|
$$
is nonnegative, and $H(1-b)\le2\log C+a\log(2b/h)$. By Harnack at the center and then at $t$, $H(t)\le C_1(b/h)H(1-b)$. The gradient bound on a disk of radius $h/2$ at $t$ gives (9), since $|\nabla H|=|F'/F|$. If $b>1/2$ take the disk about zero of radius $1-h/2$ and use $H(0)\le\log C+a\log(2/h)$, noting $1/h<8U$.

For (1), each $F_s$ satisfies (8) with **uniform** $C$, $a=2s+1$, $e=\epsilon$. In fact for $0\le j\le L$ we have $d_j^{-1}\lesssim(j+1)^2$ by (4), the phase increments and $\sin u_j\le u_j$. There is also a matching lower bound through $j\le c_1/\epsilon$ for a small constant $c_1>0$, since $u_0\asymp\epsilon$ and $u_j\asymp(j+1)\epsilon$ there with $u_j\le\pi/2$. The estimates transfer to the perturbed derivatives in §3, including the real-part lower bound. The sum through $L$ in absolute values at radius $1-h$ is bounded by
$$
          C_2\min(\epsilon^{-2s-1}, h^{-2s-1}).
$$
At $1-h$ its real part is at least $c_2(\epsilon+h)^{-2s-1}$ by summing through $\lfloor c_3/(\epsilon+h)\rfloor$ for a sufficiently small $c_3>0$, using the term at zero alone if $h>1/2$. The tail after $L$ is bounded by $C_3(1-h)^L$. It is absorbed for small $\epsilon+h$ by the lower bound, and for $\epsilon+h$ bounded below by taking $\epsilon_0$ small so that $h$ is bounded below and $L$ large. This proves (8). Thus (9) applies to $R$ by subtraction of logarithmic derivatives, even where (2) by itself gives no control on the ratio.

There is a further bound on a fixed rescaled window, including approaches very close to the imaginary axis. For every fixed $K>0$, for small enough $\epsilon$ depending on $K$,
$$
     \sup_{\Re z>0,\ |z|\le K}
         (\Re z)\left|\partial_z\log R(e^{-\epsilon z},c)\right|
                                                        \le C_K.   \tag{10}
$$
In fact the two entire functions on the left side of (2) converge locally uniformly to nonzero entire functions with only simple zeros on the imaginary axis. Use disjoint closed disks around the finitely many zeros of each limit in a slightly larger window. Rouché gives one zero in each for the corresponding approximant. These zeros have nonpositive real part by zero-freeness in the $t$-disk. After dividing out the linear factor on each disk the quotients converge uniformly to the corresponding nonvanishing quotient by the maximum principle. Thus on smaller disks their logarithmic derivatives are bounded. The removed factors each cost at most $1/\Re z$ in logarithmic derivative. Off these disks use local uniform convergence. This argument is applied separately to each $F_s$.

## 6. Removing the cusp region from the signed average

For escaping parameters put $q_n=[t^n]\log R(t,c)$ with the log zero at zero. These equal the sums of inverse squares of spatial multipliers over fixed points of $f_c^n$, divided by $n$, by [OrbitOrders (1)](OrbitOrders.md). For $\phi(x)=6x^2(1-x^2)^2$ on $[0,1]$ and zero for $x>1$, we get the absolute integrated estimate
$$
   \boxed{\displaystyle
    \int_{\mathcal H}\left|\sum_{n\ge1}\phi(n/N)q_n(c)\right|dm(c)
                           \lesssim \frac{\log(2N)}N .}              \tag{11}
$$
For any smooth $\phi$ compactly supported in $(0,\infty)$ the bound is $O_\phi(1/N)$.

For $x>0$ put $W(x)=e^x\phi(x)/x$, defining it at zero by continuity. For the polynomial weight extend the formula near zero smoothly to the left and cut off smoothly at $-1$. Then $W$ is compactly supported, $C^1$ and piecewise smooth with second derivative of bounded variation. In the smooth case extend by zero. Define
$$
  D_N(u,c)=\frac1N\,t\frac{\partial_t R(t,c)}{R(t,c)},
       \quad t=e^{(-1+iu)/N},\qquad
  L_N(u)=\frac1N\sum_{k\in\mathbb Z} W(k/N)e^{-iku/N}.
$$
On $|u|\le\pi N$, three summation differences give $|L_N(u)|\lesssim(1+|u|)^{-3}$, with arbitrary power decay in the smooth case. Indeed the sum of absolute third differences is at most $N^{-2}$ times the total variation of $W''$ by integrating two differences and summing the third. The negative indices cause no error because $D_N$ has only positive frequencies. Fourier extraction gives
$$
       \sum_{n\ge1}\phi(n/N)q_n(c)
           =\frac1{2\pi}\int_{-\pi N}^{\pi N}D_N(u,c)L_N(u)\,du .
$$
By (9), $|D_N|\lesssim(1+|u|)\log(2+|u|)$, giving a uniform bound for this integral. Moreover on $1+|u|\le c_4 N\epsilon$ for some small $c_4>0$, one has $|D_N|\lesssim1/(N\epsilon)$ by (2) on a complex neighborhood of $z=0$ free of zeros of the two limits. Integrating the first bound against the kernel on the complement gives a combined bound $C\log(2+N\epsilon)/(1+N\epsilon)$, or $C_\phi/(1+N\epsilon)$ in the smooth case. Integrate using $2\epsilon^4\,d\epsilon\,dv/\pi$ to conclude.

In particular the actual cancellation needed on this part of the exterior holds even though the moving-diagonal integral diverges. We have not estimated the rest of the parameter plane in (11). A tail bound on the entire plane would address the uncorrected smooth root average. The [corrected one](DoublingCorrection.md) already converges. Neither convergence result by itself would give a finite expression for its value.
