# Exponentially small oscillations of the projected quadratic orbit

Informal proof, 1 January 2027. In [CardioidPeriod](CardioidPeriod.md) put
$$
    p(u)=\frac14-\frac1{4u^2},\qquad
    X(u)=x_*-\frac{\pi^2}{4\sin^2(\pi u)},\qquad
    x_*=\frac14+\frac{\pi^2}{12}.
$$
Use $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $A_n=[P_n(F_1)]_+$ at infinity with $F_1(X(u))=p(u)$ near zero, and
$$
   \mathcal R_n(u)=P_n(p(u))-A_n(X(u)),\qquad
   Z(u)=\int_0^\infty\frac{\cosh(tu)-1}{e^t-1}\,dt .
$$
The residuals are regular at $u=0$. With $s=\sqrt{\pi n}$ and $C_n=(\pi/(2n))^{1/4}$ we get, uniformly on compact subsets of $|\Re u|<1/2$,
$$
  \boxed{\displaystyle
      \mathcal R_n(u)-Z(u)=
            8 C_n e^{-2s}\sin^2(\pi u)\cos(2s+\pi/8)
                       +O\left(C_n e^{-2s}\frac{\log n}{\sqrt n}\right).} \tag{1}
$$
In particular the actual orbit projection satisfies
$$
  \boxed{\displaystyle
   \ell_1(P_n)=\frac{\zeta(3)}4
      +2\pi^2 C_n e^{-2s}
                \left(\cos(2s+\pi/8)+O\left(\frac{\log n}{\sqrt n}\right)\right).} \tag{2}
$$
This error estimate is additive even at phases where the cosine is small. It controls only the projection.

## 1. The error inside the main cardioid

Write $\lambda(z)=1-1/z$ and introduce the error in the exterior strip variable translated into the main component
$$
       E_n(z)=\lambda(z)/2-P_n(p(z)),\qquad \Re z>1/2 .
$$
Here $|\lambda(z)|<1$ and $|P_n(p(z))|\le2$. We have
$$
       E_0=\lambda^2/4,\qquad E_{n+1}=\lambda E_n-E_n^2,\qquad
       |E_n(z)|\le3|\lambda(z)|^{n+2},                               \tag{3}
$$
using the zero of order $n+2$ and the Schwarz lemma on the multiplier disk. Define
$$
        H_n(z;u)=E_n(z+u)+E_n(z-u)-2E_n(z).
$$
The exact periodization [CardioidPeriod (2)](CardioidPeriod.md#1-an-exact-periodization) gives
$$
      \mathcal R_n(u)-Z(u)=\sum_{k\ge1} H_n(k;u).                    \tag{4}
$$
Indeed replacing $P_n(p(k\pm u))$ by the attracting branch in the paired sum gives
$$
       \frac12\sum_{k\ge1}
         \left(\frac1{k+u}+\frac1{k-u}-\frac2k\right)=Z(u)
$$
by the geometric expansion of the integral. The use of a second difference in (4) is important at infinity.

## 2. Removing the nonoscillatory integral

Fix a compact set of $u$ in the strip, and choose $a$ with
$1/2+\max|\Re u|<a<1$. Use an upper path $\Gamma$ from $a$ vertically to $a+ia$, then $z=(1+i)x$ for $x\ge a$, and its lower reflection $\bar\Gamma$ with the same outward orientation. For each $n$ the function $H_n$ is holomorphic on the closed region between the paths and $O_n(|z|^{-3})$ at infinity by its rational expansion. Integrate $\pi\cot(\pi z)H_n(z;u)/(2\pi i)$ counterclockwise and close on vertical lines at half-integers, where the cotangent is bounded. The two signs of the geometric expansion give
$$
 \begin{aligned}
      \sum_{k\ge1} H_n(k;u)
         ={}&\int_a^\infty H_n(t;u)\,dt\\
             &+\int_\Gamma \frac{e^{2\pi iz}}{1-e^{2\pi iz}}H_n(z;u)\,dz
              +\int_{\bar\Gamma}\frac{e^{-2\pi iz}}{1-e^{-2\pi iz}}
                                                     H_n(z;u)\,dz .  \tag{5}
 \end{aligned}
$$
Here the constant halves on the two paths can be moved back to the real ray by the decay. The first integral is $O(e^{-cn})$ for some $c>0$ on the fixed compact set. To see this, shift the two translated integrals back onto the central ray on a finite truncation. Their two far end pieces cancel in the limit since $E_n$ has a finite limit at infinity. The pieces from $a$ to $a\pm u$ are bounded exponentially by (3) on a compact subset of $\Re z>1/2$.

For a fixed integer $m\ge1$ put
$$
                     I_{n,m}=\int_\Gamma e^{2\pi imz} E_n(z)\,dz .
$$
The term $e^{2\pi imz}$ in the upper geometric expansion of (5) yields
$$
       -4\sin^2(\pi m u)\,I_{n,m}+O_m(e^{-cn}).
$$
Indeed shift the paths for $E_n(z\pm u)$, using the exponential for decay at infinity. The short connecting pieces are again in a fixed compact set. The lower path gives the same factor multiplying $\bar I_{n,m}$, also for complex $u$ by the direct changes of variable. Only a finite number of geometric terms is expanded at any stage.

We will prove, for each fixed $M\ge1$,
$$
 \boxed{\begin{aligned}
        \mathcal R_n(u)-Z(u)
            &=-8\sum_{m=1}^M \sin^2(\pi m u)\Re I_{n,m}
                    +O_M\big(n^{-1/4}e^{-2\sqrt{\pi(M+1)n}}\big),\\
    I_{n,m}&=(-1)^m\left(\frac{\pi}{2mn}\right)^{1/4}
      e^{-2s_m}\left(e^{i(2s_m+\pi/8)}
                   +O_m\big(n^{-1/2}\log n\big)\right),\qquad
                         s_m=\sqrt{\pi mn}.
 \end{aligned}}                                                       \tag{6}
$$
The remainder on the first line concerns the **exact** integrals, so an algebraic-order relative error in one integral need not be compared with the next exponential. These estimates imply (1)–(2) by $[u^2]Z=\zeta(3)$ and [CardioidPeriod (7)](CardioidPeriod.md#3-the-critical-recurrence), with Cauchy estimates on a small disk.

## 3. Complex approach to the fixed point

For large $z$ in a fixed sector $\Re z\ge\kappa |z|$ with $\kappa>0$, put $R=|z|$ and $D_j=\lambda/E_j$. Then
$$
   D_0=4/\lambda,\qquad
   \lambda^j D_j=4/\lambda+z(1-\lambda^j)
                           +\sum_{l<j}\frac{\lambda^l}{D_l-1}.       \tag{7}
$$
This follows from $\lambda D_{j+1}=D_j+1+1/(D_j-1)$. We verify nonvanishing and the uniform estimates used with (7). Since $|\lambda|\le e^{-c/R}$ for some $c>0$,
$$
                  |z(1-\lambda^j)|\ge c_1\min(j,R).
$$
Choose $c_2>0$ small compared to $c_1$ and one. If $|D_l-1|\ge c_2(1+\min(l,R))$ up to $l<j$, the sum on the right of (7) is $O_{c_2}(1+\log(1+\min(j,R)))$ by splitting at $R$. Thus for $\min(j,R)$ larger than a fixed threshold the same bound from below holds for $|D_j-1|$ by (7), with $D_j$ nonzero. For the initial finite list take $R$ sufficiently large and use convergence to the real recursion at $\lambda=1$, starting at four and increasing by at least one at each step. This proves the bounds inductively.

For $R$ comparable to $\sqrt n$ in the sector, (7) now gives
$$
          E_n(z)=\frac{\lambda^{n+1}}{z}
                \left(1+O\left(\frac{\log n}{\sqrt n}\right)\right)
             =\frac1z e^{-n/z-n/(2z^2)}
                \left(1+O\left(\frac{\log n}{\sqrt n}\right)\right). \tag{8}
$$

## 4. Evaluation on the upper ray

At fixed $m$, use $z=(1+i)x$, $x=\sqrt{n/(4\pi m)}\,t$. For $1/2\le t\le2$, (8) gives the integrand including the differential
$$
       e^{-(1-i)s_m(t+1/t)}e^{i\pi m/t^2}
                 \left(1+O_m\left(\frac{\log n}{\sqrt n}\right)\right)
                  \frac{dt}{t}.                                      \tag{9}
$$
For $E_n(z\pm u)$ the same absolute upper bound up to a constant applies, since the change of $n/z$ in the exponent is bounded uniformly for $u$ in the chosen compact set.

Here are bounds outside that interval, also for the two shifts. Bounded portions of the paths give $O_m(e^{-cn})$ by (3). For $x$ large enough,
$$
        \log|\lambda((1+i)x\pm u)|=-1/(2x)+O(x^{-2})
                          \le -\frac{9}{20x}.
$$
Thus by (3) the absolute integrand with its oscillatory factor is bounded by $C_m\sqrt n \exp(-s_m(t+0.9/t))dt$. For $0<t<1/2$ and $t>2$ the exponent function is bounded below by $2.3$ and increases at least linearly toward infinity for $t>2$. These parts are exponentially smaller than the main scale. The same estimates work for the remainder of the geometric sum in (5) by putting $m=M+1$, since $1-e^{2\pi i z}$ is bounded away from zero along $\Gamma$. On the central interval the integral of the absolute bound from (9) is $O_m(n^{-1/4}e^{-2s_m})$. This proves the first line of (6), using reflection on the lower path.

Finally use $r=\sqrt t-1/\sqrt t$, taking the central interval onto a symmetric interval about zero. Then $t+1/t=2+r^2$ and $dt/t=2\,dr/\sqrt{4+r^2}$. Replace the smooth factor $2 e^{i\pi m/t^2}/\sqrt{4+r^2}$ by its constant $(-1)^m$ and its linear term, which integrates to zero. The quadratic remainder costs $O_m(s_m^{-3/2}e^{-2s_m})$ by absolute integration. The remaining full Gaussian integral after factoring out $e^{-2(1-i)s_m}$ is
$$
       \sqrt{\frac{\pi}{(1-i)s_m}}
                =\left(\frac{\pi}{2mn}\right)^{1/4}e^{i\pi/8}.
$$
Extending to the full line costs an exponentially smaller term. This proves (6).

## 5. Isolating a higher oscillation

Since $\sin^2(\pi m u)$ is a polynomial of degree $m$ in $v=\sin^2(\pi u)=-\pi^2/(4(X-x_*))$, each successive integral can be isolated by a Taylor coefficient in $v$. The coefficient of $v^m$ in $\sin^2(\pi m u)$ is $(-4)^{m-1}$, by the first-kind Chebyshev polynomial at $1-2v$. Thus, interpreting the even functions locally in $v$,
$$
     [v^m](\mathcal R_n-Z)
       = 2\cdot 4^m\left(\frac{\pi}{2mn}\right)^{1/4}e^{-2s_m}
          \left(\cos(2s_m+\pi/8)+O_m(n^{-1/2}\log n)\right).        \tag{10}
$$
Indeed (6) with $M=m$ eliminates the lower harmonics exactly before evaluating $I_{n,m}$. The expansion of $Z$ shows that each limiting coefficient here involves only finitely many odd zeta values and powers of $\pi$.

The oscillatory term in (10) changes sign infinitely often for each fixed $m$, because $2s_m$ increases to infinity with steps tending to zero. This gives a direct check on any monotonicity argument for the projected coefficients. There is also a limitation in trying to recover the area's constant from this expansion. The estimates are local in the open strip and at each fixed harmonic. [The norm lower bound](CardioidPeriod.md#4-the-norm-grows-despite-the-fixed-point-formula) diverges even as all the displayed coefficients converge. The normalized area of the remaining components has not been evaluated by this argument.
