# Two time scales at the cusp

Informal argument, January 2027. In the notation of [OrbitCharacter](OrbitCharacter.md),
$$
 b=1/4,\qquad p(t)=b-\frac1{4t^2},\qquad
       H_n(t)=P_n(p(t))-P_n(b),\qquad N=n+\log n .
$$
Here $N$ denotes the effective time in the main cardioid. We compare this time with the escape time immediately outside the cusp. The logarithmic term in $N$ makes a difference in the transition calculation.

## 1. The attracting side

Put
$$
                 g(z)=\frac1{2z}\coth\frac1{2z}-1.
$$
Uniformly for $t/n$ in any compact subset of $\Re z>0$,
$$
 \boxed{\displaystyle
           H_n(t)=-\frac1N g(t/N)+O(n^{-2}).}                       \tag{1}
$$
The estimate also holds with derivatives of any fixed order in the scaled variable, by Cauchy's estimate on a slightly larger compact subset.

Set $h=1/(2t)$, $q_j=1/2-P_j(p(t))$ and $q_{-1}=1/2$. Then
$$
  q_{j+1}=q_j-q_j^2+h^2 .
$$
Write $q_j^0$ for this orbit at $h=0$. Since $1/q^0_{j+1}=1/q^0_j+1/(1-q_j^0)$, one first obtains $q_j^0\le 1/(j+3)$ for $j\ge0$, then $1/q_j^0=j+O(\log(j+2))$. Substitution once more gives
$$
                     1/q_n^0=n+\log n+O(1)
$$
by summability of the errors in replacing $q_j^0/(1-q_j^0)$ by $1/(j+1)$.

Fix constants $c,C>0$ with $\Re h\ge c/n$ and $|h|\le C/n$ on the compact set. For $0\le j\le m=\lfloor\epsilon n\rfloor$ with $\epsilon>0$ sufficiently small,
$$
                    |q_j-q_j^0|\le2(j+1)|h|^2 .
$$
Indeed the next error is at most the current error plus its square plus $|h|^2$, since $0\le 1-2q_j^0\le1$. This proves the bound by induction when $2(m+1)|h|\le1$.

For the remaining times use
$$
           r_j=\frac{q_j-h}{q_j+h},\qquad
           r_{j+1}=r_j\frac{1-q_j-h}{1-q_j+h}.
$$
Denominators are nonzero through time $m$ since $q_j^0$ dominates both the early error and $|h|$ on that interval for small $\epsilon$. In that interval,
$$
         \log\frac{1-q_j-h}{1-q_j+h}
                        =-\frac{2h}{1-q_j}+O(n^{-3})
$$
using the logarithm near one. Through $m-1$ the sum of $(1-q_j)^{-1}$, starting at $-1$, is $m+\log n+O(1)$ by the early error and the reciprocal recurrence. Thus $|r_m|\le\exp(-c\epsilon)$ for all sufficiently large $n$, using $r_{-1}=1+O(1/n)$. Whenever $|r_j|\le\exp(-c\epsilon)$ the inverse $q_j=h(1+r_j)/(1-r_j)$ is $O(1/n)$, and the displayed logarithm has negative real part. This proves the same bounds up to time $n$.

Consequently $r_n=\exp(-2hN+O(1/n))$. Since $\Re(hN)$ stays positive and bounded away from zero,
$$
        q_n=h\coth(hN)+O(n^{-2}).
$$
Take $H_n=q_n^0-q_n$ to get (1).

## 2. The escaping side

Let $G$ be the parameter Green function normalized by $G(\Psi(w))=\log|w|$, with $\Psi$ the normalized inverse exterior map. For $y$ real tending to positive infinity,
$$
 \boxed{\displaystyle
       G(p(iy))\asymp 2^{-2\pi y},\qquad
       G(p(u))\le G(p(i|u|)).}                                      \tag{2}
$$
The inequality follows by $|p(u)|\le b+1/(4|u|^2)$ and nonnegative coefficients of $P_j$, passing to the limit of $2^{-j}\log^+|P_j|$.

For the first assertion set $\alpha=1/(2y)$ and consider
$$
     s_{j+1}=s_j+s_j^2+\alpha^2,\qquad
          s_j=P_j(b+\alpha^2)-1/2,\qquad s_{-1}=-1/2 .
$$
The real transit from a fixed small negative level to the opposite positive level takes $\pi/\alpha+O(1)$ steps. To see this choose $0<\epsilon<1/16$, use $f(s)=s^2+\alpha^2$ and set
$$
             A(s)=\alpha^{-1}\arctan(s/\alpha)+\tfrac12\log f(s).
$$
For $|s|\le\epsilon$ and sufficiently small $\alpha$,
$$
   \begin{aligned}
   A(s+f(s))-A(s)
     &=\int_0^1\frac{1+s+t f(s)}{1+2ts+t^2 f(s)}\,dt
       =1+O(f(s)).
   \end{aligned}
$$
Indeed the linear term $(1-2t)s$ integrates to zero. The errors sum to $O(1)$ since the increments telescope. At entry and exit both endpoint moduli are bounded above and away from zero, so the net change of $A$ is $\pi/\alpha+O(1)$. Entry from $-1/2$ and the rest of the transit up to $s\ge3$ take bounded time by $f(s)\ge\epsilon^2$ outside the central interval. For entry, monotonicity of $s\mapsto s+s^2+\alpha^2$ on $[-1/2,0]$ also bounds the overshoot by $\epsilon^2+\alpha^2$.

At the first index $j$ with $s_j\ge3$, the iterate $P_j$ is in a fixed compact interval above three. Thereafter $P_j^2\le P_{j+1}\le 2P_j^2$, so $G$ is bounded above and below by positive constants times $2^{-j}$. This proves (2). In particular on the exterior region
$$
              c=\Psi(w)=p(u),\qquad |w|\ge \exp(1/2^n)
$$
we have
$$
                   |u|\le (n+C)/(2\pi)                              \tag{3}
$$
with an absolute constant $C$. Also $|\Re u|\le1/2$, since the other two half-planes map into the main cardioid. No angular regularity of the boundary has been used.

## 3. The sign test

For an integer lag $\ell\ge1$ let
$$
        D_n(u)=\frac{H_n(\ell+u)+H_n(\ell-u)}{2H_n(\ell)}.
$$
It is even, so on the exterior write $D_n(w)$ also for its composition with $p(u)=\Psi(w)$. We use
$$
   \begin{aligned}
      f(x,y)&=\Re\left(\frac{\pi}{x+iy}\coth\frac{\pi}{x+iy}-1\right),\\
      x_n&=2\pi\ell/N,\qquad y_n=2\pi\Im u/N .
   \end{aligned}
$$
For $\ell/n$ in a compact subinterval of $(0,\infty)$ and $|\Im u|=O(n)$ within the strip, (1) gives
$$
                 D_n(u)=\frac{f(x_n,y_n)}{f(x_n,0)}+O(1/n).         \tag{4}
$$
The denominator is strictly positive. In fact replacing $\pm\Re u$ by zero in the main terms of (1) gives the error stated in (4), by uniform derivative bounds. This estimate is complex in modulus.

Suppose $\ell=\lambda n+O(1)$ where $\lambda>0$ is fixed and set $x=2\pi\lambda$. The sign test for convergence will be either
$$
     f(x,y)>0\quad(0\le y\le1)
$$
or
$$
   f(x,y)>0\quad(0\le y<1),\quad f(x,1)=0,\qquad
                x f_x(x,1)+ f_y(x,1)<0,\quad f_y(x,1)<0.           \tag{5}
$$
In both cases, on $|w|\ge r=\exp(1/d)$, $d=2^n$, the following bounds hold for large $n$:
$$
     \Re D_n\gtrsim\frac{\log n}n,\qquad
     |D_n|\lesssim1,\qquad
     |\log D_n|\le\log n+C .                                       \tag{6}
$$
For the strict test use compactness, (3), (4) and evenness in $y$. In the second test the largest possible $|y_n|$ from (3) is at most
$1-(\log n)/n+O(1/n)$. Near that endpoint $f$ decreases in its second argument, and $x_n=x-x(\log n)/n+O(1/n)$. Taylor expansion at the endpoint gives a positive lower bound of order $(\log n)/n$. Away from the endpoint use compactness. This proves (6) for the branch of the logarithm vanishing at infinity.

There is a better bound in the remaining part of the exterior. For a small constant $\epsilon>0$,
$$
          |\log D_n|\lesssim |u|^2/n^2 \qquad(|u|\le\epsilon n).     \tag{7}
$$
Indeed (1) bounds $D_n$ on a fixed small disk in $u/n$, where both translated arguments stay in the attracting half-plane after scaling. Now use evenness and $D_n(0)=1$.

## 4. Convergence with a linear lag

For $1\le k\le d-2$ let $z_{k,\ell}$ be the rational coefficients of [CuspCharacter](CuspCharacter.md), and use $b_k=[w^{-k}]\Psi$. Both tests in §3 imply
$$
        \boxed{\displaystyle
          \sum_{k=1}^{d-2}\frac{|d(z_{k,\ell}-b_k)|^2}k\to0 .}        \tag{8}
$$
Thus $\sum k|z_{k,\ell}-b_k|^2\to0$ on this block, and the unrounded area sum tends to $|M|/\pi$ by the area theorem.

Here are the details. Let $L(w)=\log D_n(w)$. The exact comparison at infinity in [CuspCharacter §1](CuspCharacter.md#1-exact-coefficient-comparison) reads, with $\alpha=k/d$,
$$
     d(z_{k,\ell}-b_k)
         =-[w^{-k-1}]\Psi'(w)\frac{\exp(\alpha L(w))-1}{\alpha}.
$$
The dependence of $\alpha$ on $k$ prevents immediate use of Parseval. For $j\ge1$ set
$$
    h_j=\Psi' L^j/j!,\qquad h_j^*=h_j-\big([w^{-1}]h_j\big)/w .
$$
In the last expression the subtracted term means the Laurent coefficient times $w^{-1}$. Only $j=1$ can have a nonzero such coefficient, which is $O(n^{-2})$ by (7). With $dm=dA/\pi$,
$$
   \sum_{k\ge1}\frac{|[w^{-k-1}]h_j|^2}{k}r^{-2k}
               =\int_{|w|>r}|h_j^*|^2dm .
$$
Since $r^k\le e$ on the retained block and $\alpha^{j-1}\le1$, the square root of the sum in (8) is bounded above by $e\sum_{j\ge1}\|h_j^*\|_2$, with these exterior norms.

Fix $1<s<5/2$. On $r<|w|\le3$ it is enough to estimate
$$
             \int |\Psi'|^2\big(e^{s|L|}-1\big)^2 dm ,
$$
because $|L|^j/j!\le s^{-j}(e^{s|L|}-1)$ and we can sum a geometric series. The subtracted term costs $O(n^{-2})$ in norm there. Where $|u|\le\epsilon n$ the integral tends to zero by (7) and dominated convergence, using integrability of $|\Psi'|^2$ on the fixed annulus $1<|w|\le3$. Where $|u|>\epsilon n$ we have $|c-b|\lesssim n^{-2}$. This portion of the physical plane lies outside the main cardioid, whose complement has angular width $O(\sqrt t)$ at distance $t$ from $b$ by [CuspCharacter §3](CuspCharacter.md#3-what-the-corrections-measure). Its area is $O(n^{-5})$, so the integral is $O(n^{2s-5})$ by (6).

On $|w|\ge3$, (7) gives $|L|\lesssim n^{-2}/|w|$ and $\Psi'$ is bounded. Thus the sum of norms for $j\ge2$ here is $O(n^{-4})$. The remaining $h_1^*$ is $O(n^{-2}/|w|^2)$ by the maximum principle at infinity applied after subtraction. This proves (8).
