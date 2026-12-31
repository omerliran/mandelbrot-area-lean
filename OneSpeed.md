# One multiplier target without tracking roots

31 December 2026. Informal. Let $f_c(z)=z^2+c$, $dm=dA/\pi$, $M$ be the Mandelbrot set, $a=m(M)$, $H_p$ the locus of attracting cycles of exact period $p$, and $a_p=m(H_p)$. We give a positive rule involving only roots and derivatives of polynomials at **one common positive target**, with no continuation and no pairing across different targets or periods. A second rule uses only positions, at three targets. Finally §5 keeps both the target $1/2$ and the iterate fixed while increasing the derivative order. The resulting limits are not finite evaluations of $a$.

The positive sum in (1) is the sum of [ReciprocalTrace (5)](ReciprocalTrace.md#4-a-rational-sum-that-survives-coalescence). That paper already proves convergence for the dyadic targets below and a measure limit. Here we separate the exponentially small sampling error from the period error at one phase, project onto either coordinate, and derive two versions using different finite data. [Exact arithmetic checks](check_root_loop.py) test the relevant polynomial identities through iterate five.

Use the marked polynomial
$$
 Q_n(c,v)=\operatorname{Res}_z(f_c^n(z)-z,(f_c^n)'(z)-v)
$$
and let $P_n$ be its monic squarefree part in $c$ over $\mathbb Q(v)$. In every root sum retain the multiplicities from $Q_n$. For $0<v<1$ put
$$
               r_n(c,v)=-v\frac{\partial_v P_n}{\partial_c P_n}(c,v),
           \qquad V_n(v)=\sum_{Q_n(c,v)=0}|r_n(c,v)|^2.
$$
Here $r_n$ is the derivative of the root with respect to $\log v$. The squarefree reduction only serves to compute that derivative. A constant multiple of (1) in [RootLoop](RootLoop.md) works equally well.

For $T\ge1$ and $N\ge1$ one has
$$
 \boxed{\displaystyle
 \left|2T\sum_{n\le N}\frac{V_n(e^{-T})}{n}-a\right|
 \le C\left(a e^{-\gamma\sqrt T}
                +\sum_p a_p\min(1,Tp/N)\right)}                       \tag{1}
$$
for absolute $C,\gamma>0$. This also holds for $N=\infty$ with the second term zero. It holds unchanged if we replace $|r_n|^2$ by $2(\Re r_n)^2$ or $2(\Im r_n)^2$. The latter discards every real root.

Thus along $T=k\log 2$, $N=k^2$, the rule uses one rational target $2^{-k}$ at every iterate, ordinary algebraic numbers and $\log 2$. Only summability of $a_p$ is needed to make the error tend to zero. The estimate in $\sqrt T$ concerns the sampling error alone. It supplies no effective convergence rate for the period tail.

## 1. The elementary summation behind the rule

For $s\ge1$ let
$$
 f_s(y)=y^{-2}e^{-s/y},\qquad h_s(y)=\Phi(s/y),
 \qquad\Phi(t)=2e^{-t}-3e^{-2t}+e^{-4t}
$$
on $y>0$ and extend both by zero to $y\le0$. Then
$$
 \sum_{q\ge1} f_s(q)=\frac{1+O(e^{-\gamma\sqrt s})}{s},
 \qquad
 \sum_{q\ge1} h_s(q)=s(2\log 2+O(e^{-\gamma\sqrt s})).              \tag{2}
$$
Indeed both functions and their first two derivatives are integrable, with decay at least quadratic at infinity. Their periodizations have absolutely convergent Fourier series. The two integrals are $1/s$ and $s\int_0^\infty\Phi(t)\,dt/t^2$. For the second integrate by parts, using $\Phi(0)=\Phi'(0)=0$. The resulting combination of exponential differences divided by $t$ integrates to $2\log 2$. Also $\Phi(t)=x(x-1)^2(x+2)\ge0$ for $x=e^{-t}$ and real $t$.

For frequency $j>0$ rotate the contour in the integral with $e^{-2\pi i j y}$ to $y=u e^{-i\pi/4}$. The large and small arcs vanish by quadratic decay and exponential flatness respectively. In this sector $|\Phi(t)|\le C |t|^2 e^{-\Re t}$ when $|\arg t|\le\pi/4$. The absolute integrands are bounded by
$$
             C u^{-2}\exp(-s/(\sqrt2 u)-\sqrt2\pi j u)
$$
for the first function and $C s^2$ times this for the second. Reserve half the $s/u$ exponent for integration and apply the arithmetic-geometric mean inequality to the rest. This bounds the Fourier coefficients by $C s^{-1} e^{-\gamma_0\sqrt{sj}}$ and $C s e^{-\gamma_0\sqrt{sj}}$ respectively. Summing both signs proves (2).

## 2. The speed rule

For a component $U$ of period $p$ write its inverse multiplier chart as $g(w)=b+\sum_{k\ge1}u_k w^k$, $s_U=|u_1|$. We use
$$
 |u_k|\le C s_U R^{-k}\quad (k\ge1),\qquad
 s_U^2\le m(U)=\sum_{k\ge1}k|u_k|^2\le C s_U^2
$$
with common $R>1$, from [UniformContacts §1](UniformContacts.md) and the area change of variables. We use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) only for $\sum_p a_p=a$. Without this input the rules compute the area of the attracting locus.

A root in $U$ requires $n=pq$, and at $v=e^{-T}$ the roots from $U$ are precisely
$$
      c=g(w),\qquad w=\zeta e^{-T/q},\quad\zeta^q=1,
       \qquad r_n(c,v)=w g'(w)/q .                                \tag{3}
$$
Each has multiplicity $p$ because all $p$ marks on the cycle occur and the multiplier is a coordinate. Conversely every root comes from the unique attracting cycle. The leading coefficient of $Q_n$ in $c$ is independent of $v$ by growth of periodic points at infinity. Thus no specialization issue arises in passing to $P_n$ on this interval. In detail, the product over all distinct germs has coefficients in $\mathbb Q(v)$ by symmetry and they are integral over $\mathbb Q[v]$ by monicity after scalar normalization. The explicit $q$ distinct germs on each $U$ stay disjoint on this interval and exhaust the roots.

At $N=\infty$ the contribution to the speed rule from $U$ is
$$
    2T\sum_{q\ge1}\frac1{q^2}
       \sum_{\substack{k,j\ge1\\ k\equiv j\bmod q}}
                   kj u_k\bar u_j e^{-T(k+j)/q}.                     \tag{4}
$$
All expansions converge absolutely. In the off-diagonal terms $k+j\ge q$. Thus their total is $O(T e^{-T}s_U^2)$. The entire expression for the holomorphic squares $r_n^2$ has $q\mid k+j$ and costs at most the same bound, even with arbitrary truncation in $q$. This proves the assertion about real and imaginary speeds since $2(\Re r)^2=|r|^2+\Re(r^2)$ and $2(\Im r)^2=|r|^2-\Re(r^2)$.

For $j=k$ use the first part of (2) at $s=2Tk$. This gives $(1+O(e^{-\gamma\sqrt T}))m(U)$ for the diagonal terms. The tail $q>N/p$ costs at most $CTs_U^2 p/N$ by boundedness of $g'/s_U$ and at most $C m(U)$ by positivity and the full estimate. This proves (1) after summing.

For a fixed target $e^{-T}$ the infinite series has a useful exact separation. In the Laplace variable $x$, its part on $0<x<1$ is a discrete sum with no off-diagonal coefficients. More precisely, if $d_k=\sum_U |u_{Uk}|^2$ and $D_r=\sum_{m\ge1}d_{rm}$, then
$$
 \sum_{n\ge1} V_n(e^{-T})/n
 =\sum_{\substack{r,s\ge1\\(r,s)=1,\ 2r<s}}
           (r/s)^2 D_r e^{-2rT/s} + O(a e^{-T}).                     \tag{5}
$$
The omitted term is the Laplace transform of a finite signed measure supported on $[1,\infty)$ of variation at most $C a$. In (4) group $k/q$ in lowest terms and divide by $2T$. The weights obey $\sum_r\varphi(r)D_r=a$ by $\sum_{r\mid k}\varphi(r)=k$. Even the part below frequency one contains the unknown chart norms.

## 3. Recovery of all area moments

For any polynomial $P$, choose a primitive $A$ with $A'=P$. Replacing $g$ by $A\circ g$ in (4) proves
$$
 \lim_{\substack{T\to\infty\\N/T\to\infty}}
 2T\sum_{n\le N}\frac1n
         \sum_{Q_n(c,e^{-T})=0}|P(c)r_n(c,e^{-T})|^2
                          =\int_M |P|^2\,dm .
$$

Indeed $A\circ g-A(b)$ has a geometric coefficient bound with constant $C_P s_U$, and its Dirichlet integral is $\int_U |P|^2 dm$ by univalence of $g$. The same error as in (1) holds with a constant depending on $P$. Polarization gives all mixed polynomial moments. By approximation by polynomials in $c,\bar c$ on the compact set $M$ and (1), the measures placing mass $2T|r_n|^2/n$ at each marked parameter root converge weakly to $\mathbf1_M dm$. Here the projection to one coordinate in (1) was only for the total mass. Projecting the speed before multiplying by an arbitrary nonconstant weight need not yield the correct measure.

## 4. A derivative-free rule at three targets

Set
$$
    J_n(T)=\sum_{Q_n(c,e^{-T})=0}|c|^2,\qquad
    \mathcal J_N(T)=\sum_{n\le N}\frac{2J_n(T)-3J_n(2T)+J_n(4T)}{n}.
$$
Then
$$
 \boxed{\displaystyle
 \left|\frac{\mathcal J_N(T)}{4T\log 2}-a\right|
 \le C\left(a e^{-\gamma\sqrt T}
        +N^2 e^{-T}/T+\sum_p a_p\min(1,Tp/N)\right).}                \tag{6}
$$
In particular the same rational sequence $T=k\log 2$, $N=k^2$ works. This time we can simply list the three multisets of roots with multiplicities and take their squared Euclidean norms. There is no labeling or squarefree reduction.

In (3) the factor $p/n$ combined with the $q$ roots gives the grid **average** of $|g(w)|^2$. The constant $|b|^2$ cancels. The linear terms for all components of a given period use the cancellation
$$
           \left|\sum_{U:\,p(U)=p}\bar b_U u_{Uk}\right|
                      \le Cp R_0^{-k},\qquad R_0>1 ,
$$
from [PeriodTrace (6)](PeriodTrace.md#4-cancellation-among-components-of-one-period). Only $k$ divisible by $q$ survive the average. Their total contribution in absolute value, after grouping by $p$, is bounded by $C e^{-T}\sum_{pq\le N}pR_0^{-q}\le C N^2 e^{-T}$. Terms with $k,j>0$ and $k\ne j$ cost $O(s_U^2 e^{-T})$ per component summed over all $q$, since $k+j\ge q$ and half the geometric decay makes the sum over $q$ finite.

On the diagonal we get
$$
                 \sum_{k\ge1}|u_k|^2\sum_{q\le N/p}\Phi(2Tk/q).
$$
By (2) the full sum is $4T(\log 2)m(U)+O(Te^{-\gamma\sqrt T}m(U))$. The omitted positive part is bounded by the full sum and also by $C T^2 (p/N)\sum k^2|u_k|^2$ using $\Phi(t)\le C t^2$. The last sum is at most $C s_U^2$. Dividing by $4T\log 2$ proves (6).

For $n\ge3$ one may replace $|c|^2$ by $2(\Im c)^2$ in the numerator of (6) **exactly**. At infinity all marked multipliers $L_y=(f_c^n)'(y)$ have modulus comparable to $|c|^{n/2}$ for fixed $n$. Since $\sum_y(1-L_y)^{-1}=0$ by partial fractions of $1/(f_c^n(z)-z)$ at generic $c$, we have $\sum_y 1/L_y=O_n(|c|^{-n})$. Therefore
$$
             Q_n(c,v)/Q_n(c,0)=1+O_{n,v}(|c|^{-n}).
$$
Newton's identities imply that $\sum c^2$ is independent of the target for $n\ge3$. Subtract its real part, using $2-3+1=0$. For $n=1,2$ the change costs $O(e^{-T})$ before normalization by polynomial dependence of the Newton sums. So (6) also holds with only imaginary coordinates. Neither the holomorphic power sums nor the removal of real parameters evaluates the surviving positive mass in (1).

## 5. One fixed list of simple roots, with higher derivatives

Here we can keep $v=1/2$ throughout. For a fixed $n$ let $x$ run over the **distinct** roots of $P_n(c,1/2)$, and denote by $x(v)$ the root germ with $x(1/2)=x$. Set
$$
  A_n=\sum_{p\mid n}a_p,\qquad
  \rho=2^{-1/n},\qquad B(z)=\frac{\rho-z}{1-\rho z},\qquad
  h_{x,j}=[z^j]x(B(z)^n).
$$
These are algebraic data at that single list. At degree $j>0$ in $P_n(x(B(z)^n),B(z)^n)=0$ the only coefficient of $h_{x,j}$ is $(P_n)_c(x,1/2)\ne0$, so ordinary polynomial arithmetic gives them successively. Then for $L\ge1$
$$
     \boxed{\displaystyle
       0\le A_n-\frac1n\sum_x\sum_{j=1}^L j|h_{x,j}|^2
                            \le C e^{-\gamma L/n^2}A_n.}           \tag{7}
$$
In fact the $q=n/p$ germs on $U$ are $g_U(\zeta B(z)^p)$ for $\zeta^q=1$. This identifies them at zero and extends them across the point $B(z)=0$ with no choice of branches. Each has Dirichlet integral $p\,m(U)$ on the disk because the map into the chart is proper of degree $p$. Multiplying by $q/n$ gives $m(U)$, proving (7) with zero error for the infinite sum.

On $|z|\le1+\delta/n^2$, for a sufficiently small absolute $\delta>0$, one has
$$
    |B(z)|^2=1+\frac{(1-\rho^2)(|z|^2-1)}{|1-\rho z|^2}
                                 \le1+C\delta/n
$$
since $1-\rho\ge1/(2n)$ and $1-\rho^2\le2(\log2)/n$. Thus $|B|^p$ lies inside the common chart extension disk after decreasing $\delta$. The energy on the larger disk is bounded by $C p s_U^2$ by change of variables since the rational function $\zeta B^p$ covers each point at most $p$ times. The tail is therefore bounded by $C p s_U^2(1+\delta/n^2)^{-2L}$ for each germ by Parseval. This proves (7).

### A uniform error using the multiplicities

For (8) take each root $x$ with its marked multiplicity $p$ in $Q_n$. It determines $q=n/p$. Fix a rational $R>1$ strictly inside the common disk for the chart derivative bound. Put
$$
 r=1/R,\qquad d=2^{-1/q}/R,\qquad C_q(z)=R\frac{d-z}{1-dz},
       \qquad H_{x,L}(z)=\big[x(C_q(z)^q)\big]_{\le L},
$$
retaining the Taylor polynomial at zero. Again the argument of the root germ has value $1/2$ there. The inverse image of the unit disk under $C_q$ is the disk with center $b_q$ and radius $t_q$ where
$$
 b_q=\frac{d(1-r^2)}{1-d^2 r^2},\qquad
 t_q=\frac{r(1-d^2)}{1-d^2 r^2},\qquad
 b_q+t_q=\frac{r+d}{1+rd}\le\theta=\frac{2r}{1+r^2}<1 .
$$
Then
$$
 \boxed{\displaystyle
    \left|\frac1n\sum_{x\ {\rm marked}}\sum_{j=1}^L
         j\left|[s^j]H_{x,L}(b_q+t_qs)\right|^2-A_n\right|
                              \le C\theta^L A_n.}                    \tag{8}
$$
Indeed the full germ is $g_U(\zeta C_q(z))$. Its Dirichlet integral on the smaller disk is $m(U)$ and on the unit disk at most $C s_U^2$ by the common bound. On $|z|\le\theta$ the derivative of the omitted part has squared integral at most $C\theta^{2L}s_U^2$. Comparing the two norms on the smaller disk and squaring costs $C\theta^L s_U^2$. The finite sum evaluates the polynomial's integral there exactly, and the $q$ germs with multiplicity $p$ supply the factor $n$.

One may take $L=m^4$, $R=1+1/m$ without knowing a numerical collar width. The bound then holds for all sufficiently large $m$ with $\theta^L\le e^{-c m^2}$. Taking $n$ divisible by $1,\ldots,m$ and retaining only multiplicities at most $m$ computes the area through that period cutoff with this error. The proof also works for any subcollection of multiplicities. For a polynomial moment replace the germ by the composition with its primitive as in §3.

Neither (7) nor (8) needs the root permutation of [RootLoop](RootLoop.md). They still require the complex conjugate of the coefficients of each **individual** root. For example, in (7) on the period-two disk, the nonconstant coefficients for each $\zeta$ are $\zeta$ times coefficients independent of $\zeta$. Their ordinary squares sum to zero for $q>2$, while the absolute squares in (7) yield exactly $1/16$ as $L\to\infty$. Thus replacing the inner product by an ordinary algebraic power sum would already miss a known component.
