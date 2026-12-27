# When the shifted roots reach an entire small copy

Informal proof, December 27. I compared the [cubic law](CubicTip.md) with the squared-modulus sum at the same negative targets. The cubic law is already present when the shifted root lists miss **every fixed compact region** in the coordinates of the small copy. The transition to its area takes around $n\log_2 n$ iterations for the copy of period $n+1$. There is an explicit gamma factor. It smooths the ordinary area series over a narrow range and leaves the unknown endpoint intact.

Let $P_0(c)=c$, $P_{m+1}(c)=P_m(c)^2+c$, $f_c(y)=y^2+c$, $dm=dA/\pi$. Write $G$ for the parameter Green function extended by zero, $\Phi$ for the exterior map, $\Psi(z)=z-1/2+\sum_{l\ge1} b_l z^{-l}$ for its inverse and
$$
      A(t)=m\{G\le t\}=e^{2t}-\sum_{l\ge1} l b_l^2 e^{-2lt},
       \qquad t\ge0,\qquad a=A(0).
$$
Choose $b$ the second smallest real zero of $P_n$, $p=n+1$, $J=(f_b^n)'(b)$, $\Delta=1/(JP_n'(b))$. Use $w=(c-b)/\Delta$. These choices are the ones in [TiltedRoots](TiltedRoots.md#1-the-two-scales), where $J\sim (2/(3\pi))4^n$, $\Delta\asymp 16^{-n}$ and $b+2\asymp4^{-n}$.

* If $m/n-\log_2 n\to-\infty$, neither root list $P_m=-D,-D^2$ with $D=2^m$ has a point in any fixed compact set in $w$, for all large $n$ provided $m\to\infty$. In particular this applies at $m=10n$.
* For the transition and the approach to $a$, use
$$
 \begin{gathered}
       r=\lfloor n/2\rfloor,\quad m=kp+r-1,\quad
       n\le N=2^{k-1}\le 2^{n/64},\quad L=\log D=m\log 2,\\
       \lambda=2^{r-1}/J,\qquad s=\frac{\log(L/\lambda)}N,
       \qquad H=2^{25n/16}.
 \end{gathered}
$$
Use $\eta(x)=\max(0,\min(1,2-x))$ for $x\ge0$. All inputs to the sums below are algebraic. Set
$$
     I_q=\sum_{P_m(c)=-D^q}|w|^2
               \eta\!\left(\frac{|P_{k-1}(w)|}{H}\right),\qquad
     W=\frac{I_2-I_1}{2L}.
$$
Roots have their usual multiplicities. The cutoff is one throughout $M$ in the $w$ coordinate for large $n$. The outer region is discarded to isolate this copy.

Let $U$ be uniform on $[1,2]$, $\Theta$ independent and uniform on $(-\pi/2,\pi/2)$, $X=\log(U/\cos\Theta)$. Uniformly in the indicated range,
$$
 \boxed{\displaystyle W=\mathbb E\,A(s+X/N)+O(2^{-n/32}).}             \tag{1}
$$
Equivalently with $K(z)=\mathbb E e^{zX}$,
$$
 \begin{aligned}
 K(z)&=\frac{2^{z+1}-1}{z+1}\,
   \frac{\Gamma((1-z)/2)}{\sqrt\pi\,\Gamma(1-z/2)}
                              &&(\Re z<1),\\
 W&=e^{2s}K(2/N)-\sum_{l\ge1}l b_l^2 e^{-2ls}K(-2l/N)
                                       +O(2^{-n/32}).
 \end{aligned}                                                        \tag{2}
$$
The removable first factor at $z=-1$ is $\log2$. The magnification of $s$ is $Ns=(3n/2)\log2+O(\log n)$. In particular if $N/n\to u$ in $[1,\infty]$ then $W\to A(3\log 2/(2u))$. The answer equals $a$ precisely when $N/n\to\infty$ in this range. More sharply,
$$
                   W-a=(A(s)-a)(1+O(1/n)).                           \tag{3}
$$
Thus even an exponentially accurate calculation of the lattice and angular corrections retains the leading error of the exterior area series at the effective height $s$.

## 1. Many consecutive returns

For bounded $w$ and $|Y|\le 2^{4n/5}$ the return in this coordinate is
$$
 T_w(Y):=J f_{b+\Delta w}^{p}(Y/J)
       =Y^2+w+O(2^{-2n}(1+|Y|^4)).                                   \tag{4}
$$
In fact [TipThreshold (7)](TipThreshold.md#2-uniform-upper-bound-at-every-intermediate-scale) gives this by the two-variable Taylor estimate at the center. The first derivatives give the two exact leading coefficients. Intermediate orbit entries through this return are bounded uniformly. After the first step the input is $c+Y^2/J^2$ with $c=b+\Delta w$, so both its difference from $-2$ and $c+2$ are $O(4^{-n})$. Apply the locally uniform two-variable estimate of [TipThreshold §1](TipThreshold.md#1-a-local-green-function-calculation) for each length $i\le n$ with the scaled arguments multiplied by $4^{i-n}$.

Write $Z_i=T_w^i(0)$. By (4), for $w$ in a fixed compact set, $\log(2+|Z_i|)\le C 2^i$ as long as the input bounds hold. If $m/n-\log_2 n\to-\infty$ and $i\le(m+1)/p$, then $2^i=o(n)$. This gives the input bounds by induction. The partial return is also bounded, proving the first assertion.

From now on take the $m$ of (1). We will use
$$
      |P_{i-1}(w)|\le 4 e^{2^{i-1}G(w)},\qquad
      |P_{i-1}(w)-\Phi(w)^{2^{i-1}}|\le 3\quad(w\notin M),\quad i\ge1 .
$$
Indeed the second difference is bounded by three on approach to the boundary and at infinity, by the Faber expansion in [HarmonicTip](HarmonicTip.md#2-all-times-follow-the-real-model-in-mean-square), including the constant correction for $i=1$. Apply the maximum principle. On $M$ all iterates are at most two in modulus.

Work on $|P_{k-1}(w)|\le3H$. Then $e^{NG(w)}\le4H$, so $w$ stays in a fixed compact set since $N\ge n$. Put $R_i=e^{2^{i-1}G(w)}$ for $1\le i\le k$, $e_i=|Z_i-P_{i-1}(w)|/R_i$. For $i<k$, $R_i\le\sqrt{4H}$. Whenever $e_i\le1$, we have $|Z_i|\le5R_i\le2^{4n/5}$ for large $n$. Since $R_{i+1}=R_i^2$, (4) gives
$$
 e_1=O(2^{-2n}),\qquad e_{i+1}\le9e_i+C2^{-2n}H,\qquad
                       e_k=O(2^{-3n/8}).
$$
Indeed $9^k=O(2^{n/16})$. This proves the induction for all the returns used here.

## 2. The terminal cosine and its roots

Let $t=\lambda P_{k-1}(w)$. Uniformly on the same set,
$$
              P_m(c)=2\cos t+O(2^{-5n/16}e^{|\Im t|}).                \tag{5}
$$
To see this, start the last $r$ steps at $y=Z_k/J$, of size $O(2^{-7n/16})$. With $v=\arccos(y/2)$ near $\pi/2$, compare $f_c^i(y)$ with $2\cos(2^i v)$. Divide the absolute error by $\exp(2^i|\Im v|)$. As long as this normalized error is at most one, the next one is bounded by five times the previous one plus $C4^{-n}$. Thus the last is $O(5^r4^{-n})=O(2^{-n/2})$ or smaller. Also
$$
 2^r v=2^{r-1}\pi-\lambda Z_k+O(2^r |y|^3)
       =2^{r-1}\pi-t+O(2^{-5n/16}),
$$
using $\lambda R_k=O(2^{n/16})$. This proves (5). On $G(w)>0$ one may replace $t$ throughout (5) by $\lambda\Phi(w)^N$, with the same error. On $M$ the first version shows directly that the targets cannot occur.

In the exterior $t=\lambda\Phi(w)^N$ coordinate each target $-D^q$ is represented by
$$
                 t_{h,\pm}=(2h+1)\pi\pm i q L,\qquad h\in\mathbb Z.
$$
For $|t_{h,\pm}|\le (5/2)\lambda H$ take the $N$ inverse branches $w=\Psi((t/\lambda)^{1/N})$ on the disk of radius $2^{-n/4}$ around this point. They are disjoint and remain in $|P_{k-1}(w)|\le3H$. On the disk, one of $e^{it},e^{-it}$ is of order $D^q$, with value $-D^q$ at the center. The other is $O(D^{-q})$. On its circle the sum of the dominant term and $D^q$ has magnitude at least $2^{-n/4}D^q/2$. By (5) and Rouché there is one root per branch in the disk. Conversely, for a root in the cutoff, (5) first implies $e^{|\Im t|}\asymp D^q$ by the triangle inequality, and then $e^{\mp it}/(-D^q)=1+O(2^{-5n/16})$ with the dominant sign. Hence every contributing root is counted in these disks.

We can use the central $t_{h,\pm}$ instead of the actual roots. The logarithmic change of the argument of $\Psi$ is $O(2^{-n/4}/(NL))$. Its modulus exceeds one by at least a constant times $n/N$, and it stays bounded. Cauchy's estimate for $\Psi$ therefore bounds the change of $w$ by $O(2^{-n/4})$. Also the cutoff may be replaced by $\eta(|t_{h,\pm}|/(\lambda H))$ at the same cost, since $|P_{k-1}(w)-t/\lambda|\le3$. There are $O(N2^{n/16})$ terms. Thus all the replacements together cost $O(2^{-11n/64})$ in each unnormalized sum.

## 3. Removing the cutoff and the lattice

Use $x_h=(2h+1)\pi/L$,
$$
     t(x,q)=s+\frac{\log(x^2+q^2)}{2N},\qquad Y=\lambda H/L,\qquad
     B(t)=e^{2t}+1/4+\sum_{l\ge1}b_l^2 e^{-2lt}.
$$
Here $t(x,q)$ denotes a real height. In each group of $N$ equally spaced arguments the mean squared modulus equals $B(t(x_h,q))+O(e^{-Ns/2})$. Indeed on the relevant circles the angular function is the restriction of
$\Psi(e^{t+i\theta})\Psi(e^{t-i\theta})$, bounded and analytic for $|\Im\theta|\le s/2$. Sum the geometric Fourier bounds on nonzero multiples of $N$. This error remains exponentially smaller than $2^{-n/32}$ even after summing over all the terms in the cutoff. We obtain, with $[F(q)]_1^2=F(2)-F(1)$,
$$
      W=\frac NL\sum_h
        \left[\eta\!\left(\frac{\sqrt{x_h^2+q^2}}Y\right)
                 B(t(x_h,q))\right]_1^2+O(2^{-n/32}).
$$
We may replace the cutoff by one **after** taking this difference. For $|x|\ge Y/2$ the change in $B$ when $q$ goes from one to two is $O((1+|x|)^{2/N-2}/N)$ by $B'=2A$. The change of the cutoff is $O(1/Y^2)$ on the transition, where $B$ stays bounded. For $|x|<Y/2$ both cutoffs are one. Thus the cost in $W$ is $O(Y^{2/N-1}+N/Y)=O(2^{-n/32})$, since $Y\asymp 2^{n/16}/L$ and $L=O(n^2)$.

Differentiate $B(t(x,q))$ in $q$ and integrate from one to two. This gives
$$
 W=\frac2L\sum_{h\in\mathbb Z}\int_1^2
        \frac{q}{x_h^2+q^2}A(t(x_h,q))\,dq+O(2^{-n/32}).             \tag{6}
$$
For each $q$ the integrand extends to $|\Im x|\le1/2$ using the principal logarithm, since $\Re(x^2+q^2)\ge3/4$ and $\Re t(x,q)>0$. The area series gives a uniform bound $C(1+|x|)^{-2+2/N}$ on the strip. Periodize on the mesh $2\pi/L$. Moving the Fourier integrals to the edges bounds the normalized sampling error by $O(\sum_{j\ge1} e^{-j L/2})$. Hence the main term in (6) is, up to this error,
$$
       \frac1\pi\int_1^2\int_{\mathbb R}
           \frac{q}{x^2+q^2}A(t(x,q))\,dx\,dq .
$$
The substitution $x=q\tan\theta$ proves (1). The beta integral and the elementary integral over $q$ give (2).

## 4. What remains of the error

Write
$$
      A(s)-a=e^{2s}-1+\sum_{l\ge1} l b_l^2(1-e^{-2ls}).
$$
All terms are nonnegative. In expectation the first term is increased by $e^{2s}(K(2/N)-1)=O(1/N)$, which is $O(1/n)$ times $e^{2s}-1$ since $s$ stays bounded and $Ns\asymp n$. By concavity each remaining term increases at most by the fraction $\mathbb E X/(Ns)$. Finally the absolute error in (1) is $o(s/n)$ by the upper restriction on $N$. This proves (3). Continuity and strict increase of $A$ give the claimed limits and the necessity of $N/n\to\infty$ for convergence to $a$.

For instance when $k=\lfloor n/64\rfloor$ the error $W-a$ is eventually positive and at least $c/n^6$ for some $c>0$ by the [cusp tail estimate](Research.md#why-the-cusp-matters). Yet the lattice replacement (1) costs only $O(2^{-n/32})$. This separates two quite different accuracies. One can sum the angular correction in the permitted functions and still face the full leading area error. It does not disprove a finite expression for $a$.

[Symbolic checks](check_tip_lattice.py) test the exact first-return coefficients, the cosine normalization, the lattice integral and the exponential margins used here.
