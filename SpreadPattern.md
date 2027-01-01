# A rational periodic pattern with a distributed area weight

1 January 2027. Informal argument. This gives a direct formula without Gram inversion for the problem in [Spread](Spread.md). Use $dm=dA/\pi$, $a=m(M)$, and parameter Faber polynomials $F_j$ with $F_j(\Psi(w))=w^j+O(w^{-1})$. Write $b_j=[w^{-j}]\Psi(w)$ for $j\ge1$, and $h_j=[w^j]H(\Psi(w))$ for the chosen polynomial $H$.

## 1. A polynomial using just one rational pattern

There is a direct affirmative answer to the weight question. Set
$$
 D=2^n,\quad r_k=1-2^{-k},\quad
 L_n=\sum_{k=1}^n\frac1k,\qquad
 \omega_{n,j}=\frac1{L_n}\sum_{k=1}^n\frac{r_k^{j-1}}k .
$$
Let $\chi(j)=1,-1,0$ as $j\equiv1,2,0\bmod3$. Use
$$
 \boxed{\displaystyle H_n(c)=-\sum_{j=2}^D
               \frac{\chi(j)\omega_{n,j}}{j}\,F_j(c).}             \tag{1}
$$
In particular **there is no first Faber mode**, and the full positive part is rational and independent of all unknown boundary data. Then
$$
 \boxed{\begin{aligned}
   &\int_M|H_n'(c)-1|^2dm(c)=O(1/L_n),\\
   &N_n=\sum_{j=2,\ 3\nmid j}^D\frac{\omega_{n,j}^2}{j}
        =\frac{2\log 2}{3}\frac{2n-L_n}{L_n^2}
                      +\frac{\log 3}{3}-1+O(1/L_n),\\
   &\sum_{j>D}j|h_{-j}|^2=o(1),\qquad
       N_n-\sum_{j=1}^D j|h_{-j}|^2=a+o(1).
 \end{aligned}}                                                     \tag{2}
$$
Thus the measures $|H_n'|^2\mathbf1_M dm$ tend to $\mathbf1_M dm$ in total variation. This is genuine spreading, including in the interiors of the attracting components. There is no exceptional-area assumption. If a first sum equal to one is preferred, divide $H_n$ by $\sqrt{N_n}$ and multiply the signed result by $N_n$. [Two-sided gaps](SpreadGaps.md) gives a version suppressing a growing prefix of both signs. The second sum in (2) still requires a new evaluation. In §3 the error after reduction to the ordinary Gronwall partial sum is made explicit.

## 2. Why the derivative converges on the whole set

Use the real symmetric Grunsky contraction $C$ of [Response](Response.md), and the operator $J$ from $\ell^2$ to $L^2(M,dm)$ given by $Je_j=F_j'/\sqrt j$. In this normalization
$$
       F_j(\Psi(w))/\sqrt j = w^j/\sqrt j
                      +\sum_{m\ge1} C_{mj}w^{-m}/\sqrt m,
       \qquad J^*J=I-C^2 .
$$
Write $B=Ce_1=(\sqrt j\,b_j)_{j\ge1}$. For $r\in(0,1)$ put
$$
    v(r)_j=\frac{\chi(j)r^{j-1}}{\sqrt j},\quad
    \zeta=\exp(2\pi i/3),\quad w_r=\zeta/r,\quad c_r=\Psi(w_r).
$$
By the derivative of the Faber generating series,
$$
    Jv(r)(c)=\frac{1}{i\sqrt3\,r}
              \left(\frac1{\bar c_r-c}-\frac1{c_r-c}\right).       \tag{3}
$$
Here $Jv(r)$ means its holomorphic representative on the interior and its $L^2$ value elsewhere. One can use the generating series uniformly on $M$ at every fixed radius greater than one, by applying Cauchy's estimate to the kernel on an intermediate circle uniformly separated from $M$. The poles approach the same real contact from opposite sides. The logarithmic average over $k$ in (1) makes their difference small in norm. In contrast, convergence of the individual difference in norm is unnecessary.

For the estimates let $T=I-C$. It is positive and $T^2\le2T$, $J^*J\le2T$. For $r\ne s$ the logarithmic Grunsky series gives
$$
 \begin{split}
 \langle v(r),T v(s)\rangle
  =\frac{2}{3rs}\Bigg(
    \log\frac{|c_r-\bar c_s|}{|c_r-c_s|}
     -\log\frac{|w_r-\bar w_s|}{|w_r-w_s|}
     +\log\frac{|1-rs\zeta^2|}{1-rs}\Bigg).
 \end{split}                                                        \tag{4}
$$
Indeed $\log((\Psi(w)-\Psi(v))/(w-v))=-\sum C_{ij}w^{-i}v^{-j}/\sqrt{ij}$. Insert the differences of conjugate arguments. The ordinary inner product of the two vectors gives just the last logarithm with the prefactor. The last two logarithms together are nonpositive. To see this compare
$$
  \frac{|s\zeta-r\bar\zeta|^2}{(s-r)^2}
      =1+\frac{3rs}{(s-r)^2}
      \ge 1+\frac{3rs}{(1-rs)^2}
      =\frac{|1-rs\zeta^2|^2}{(1-rs)^2}.
$$
On the diagonal the cancellation of the singular terms gives
$$
  \langle v(r),T v(r)\rangle
    =\frac{2}{3r^2}
       \log\left(
         \frac{|c_r-\bar c_r|}{|\Psi'(w_r)|\,|w_r-\bar w_r|}
                      \frac{|1-r^2\zeta^2|}{1-r^2}\right).          \tag{5}
$$

The upper ray satisfies
$$
             c_k:=c_{r_k}=-3/4+\pi i/k+O(k^{-3/2}).               \tag{6}
$$
Use the argument of [PrefixArea (5)](PrefixArea.md#2-radial-inputs-at-the-periodic-rays) with $L=-\log_2\log(1/r_k)=k+O(2^{-k})$ and $g'_V(1)=1/4$. Keep the error in [VelocityPairs (11)](VelocityPairs.md) before inversion. For the nearest odd index the strip displacement is $O(1)$, the error in the inverted coordinate is $O(\sqrt k)$, and its main term is of order $k$. Thus inversion gives $O(k^{-3/2})$ here.

With $r=r_k,s=r_l$ and $l\ge k$, the following upper bounds on the pairing in (4)–(5) suffice, with absolute constants,
$$
 \begin{cases}
    C\sqrt k, & 0\le l-k\le \min(k,C_0\sqrt k),\\
    C\log(C k/(l-k)), & C_0\sqrt k<l-k\le k,\\
    C k/l, & l>2k .
 \end{cases}                                                        \tag{7}
$$
For the first range, take $j=k+\lceil C_1\sqrt k\rceil$ with $C_1$ large. Formula (6) gives $|c_j-c_k|\gtrsim k^{-3/2}$. At a point on the intervening radial segment $|\Psi'|\gtrsim 2^k k^{-3/2}$ by the fundamental theorem of calculus. Local distortion along the segment, in $O(\sqrt{k})$ disks of radii comparable to distance from the circle, therefore gives
$$
           2^{-k}|\Psi'(w_{r_k})|\gtrsim k^{-3/2} e^{-C\sqrt k}.
$$
The disks can simply be taken along each successive factor-two radial step, with a fixed number per step. Now (5) gives the stated $C\sqrt k$ diagonal bound and positivity handles the nearby pairs. Their total contribution at a fixed $k$ is $O(\sqrt k\cdot\sqrt k/k^2)=O(1/k)$.

In the second range the vertical separation is at least $c(l-k)/k^2$ by (6), taking $C_0$ large, while the numerator is $O(1/k)$. In the last range use
$|c_k-\bar c_l|^2=|c_k-c_l|^2+4\Im c_k\Im c_l$ and $|c_k-c_l|\gtrsim1/k$. Finitely many small $k$ cost only a constant in these estimates by distinctness and the limit of the $c_l$.

Set $v^\infty=L_n^{-1}\sum_{k\le n}v(r_k)/k$ and $v=\mathbf1_{j\le D}v^\infty$. Summing (7) with weights $1/(kl)$ gives $O(L_n)$ before division by $L_n^2$, since $\sum_{d=1}^k\log(C k/d)=O(k)$. For truncation use
$$
  \left(\sum_{j>D}\frac{r_k^{2j-2}}j\right)^{1/2}
                 \le C e^{-c2^{n-k}} \quad(1\le k\le n).
$$
Thus $\|v-v^\infty\|\lesssim 1/(nL_n)$. By positivity and boundedness of $T$,
$$
    \langle v,T v\rangle=O(1/L_n),\qquad
       \|Tv\|^2+\|Jv\|^2=O(1/L_n).                                \tag{8}
$$
The input of (1) is $e_1-v$ since $v_1=1$, and $Je_1=1$. This proves the first assertion of (2).

## 3. Explicit normalization and the missing constant

As $N_n=\|v\|^2-1$, start with
$$
  \langle v(r),v(s)\rangle
    =\frac{-(2/3)\log(1-rs)+(1/3)\log(1+rs+r^2s^2)}{rs}.
$$
At $r=r_k$, $s=r_l$, with $u=\min(k,l)$ and $d=|k-l|$, this is
$$
      \frac{2\log2}{3}u+\frac{\log3}3+
                         O(2^{-d}+(1+u)2^{-u}).
$$
This uses $1-rs=2^{-u}(1+2^{-d}-2^{-\max(k,l)})$. Weighted by $1/(kl)$ the total error is $O(L_n)$, while $\sum_{k,l\le n}\min(k,l)/(kl)=2n-L_n$. Removing the part beyond $D$ costs the squared tail norm bounded in §2. This proves the claimed expansion for $N_n$ through its constant term.

For the negative coefficients use the exact identity
$$
       (\sqrt j\,h_{-j})_{j\ge1}=B-v+Tv .                            \tag{9}
$$
Although $\|v\|$ grows, replacing the right side by $B-v$ in the *full* squared norm costs only $O(L_n^{-1/2})$ by both estimates of (8). On indices $j>D$ there is no $v$. Thus their squared norm is $\|B_{>D}\|^2+O(L_n^{-1/2})$, in particular $o(1)$. The area identity and the derivative estimate now give the more precise finite statement
$$
 \boxed{\displaystyle N_n-\sum_{1\le j\le D}j|h_{-j}|^2
        =1-\sum_{1\le j\le D}j|b_j|^2+O(L_n^{-1/2}).}              \tag{10}
$$
The finite sums on the left are rational. There is no independent evaluation here. In (9) the cross term $\langle B,v\rangle=\langle e_1,v-Tv\rangle=1+O(L_n^{-1/2})$ is already explicit, but the squared norm of $B$ remains.
