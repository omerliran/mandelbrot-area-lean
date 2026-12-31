# Changing the normalization while preserving the scalar samples

Informal mathematics, December 2026. Use the notation of [Sampling](Sampling.md). The finite beta calculation in §8 there leaves an arithmetic question. Could the exact denominator of every odd coefficient, together with the sampled values and the complete list of poles, determine $H(0)$? Here an infinite interpolation allows a whole interval of values. Section 4 gives an explicit geometric constraint that eliminates this family.

We start at the actual Mandelbrot coefficients. The resulting comparison sequences have these properties.

* They agree at $b_{-1},b_0,b_1$ and at every even index. All signs and all reduced denominators remain the same.
* With $A_k=-k b_k$, the poles of $H(z)=\sum_k A_k^2/(z-k)$ are unchanged. Every $H(4m)$ for $m\ge1$ is unchanged, using the constant Laurent coefficient at a pole. This includes the entire window $pd$ of [Sampling (1)](Sampling.md).
* The block with $p,q\ge1$ in that formula changes by $o(1)$ in trace norm. We make no such claim for the row containing the area.
* The possible values at zero contain a nondegenerate interval strictly above the actual $H(0)$.

All of these sequences **fail univalence**. They are comparisons for coefficient methods. They give no variation of the Mandelbrot set itself. See the [exact arithmetic checks](check_odd_samples.py).

## 1. A beta function with spare zeros

Put $k_j=3+2j$ for $j\ge0$. Start with
$$
      Q_0(z)=\tfrac12 B((3-z)/2,3/2)\frac{4-z}{6-z}.
$$
It vanishes at $4,8,10,12,\ldots$ and $Q_0(0)=\pi/24$. The apparent pole at six cancels a beta zero. We have
$$
      Q_0(z)=\sum_{j\ge0}\frac{\gamma_j}{z-k_j},
      \qquad \gamma_j=\frac{\binom{2j}{j}}{4^j(2j-3)}.
$$
In particular $\gamma_0=-1/3$, $\gamma_1=-1/2$, and $\gamma_j>0$ for $j\ge2$. Expand the beta integral as in Sampling §8. The initial residues are $-(-1/2)_j/j!$ before multiplying by $(4-z)/(6-z)$. Multiplication changes each residue by the value of the factor at $k_j$ and leaves no extra term by vanishing at six. The residues are absolutely summable, with $\gamma_j\asymp j^{-3/2}$ at infinity.

For $J\ge1$ put
$$
     L_J(z)=\prod_{i=0}^{J-1}\frac{3+2i-z}{10+4i-z},
      \qquad U_J(z)=\frac{L_J(z)}{L_J(k_J)}.
$$
These auxiliary poles consume only spare zeros, leaving all the zeros at multiples of four. Successive partial fractions as at six give
$$
        Q_0(z)U_J(z)=\sum_{j\ge J}
                        \frac{\gamma_j U_J(k_j)}{z-k_j}.
$$
In particular $U_J(k_J)=1$ and this correction leaves every earlier residue unchanged.

Let $D_J=|L_J(k_J)|$ and $M_J=\sup_{j\ge J}|U_J(k_j)|$. The bounds we use are
$$
  D_1=2/5,\quad D_2=8/21,\quad D_J\ge1\quad(J\ge3),
  \qquad M_J\le4^{J+1}\quad(J\ge3),\qquad |U_J(0)|\le1.
$$
Indeed $D_3=16/15$, $D_4=128/77$ and cancellation gives
$$
        D_{J+2}/D_J=\frac{(J+1)(J+2)}{|J-3/2|(J+7/2)}.
$$
Thus $D_J$ grows at most polynomially. At zero use $L_J(0)\le2^{-J}$ and check the two initial cases.

It suffices to test $J\le j\le 2J+2$ for $M_J$. Beyond the last auxiliary pole all the positive ratios $(k_j-3-2i)/(k_j-10-4i)$ decrease with $j$. On the finite range the numerator of $|L_J(k_j)|$ after canceling factors of two is at most $(2J+2)!/(J+2)!$. The denominator is the product of $J$ distinct positive half-integers $|j-7/2-2i|$, hence at least $(2J)!/(4^J J!)$. The ratio is less than $4^{J+1}$.

## 2. Rounding the actual coefficients

Take $t=189/2048$ and form the change
$$
        \Delta H(z)=tQ_0(z)+\sum_{J\ge1}\delta_J Q_0(z)U_J(z).
$$
We will have $\sum_J|\delta_J|M_J<9/100<t$. That bound and absolute summability of the $\gamma_j$ justify all the partial fraction interchanges. Before step $j$ the candidate square is
$$
    S_j=A_{k_j}^2+\gamma_j\left(t+\sum_{1\le J<j}\delta_J U_J(k_j)\right).
$$

At $k_0=3$ this gives $\widetilde A_3=-39/128$, starting at $A_3=-45/128$. At $k_1=5$ choose $\widetilde A_5=85/1024$, starting at $A_5=235/1024$. This requires $\delta_1=-3/4096$, with $|\delta_1|M_1=15/1024$.

For $j\ge2$, round $\sqrt{S_j}$ to the nearest positive odd multiple of $k_j/2^{v_{k_j}}$, restoring the original sign of $A_{k_j}$. Here $v_k=2(k+1)-s_2(k+1)$ as in [Sampling (16)](Sampling.md). This respects the divisibility by $k_j$ as well as the exact reduced denominator of $b_{k_j}$. Define
$$
   \delta_j=\frac{\widetilde A_{k_j}^2-S_j}{\gamma_j},
    \qquad \sigma_j=\frac{2k_j}{2^{v_{k_j}}}.
$$
The rounding error satisfies $|\delta_j|\le \sigma_j(\sqrt{S_j}+\sigma_j/4)/\gamma_j$.

### 2.1. A rational bound for the induction

Assume that the preceding sum of $|\delta_J|M_J$ is at most $9/100$, so the multiplier of $\gamma_j$ in $S_j$ lies between zero and $1/5$. The initial coefficients are
$$
 \begin{array}{c|rrrrrr}
 k&3&5&7&9&11&13\\ \hline
 A_k&-45/128&235/1024&-6909/32768&33057/262144&
           671319/4194304&8962915/33554432 .
 \end{array}
$$
For example, with $X=x\Psi(1/x)$, iterate $X_{i+1}=X_i^2+x^{2^{i+1}-1}X$ from $X_0=X$ and use the exterior gap $X_4=1\bmod x^{15}$. Each new coefficient in $X$ enters with multiplier $16$. We get $\sqrt{S_j}+\sigma_j/4<2/5$ for $2\le j\le5$ by squaring.

The finite maximum from §1 gives
$$
\begin{array}{c|rrrrrrrrrrr}
 j&1&2&3&4&5&6&7&8&9&10&11\\\hline
 M_j\text{ upper bound}&20&70&75&126&252&537&1144&2519&5738&12914&28959 .
\end{array}
$$

For $j=2,\ldots,5$ the resulting upper bounds on $M_j\sigma_j/\gamma_j$ are $245/3072$, $405/8192$, $99/8192$, $91/16384$. Their sum is less than $149/1000$. For $j=6,\ldots,11$ the corresponding sum is below $1/2000$. On this latter range $\sqrt{S_j}+\sigma_j/4<6$ by $|A_k|\le\sqrt k$.

For $j\ge12$, we have $\gamma_j\ge1/(4j^{3/2})$ by the elementary bound $\binom{2j}j4^{-j}\ge1/(2\sqrt j)$, which follows by induction. Also $v_{k_j}=4j+8-s_2(j+2)$, hence $2^{s_2(j+2)}\le j+3$ gives
$$
       \sigma_j\le\frac{(2j+3)(j+3)}{128\cdot16^j}.
$$
Now $\sqrt{S_j}+\sigma_j/4\le2\sqrt j$ by the area bound. Combining with $M_j\le4^{j+1}$, $2j+3\le3j$ and $j+3\le5j/4$ gives $M_j|\delta_j|\le j^4/4^j$. The sum starting at 12 is below $1/500$, by the ratio bound $(13/12)^4/4$. Thus the full sum of $|\delta_j|M_j$ is bounded above by
$$
        15/1024+(2/5)(149/1000)+6/2000+1/500<8/100.
$$
This closes the induction, including positivity of all the proposed squares from $j=2$ onwards.

The squared changes at large odd $k$ have size $O(k^{-3/2})$, and $\widetilde H-H=\Delta H$ with the coefficients just constructed. In particular
$$
 \Delta H(0)=\frac\pi{24}
                  \left(t+\sum_{J\ge1}\delta_J U_J(0)\right)>0.
$$
The trace norm stability proof of Sampling §8 applies with exponent $3/2$ in place of $5/4$.

## 3. Reaching an interval

Starting at a sufficiently large index $N>12$, allow each step to aim at $S_j+\gamma_j\lambda_j$ before rounding, with $|\lambda_j|\le8^{-j}$. Then $|\delta_j-\lambda_j|\le C j^4 16^{-j}$. Indeed the preceding bounds on the rounding error apply unchanged to the shifted square. The multiplier of $\gamma_j$ stays between zero and $1/5$ since the induction has a fixed positive margin, and the extra cost is bounded by $\sum_{j\ge N}4^{j+1}8^{-j}<1/100$ for large $N$.

Write $u_j=U_j(0)\ne0$. By the product formula and the bounds on $D_j$, the ratios $|u_j/u_{j+1}|$ grow at most polynomially. After fixing all corrections before $N$, choose any $y$ within $|u_N|8^{-N}$ of $t+\sum_{j<N}\delta_j u_j$. At each subsequent step choose
$$
       \lambda_j=\frac{y-t-\sum_{i<j}\delta_i u_i}{u_j}.
$$
The initial choice satisfies the required bound. After rounding, the next choice has size at most $C j^4 16^{-j}|u_j/u_{j+1}|\le8^{-j-1}$ for $N$ sufficiently large. The remainder tends to zero. Thus $\Delta H(0)=\pi y/24$, giving the claimed interval.

## 4. A real ray excludes every one of these series

Put $\theta=6\pi/7$. The actual exterior ray at angle $3/7$ lands at the real parameter $-7/4$, as recorded in [Buff, Floyd, Koch and Parry, Figure 4.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1228.pdf#page=12). We show the new series has *negative* limiting imaginary part on this ray.

Write $d_k=(\widetilde A_k-A_k)/k$ at positive odd $k$. The difference of the Laurent maps converges absolutely on the unit circle since $|d_k|=O(k^{-7/4})$, using the unchanged signs and the square difference bound. Therefore the change in the limiting imaginary part equals
$$
                      \sum_{j\ge0}d_{k_j}\sin(k_j\theta).
$$

The first six changes, independent of the choice in §3, are
$$
  \begin{array}{c|rrrrrr}
       k&3&5&7&9&11&13\\ \hline
       d_k&1/64&-15/512&-161/16384&
             445/131072&783/524288&7359/16777216 .
  \end{array}
$$
They follow by rational comparisons of squares in the rounding rule. For odd $k$, $\sin(k\theta)=\sin(k\pi/7)$. Use $\sin(2\pi/7)>3/4$ and $\sin(3\pi/7)>9/10$, for instance by $x-x^3/6$ and $31/10<\pi<22/7$. The contribution through $j=5$ is at most
$$
        d_3+\tfrac34(d_5-d_9)-\tfrac9{10}d_{11}
                  =-\frac{53677}{5242880}<-\frac1{100}.
$$

For $j\ge6$ the squared increase is strictly between zero and $\gamma_j/5$. Thus $d_k$ has the sign of $A_k$ and $|d_k|\le\gamma_j/(10k|A_k|)$ for $k=k_j$. The following finite rational inequality bounds the contribution for $6\le j\le256$. Put $\epsilon_k=0$ if $7\mid k$, $+1$ at residues $1,3,5$ modulo seven, and $-1$ otherwise. This is the sign of $\sin(k\theta)$ for odd $k$. Then
$$
      \sum_{\substack{6\le j\le256\\ \epsilon_{k_j}A_{k_j}>0}}
            \frac{\gamma_j}{10k_j|A_{k_j}|}<\frac1{200}.
$$
The [check](check_odd_samples.py) obtains the exact $A_k$ by reversion of $x/(x\Phi(1/x))$, computing the latter denominator from the critical recurrence. It uses integer comparisons for the rounding and no trigonometric approximations.

Finally $\gamma_j\le j^{-3/2}$ for $j\ge257$ by $\binom{2j}{j}4^{-j}\le1/\sqrt{j+1}$, which follows by induction. The tail is bounded in absolute value by
$$
   \sum_{j\ge257}\frac{\sqrt{\gamma_j/5}}{2j+3}
        \le\frac{1}{2\sqrt5}\int_{256}^\infty x^{-7/4}\,dx
        =\frac{1}{96\sqrt5}<\frac1{200}.
$$
The limiting imaginary part is therefore negative. At large radii the imaginary part is positive since the leading term is $w$. At an intermediate radius the value is real, and the conjugate input has the same value by reality of the coefficients. This proves failure of injectivity in the open exterior.

The ray test exploits geometry missing from the sampled scalar data. It only excludes the family built above. Whether more general spectral controls can satisfy the full geometric constraints would require a separate argument.
