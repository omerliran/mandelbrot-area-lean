# The two root lists and the angular spectrum of area

Dec31, informal. Use the degree $d=2^n-1$ polynomial $D_n$ of [CollarFlux](CollarFlux.md), the root lists $A_\pm$ at $T_\pm$, $n\ge2$, and $w_x=T_\pm/D_n'(x)$ for $x\in A_\pm$. As before $S_\pm=\sum_{A_\pm} w_x\bar x$, $dm=dA/\pi$. Put $a=m(M)$ and use $\mathcal B$ for the plane Beurling transform $\partial\bar\partial^{-1}$.

## 1. A bounded field with all the required boundary charges

There are disjoint closed disks at all the roots in the two lists at once, of radii $s_x=|w_x|/16$. Indeed, over the disk of radius $T/2$ about either target $T$ there are univalent inverse branches by the two proper-map descriptions. Their image domains are disjoint, since also the target disks are disjoint. Quarter gives the assertion. The union of the disks in each list has area tending to zero. For the inner list the target disk lies entirely below $B_-=(n+1)^{-3}$ in modulus, so these disks are in $M$. Every attracting parameter eventually has $|D_n|< T_-/2$ by exponential decay. Use exceptional nullity to conclude. For the outer list they are outside $M$ and within $G\le(d^{-1}\log(50T_+(n+1)^3))$ by the exterior bound of CollarFlux, which also suffices for the area claim.

Write
$$
     h_x(z)=\frac{\mathbf1_{\{|z-x|>s_x\}}}{z-x},\qquad
     R_\pm(z)=-\sum_{x\in A_\pm} w_x h_x(z),\qquad
     \widetilde R_\pm(z)=-\sum_{x\in A_\pm} \bar w_x h_x(z).
$$
Then
$$
         R_\pm\longrightarrow\mathbf1_M,\qquad
         \widetilde R_\pm\longrightarrow\mathcal B \mathbf1_M
                               \quad\text{in }L^2(dm).               \tag{1}
$$
Here $R_\pm$ equal $T_\pm/(T_\pm-D_n)$ off their respective disks by simple fractions. Their coefficients sum to zero. To bound the rational function outside those disks suppose $|1-D_n/T|<1/64$. The normalized inverse branch on the target disk obeys the usual Koebe growth estimate. Its center derivative in disk coordinates has modulus $|w_x|/2$ and the argument has modulus at most $1/32$. Thus $|z-x|\le (|w_x|/2)(1/32)/(1-1/32)^2<s_x$. This proves an absolute bound of 64 off the disks. Inside a disk the regular part is bounded by $64+16$ by the maximum principle.

On compact subsets of the plane, $R_\pm\to\mathbf1_M$ almost everywhere by the orbit behavior inside and outside, since at every escaping parameter $|D_n|/T_+\to\infty$ and at attracting parameters $|D_n|/T_-\to0$. For a uniform integrable tail use $|P_i(z)|\ge |z|$ on $|z|>8$, giving $|D_n|/T_+\ge(|z|/4)^n$. This proves the first convergence. Since $\bar\partial h_x$ is a real distribution, a multiple of uniform measure on the circle, one has $\bar\partial\widetilde R_\pm=\partial\overline{R_\pm}$. Both fields are in $L^2$, by the cancellation at infinity. Thus $\widetilde R_\pm=\mathcal B\overline{R_\pm}$ and the second convergence follows by the isometry.

## 2. Exactly where the conjugation goes

Each of the following sums ranges over $x\in A_-$ and $y\in A_+$. Then
$$
 \begin{aligned}
       -\sum_{x,y}w_x\bar w_y\log|x-y|^2 &\longrightarrow a,\\
       -\sum_{x,y}w_x w_y\log|x-y|^2 &\longrightarrow
                          \int_M\overline{\mathcal B\mathbf1_M}\,dm. \tag{2}
 \end{aligned}
$$
In fact these are the $L^2$ inner products of $R_-$ with $R_+$ and $\widetilde R_+$, respectively. To check this, $h_x=\partial\log\max(s_x^2,|z-x|^2)$, and $\bar\partial h_x$ is the uniform probability on the circle with our normalization in integration by parts. Use integration by parts after summing to cancel the term at infinity, then the mean value property on disjoint disks. Now apply (1). The second limit is real by symmetry. Its absolute value is strictly smaller than $a$ since equality in the isometry bound would require $\mathcal B\mathbf1_M$ to be a multiple of $\mathbf1_M$, impossible for a nonzero $L^2$ function by the nonconstant angular multiplier.

For the phase kernel the answer is known at each finite step:
$$
       -\sum_{x,y} w_x w_y \frac{\bar x-\bar y}{x-y}
          =\frac{T_+ S_- - T_- S_+}{T_+-T_-}.                       \tag{3}
$$
Indeed use the partial fractions at the roots of the opposite list. In particular (3) tends to $a$ even though the two weights in it have no conjugations. The positions still enter through the complex phase. Equivalently, the derivative at $s=0$ of
$$
             -\sum_{x,y}w_x w_y
                  \log\left(1+s\frac{\bar x-\bar y}{x-y}\right)
$$
tends to the area. Replacing the real-linear deformation by a complex scaling of the distances kills this derivative since the two sets of weights separately sum to zero.

## 3. All powers of the phase, without changing either list

For $j\ge1$ put $K_j(z)=(\bar z/z)^j$. We obtain
$$
      -\frac{(-1)^{j-1}}j
           \sum_{x,y}w_x w_y K_j(x-y)
                  \longrightarrow \int_M \mathcal B^{j-1}\mathbf1_M\,dm .
                                                                    \tag{4}
$$
In fact the expressions on the left have modulus at most $C(1+\log(j+1))$ uniformly in $n$.

### Exact signed circles

For the higher powers it would be wrong to replace a pole by a circle by the harmonic mean value property. Instead use the following signed measure $\nu_{x,j}$. In the interval $[1/(j+1)^2,1]$ take the $j+1$ images of the Chebyshev extrema $\cos(\pi i/j)$ under the increasing affine map from $[-1,1]$ to this interval. Use the Lagrange interpolation weights at zero, $\alpha_i$ for nodes $t_i$. Then
$$
      \sum_i\alpha_i=1,\qquad
      \sum_i\alpha_i t_i^\ell=0\quad(1\le\ell\le j),\qquad
      \sum_i|\alpha_i|\le\cosh 2 .
$$
The last claim follows since the weights alternate in sign and the Chebyshev polynomial takes alternating values there. With $b=1/(j+1)$ their absolute sum is
$$
        \left|T_j\left(-\frac{1+b^2}{1-b^2}\right)\right|
                      =\cosh\big(j\log(1+2/j)\big).
$$
Take the same signed combination of uniform probabilities at radii $s_x\sqrt{t_i}$ around $x$. On the closed disk any function that is a polynomial through degree $j$ in $\bar z$ with coefficients holomorphic on a neighborhood in $z$ has $\nu_{x,j}$-mean equal to its center value. This follows by Taylor expansion around $x$. Thus
$$
               \iint K_j(z-u)\,d\nu_{x,j}(z)d\nu_{y,j}(u)=K_j(x-y)
$$
exactly for our disjoint disks.

Replace the single circles in $R_\pm$ by these combinations, obtaining $R_{\pm,j}$. Their distributional $\bar\partial$ derivatives against $dm$ are $\mu_{\pm,j}=-\sum_{x\in A_\pm}w_x\nu_{x,j}$. They agree with $R_\pm$ off the disks and on each disk differ from it in modulus by at most $\cosh(2)|w_x|/|z-x|$, with the difference zero inside radius $s_x/(j+1)$. Therefore
$$
          \|R_{\pm,j}-R_\pm\|_2^2\le
                2\cosh^2(2)\log(j+1)\sum_{x\in A_\pm}|w_x|^2.
$$
The sum is 256 times the normalized area of the disks, hence bounded uniformly and tending to zero. This yields (1) for each first field with $j$ fixed, and squared norms bounded by $C(1+\log(j+1))$.

### Differentiating the phase

For $l\ge1$ let $G_l(z)=\bar z^{l-1}/z^l$, locally integrable on the plane. Then $\bar\partial K_j=j G_j$, and $\bar\partial G_l=-\partial G_{l-1}$ for $l\ge2$. These distributional formulas follow by differentiating off zero and integrating by parts around a small deleted disk. In the second identity the possible point mass vanishes by the nonconstant angular frequency on the small circle. Since $G_1$ is the Cauchy kernel,
$$
                   G_j*\mu_{+,j}=(-\mathcal B)^{j-1} R_{+,j}.
$$
Indeed each convolution is in $L^2$ by the integrable logarithmic bound near each circle and decay $O(|z|^{-2})$ at infinity from zero total mass. The differential identity therefore gives the recurrence, with no entire $L^2$ term left over.

Now use the signed circle property, and integrate by parts with the first derivative on $K_j$. This gives
$$
 \sum_{x,y} w_x w_y K_j(x-y)
    =\int (K_j*\mu_{+,j})\,d\mu_{-,j}
    = -j\int R_{-,j}(-\mathcal B)^{j-1}R_{+,j}\,dm .
$$
All circles from opposite lists are separated, and one can justify the integration by first smoothing the second measure. The derivative converges in $L^2$ by the preceding identity. The cutoff term at infinity vanishes since $K_j$ is bounded and $R_{-,j}$ decays quadratically. This proves (4) and its uniform bound.

## 4. The directional measure

Let $\sigma$ be the pushforward of the squared Fourier mass of $\mathbf1_M$ by $\xi\mapsto \bar\xi/\xi$, with the Fourier transform normalized for Plancherel with $dm$. The value at $\xi=0$ does not matter. Then $\sigma$ is positive of mass $a$, is invariant under conjugation, and is absolutely continuous on the circle by polar coordinates. Expanding at zero in (4) gives locally uniformly for $|s|<1$
$$
   -\sum_{x,y} w_x w_y \log\left(1+s\frac{\bar x-\bar y}{x-y}\right)
             \longrightarrow s\int\frac{d\sigma(\zeta)}{1-s\zeta}.   \tag{5}
$$
Indeed the multiplier of $\mathcal B$ is $\bar\xi/\xi$, and the kernel is even in the frequency. This also identifies the second number in (2) with the first moment of $\sigma$.

## 5. A check on attempts to restore the missing frequency

Write $m_j=\int \zeta^j d\sigma$, $m_0=a$. For a real shear parameter $|t|<1$ put $M_t=\{z+t\bar z:z\in M\}$. Let $m_1(t)$ be the first moment formed from its Fourier mass. Direct change of variables gives
$$
    m_1(t)=(1-t^2)\int\frac{\zeta-t}{1-t\zeta}\,d\sigma(\zeta),
                \qquad m_1'(0)=m_2-a .                             \tag{6}
$$
The determinant is $1-t^2$. The inverse transpose sends a frequency $\xi$ to $(\xi-t\bar\xi)/(1-t^2)$, proving the formula. Thus an independent determination of the change of the first moment would restore the mass given the second. Computing this change by the same deformation of the kernel in (5) would reuse the desired number.

In particular all the positive moments alone need not determine mass, even for a measure having a density. The actual measure dominates a positive multiple of uniform measure since the Fourier transform is continuous and nonzero on a disk about the origin. A small uniform part may be added or subtracted without changing any positive moment. This is an obstruction for the moment problem, without a claim that each changed measure comes from an indicator with the given dynamics.

For a control, the ellipse with exterior map $w+\beta/w$ for real $|\beta|<1$ is the image of the unit disk under this shear at $t=\beta$. The disk has uniform Fourier angle distribution by rotation invariance. The constant term of $((\zeta-\beta)/(1-\beta\zeta))^j$ is $(-\beta)^j$. Hence the moments are $(1-\beta^2)(-\beta)^j$, including $j=0$. The area appears in (6) with the indicated sign.
