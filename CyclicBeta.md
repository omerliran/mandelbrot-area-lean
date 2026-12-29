# A cyclic product of complex beta integrals for the full attracting count

Informal proof for review, 29 December 2026. Write $dm=dA/\pi$, $a=m(M)$ and $A_p$ for the normalized area of the parameters of exact attracting period $p$. Keep every marked phase. This calculation concerns the actual parameter diagonal in a product of $n$ quadratic maps. It is complementary to the positive Gamma laws, which evaluate a germ. A Gaussian limit is used below only on the frequencies conjugate to parameter ratios. All multiplier frequencies at each regularization are integrated absolutely.

## 1. Notation and result

Take $n\ge3$, $D=2^n$, $d=D-1$. An exponent $b=(b^+,b^-)$ has integral difference, called its spin. Denote
$$
 [z]^b=|z|^{b^++b^-} e^{i(b^+-b^-)\arg z},\quad
 \sigma(b)=\tfrac12\Re(b^++b^-),\quad
 \gamma(b)=\frac{\Gamma(b^+)}{\Gamma(1-b^-)}.
$$
At simultaneous Gamma poles use the removable value along the fixed-spin line. Scalars added to pairs act on both entries. Use the complex beta integral
$$
 \mathcal B(b,c)=\frac{\gamma(b)\gamma(c)}{\gamma(b+c)}
      =\int_{\mathbb C}[z]^{b-1}[1-z]^{c-1}\,dm(z)                       \tag{1}
$$
for $\sigma(b),\sigma(c)>0$, $\sigma(b+c)<1$. This is [Neretin (2.1)](https://arxiv.org/pdf/1812.07341#page=4), where the powers of $i$ in his Gamma convention cancel. The convergence range here follows by direct inspection of the three ends.

Use $k_i\in\mathbb Z$, $y_i\in\mathbb R$ with $\sum_i k_i=\sum_i y_i=0$, and put
$$
 a_i^\pm=\frac1n+\frac{i_{\rm u} y_i\pm k_i}{2},\qquad
              s_i=2a_{i+1}-a_i ,
$$
with cyclic subscripts and $i_{\rm u}=\sqrt{-1}$. Thus $\sum_i s_i=\sum_i a_i=1$. Choose $\rho=3/(4n)$ and use $r$ on the vertical line $\Re r=\rho$. Define
$$
 \begin{aligned}
 B_n(r)&=D^{-2r}\prod_i \mathcal B(a_i-r,s_i)
        =D^{-2r}\prod_i\frac{\gamma(a_i-r)\gamma(s_i)}{\gamma(2a_i-r)},\\
 R_\pm(r)&=\prod_i\frac{a_i^\pm-r}{a_i^\pm-r/2},\\
 I_n(k,y)&=\frac1{2\pi i_{\rm u}}\int_{\rho-i_{\rm u}\infty}^{\rho+i_{\rm u}\infty}
 B_n(r)\left(\frac{1-R_+(r)-R_-(r)}r+\frac1{r+1}\right)dr,\\
 E(k,y)&=\sum_{i=0}^{n-2}\big((2k_{i+1}-k_i)^2+(2y_{i+1}-y_i)^2\big).
 \end{aligned}                                                       \tag{2}
$$
The identity is
$$
 \boxed{\displaystyle
 \sum_{p\mid n}p A_p
   =\lim_{\epsilon\downarrow0}
        \sum_{\substack{k\in\mathbb Z^n\\ \sum k_i=0}}
        \int_{\sum y_i=0}e^{-\epsilon E(k,y)} I_n(k,y)
                              \prod_{i=0}^{n-2}\frac{dy_i}{4\pi}.}       \tag{3}
$$

Every sum and integral on the right is absolutely convergent at fixed $\epsilon>0$. The formula uses all multiplier phases at once and needs no rate on repelling multipliers. In particular averaging (3) over $X<n\le2X$ and then taking $X\to\infty$ gives $a$ by counting multiples and using $\sum A_p=a$. This does not yet evaluate the frequency sum.

## 2. The forward transform with independent parameters

Write $G_i(z)=z_{i+1}-z_i^2$, $w=\prod_i2z_i$ for $z\in\mathbb C^n$. The system $G(z)=\mathbf c$ has $D$ points generically, since it is the marked fixed-point equation for the composition, and the absolute complex Jacobian is $|1-w|$. Write $N(\mathbf c)$ for the number of solutions with $|w|<1$.

For this section start with **arbitrary** $s_i$ of real weight $1/n$, integral spins, total $1$. Solve $2a_{i+1}-a_i=s_i$. This linear system has determinant of absolute value $d$ and each $a_i$ has real weight $1/n$. Its spins might initially be nonintegral. For a multiplier exponent $R$ of integral spin consider
$$
 \mathcal T(R)=
  \int_{\mathbb C^n}[w]^{-R}
       \prod_i [G_i(z)]^{s_i-1}\,dm^n(z).
$$
If $\sigma(a_i-R)>0$ and $\sigma(a_i-R)+1/n<1$, this is absolutely integrable. In that strip it is zero when any $a_i$ has nonintegral spin. Otherwise
$$
       \mathcal T(R)=\frac{[D]^{-R}}d
                       \prod_i\mathcal B(a_i-R,s_i).                  \tag{4}
$$

Indeed let $x_i=z_i^2/z_{i+1}$. For multiplicative area $d^\times z=dm(z)/|z|^2$ this is a $d$-sheeted cover with Jacobian $d^2$. Also $w=D\prod_i x_i$. On using multiplicative area, the powers of $z$ left from the $G$ terms and the change of area are $\prod_i[z_{i+1}]^{s_i}$. The absolute value is $\prod_i |x_i|^{2/n}$. The unitary character descends to the quotient exactly when its spin vector is the transpose of the exponent matrix applied to an integer vector, that is, when the spins of $a_i$ are integral. Otherwise the sum over the deck group is zero. In the descending case the whole power is $\prod_i[x_i]^{a_i}$. The remaining factors are $\prod_i[1-x_i]^{s_i-1}$. Thus the change of variables gives independent copies of (1), proving both assertions.

Now the attracting count has transform
$$
 \int_{\mathbb C^n} N(\mathbf c)\prod_i [c_i]^{s_i-1}\,dm^n(\mathbf c)
   =\int_{\mathbb C^n}\mathbf1_{|w|<1}|1-w|^2
                        \prod_i [G_i]^{s_i-1}\,dm^n(z).                \tag{5}
$$
This is the ordinary area formula. Finiteness follows from (4) at $R=0$ with all spins and imaginary parts zero. The two terms $1+|w|^2$ on the disk have Mellin transform $1/r+1/(r+1)$ in $|w|^2$. For $-w-\bar w$ retain the multiplier and invert only the disk cutoff, with transform $1/r$. Thus (4) is needed at $R=(r,r),(r-1,r),(r,r-1)$ only. In our choice of strip $1/n-\rho=1/(4n)>0$ and $2/n-\rho+1/2<1$ for $n\ge3$.

If the spins descend, the three transforms in this order are $B_n(r)/d$, $B_n(r)R_+(r)/d$ and $B_n(r)R_-(r)/d$. Indeed a positive unit shift in the first exponent in (1) multiplies it by $b^+/(b^++c^+)$, and the other shift gives $b^-/(b^-+c^-)$. The factor $D=2^n$ from $w$ is absorbed by halving each denominator after cyclic rearrangement. This proves that (5) equals $I_n(k,y)/d$ in the descending case and zero otherwise.

To justify the inversion, first convolve the two functions of $\log|w|^2$, multiplied by $|w|^{2\rho}$, with a Gaussian approximate identity. Inversion then has an extra Gaussian in $\Im r$ and is absolutely justified by (4). On the physical side the convolved factors are uniformly bounded before restoring $|w|^{-2\rho}$. The three absolute integrals in (4) therefore suffice for dominated convergence. The set $|w|=1$ has measure zero. On the transform side, (1) bounds each of the three transforms absolutely by a constant depending on $n$ alone throughout the line. When $|\Im r|>2(1+\max_i(|k_i|+|y_i|))$ the bound improves to $O_n(|\Im r|^{-2})$. Indeed for an integral spin and fixed real weight $\sigma$ in $(0,1)$, the modulus of $\gamma(b)$ is the absolute value of
$$
 \frac{\Gamma(\sigma+|m|/2+i_{\rm u} t)}
      {\Gamma(1-\sigma+|m|/2+i_{\rm u} t)},
 \qquad m=b^+-b^-,\quad t=\tfrac12\Im(b^++b^-),
$$
by reflection when $m<0$. This is comparable to $(1+|m|+|t|)^{2\sigma-1}$ by the uniform Stirling estimate.
Each beta quotient thus costs $O_n(|\Im r|^{-2/n})$ in the indicated range, since $\sigma(s_i)=1/n<1/2$. This proves the improvement and bounds the absolute Mellin integral by $O_n(1+\log(2+\max_i(|k_i|+|y_i|)))$. The parameter frequency Gaussian in (3) makes this integrable and summable, since the linear map there on zero-sum vectors is invertible onto its first $n-1$ output coordinates.

## 3. Returning to one parameter

Let $b_i=c_i/c_{n-1}$ for $i<n-1$, and $b_{n-1}=1$. Then (5) is the multiplicative Fourier transform of
$$
       J(b)=\prod_{i<n-1}|b_i|^{2/n}
                    \int_{\mathbb C} N(b_0 c,\ldots,b_{n-2}c,c)\,dm(c).
$$
Indeed substitute in the left side of (5). The total exponent $1$ leaves ordinary area in $c$, and the other coordinates use $d^\times b$. This function is integrable in that measure by (5) at zero frequencies. It is continuous at $b=\mathbf1$. For $b$ near $\mathbf1$ and $|c|$ large, every marked orbit has all points of modulus comparable to $\sqrt{|c|}$. A larger point escapes, and the lower bound follows backwards. Thus there are no attracting solutions there. On a fixed large disk the count is bounded by $D$ and converges pointwise at each autonomous parameter with no neutral cycle, by continuity of the simple roots. The excluded set is null, for instance by the multiplier charts. This proves continuity at the required point.

Apply Gaussian Fourier inversion on the $n-1$ ratio cylinders at zero logarithms and zero arguments. In each coordinate the measure is $2\,d\log|b|\,d\arg b/(2\pi)$, so the dual measure is counting measure on the spin and $dt/(4\pi)$ for radial frequency $t$. The frequency damping $e^{-\epsilon E}$ gives a product approximate identity. Its integral against $J$ tends to $J(\mathbf1)$ by continuity at this point, integrability, and Gaussian tail decay.

The spin vectors of $s$ that survive are exactly the images of the integer vectors $k$ of sum zero, without repetitions. For the continuous frequencies the same change of variables to $y$ has real Jacobian $d$. Indeed the determinant of $2S-I$ has absolute value $d$ and it acts identically on constants. The restriction to the zero-sum space therefore has absolute determinant $d$, in either Euclidean measure or the measure given by the first $n-1$ coordinates. This cancels the factor $1/d$ in (4). Finally $J(\mathbf1)=\sum_{p\mid n}p A_p$, by counting attracting phases of the polynomial iterate. This proves (3).


## 4. A single unshifted product with explicit heat schedule

There is a way to drop both spin shifts and the extra Mellin term **in the limit over periods**. It avoids estimating the area of any thin neutral annulus. In (3) replace $I_n$ by
$$
 I_n^*(k,y)=\frac1{2\pi i_{\rm u}}
          \int_{\Re r=\rho}
              \frac{6 B_n(r)}{r(r+1)(r+2)(r+3)}\,dr                 \tag{6}
$$
and write $V_n(\epsilon)$ for the resulting expression before taking the limit in $\epsilon$. Then for positive integer $X$ tending to infinity,
$$
 \boxed{\displaystyle
       a=\lim_{X\to\infty}\frac1X\sum_{X<n\le 2X}V_n(2^{-36n}).}       \tag{7}
$$
In particular the only multiplier factor apart from the Gamma product is a single rational function independent of $n$.

To prove this, the transform in (6) corresponds to $(1-|w|^2)_+^3$ by an elementary beta integral. Consequently $V_n$ is the same heat average as before with $N$ replaced by
$$
         N^*(\mathbf c)=\sum_{G(z)=\mathbf c}h(w),\qquad
         h(w)=\frac{(1-|w|^2)_+^3}{|1-w|^2},\qquad h(1)=0 .
$$
This follows by (4) with just the unshifted exponent and the area formula. The function $h$ is bounded and globally Lipschitz. On the unit disk $1-|w|^2\le2|1-w|$, so $0\le h(w)\le8(1-|w|)$, and differentiation gives a bounded gradient in its interior. Write $J^*$ for the associated ratio function from §3.

Here is an explicit continuity estimate, with absolute constants. If $\eta=\max_i|b_i-1|\le1/4$, then
$$
    |J^*(b)-J^*(\mathbf1)|\le C\,2^{5n}\sqrt{\eta}.                    \tag{8}
$$
Along the straight segment from $\mathbf1$ to $b$, set $L=\max_i|z_i|$. We have $L^2\le L+5|c|/4$. When $|c|\ge8$ this implies $L\le |c|/2$, and then $|z_i|^2\ge3|c|/4-L\ge |c|/4$, so the sum is zero. For $|c|<8$ we have $L<4$.

Take $\delta=2\cdot16^n\sqrt\eta$. We can assume $0<\delta<1/4$ by the trivial bound $8D$ on $N^*$ and the equality at $\eta=0$. As long as $|w|\le1-\delta$ along a branch, the linearized equations for orbit velocities are
$$
              \dot z_{i+1}=2z_i\dot z_i+(b_i-1)c .
$$
After a full substitution the left side has the factor $1-w$. Thus
$$
 \max_i|\dot z_i|\le 2\cdot8^n\eta/\delta,\qquad
 |\dot w|\le 16^n\max_i|\dot z_i|\le\delta/2 ,
$$
since $2n8^{n-1}\le16^n$. Every point with $|w|\le1-2\delta$ at either end therefore continues to the other end by boundedness and the implicit function theorem. These continuations match injectively by uniqueness, including when traversed backwards.
The matched contributions change by at most $C\delta$ each by the Lipschitz estimate, and unmatched ones have size at most $16\delta$. Integrate on $|c|<8$ and note that the prefactor in $J^*$ differs from one by $O(\eta)$. This proves (8).

Set $\epsilon=2^{-36n}$ and restrict first to $|\log|b_i||,|\arg b_i|\le2^{-16n}$, using principal arguments. Here (8) gives an error $O(2^{-3n})$. Outside this box the heat kernel is at most
$$
             (C/\epsilon)^{n-1}\exp(-2^{-32n}/(8\epsilon))
$$
by the Gaussian density in the first coordinate and the periodized Gaussian in the second. Its mass outside is $O(n\exp(-2^{-32n}/(8\epsilon)))$ by a union bound. By (4) at zero frequencies and the bound on the physical numerator,
$$
       \|J^*\|_1\le d^{-1}\mathcal B(1/n,1/n)^n\le (Cn)^n .
$$
As $J^*(\mathbf1)\le512D$, both tail contributions decay faster than $2^{-3n}$. In particular
$$
               V_n(2^{-36n})=J^*(\mathbf1)+O(2^{-3n}).                \tag{9}
$$

At an autonomous parameter with an attracting cycle of exact period $p$ and multiplier $\lambda$, the contribution for $p\mid n$ is $p\,h(\lambda^{n/p})$, and otherwise zero. Its average in (7) tends to one since $h(0)=1$. The average is bounded by $16$ since there are at most $2X/p$ multiples. Parameters without an attracting cycle contribute zero. By dominated convergence and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) this proves (7).

The error in (9) concerns only the heat regularization. It gives no error estimate for the remaining period average. The positive laws in [CyclicGamma](CyclicGamma.md) and the unshifted formula here both use $2a_{i+1}-a_i$ and the determinant $2^n-1$. In (6) the exponents include the full angular and radial frequencies of the physical diagonal, so the remaining calculation is a coupled sum, even though each integral in (4) factorizes.
