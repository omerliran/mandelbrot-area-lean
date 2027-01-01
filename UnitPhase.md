# A single algebraic unit with limiting phase equal to the Mandelbrot area

1 January 2027. Informal proof. Use the notation and ordering of [UnitMatch](UnitMatch.md). Thus $P=P_n,\ Q=P_{n+1}=P^2+c,\ N=2^{n+1}$ and $x_j$ are the inverse labels of $Q$ over a positive integer $r>2$. Let $b_j=P(x_j)$.

**Theorem.** Take $r=r_n\to\infty$ with $r^2=o(N)$ and $k=16r^2+2$. For example take $r=n+3$. On the even indices use the unordered pairs $\{j,k-j\}$, counting each once modulo $N$, and form the product
$$
 U_n=\prod_{\{j,k-j\},\,j\ {\rm even}}(b_j+b_{k-j}).
$$
Then
$$
        \boxed{\displaystyle
                    \frac{\overline{U_n}}{U_n}\ \longrightarrow\
                                      \exp(i|M|).}                   \tag{1}
$$
All factors of $U_n$ are algebraic units. There are no repeated factors from reversing an ordered pair, and there is no exponent tending to infinity applied to the product. The area is the limiting principal argument since $0<|M|<\pi$. The strict upper bound follows, for example, from the area theorem and $b_1(\Psi)=1/8$ for the first inverse Laurent coefficient. The sign and factor in (1) use the positive order of the angles.

The proof also works over any real $r$ satisfying the growth conditions with $k\equiv2\bmod4$, $k/r^2\to16$. The algebraic unit assertion uses integer $r$. This is a limit of algebraic numbers of unbounded potential complexity. The phase has not been evaluated in finite constants.

## 1. A sampling estimate on the even indices

Write $d=N/2$, $q=k/2$ and choose a disk of radius $R>2$. For any holomorphic $H(c,z)$ on a neighborhood of the closed bidisk of radius $R$, put
$$
 \mathcal B_{N,k}(H)=\frac1{2\pi i q}
                \sum_{j\ {\rm even}}
                 \left(H(x_j,x_{k-j})-H(x_j,x_{-j})\right).
$$
Whenever $\log r=o(N)$, $r\to\infty$, $k$ is even and $0<|k|=o(N)$, we have
$$
               \mathcal B_{N,k}(H)\to
                 \int_M H_{12}(c,\bar c)\,dm(c),\qquad dm=dA/\pi.     \tag{2}
$$
Here $H_{12}$ denotes the mixed complex derivative. The result is unchanged for a uniformly converging sequence of such kernels, using its limit on the right.

First take $H(c,z)=f(c)g(z)$. With the Laurent notation for $Q$ in [PolarRoots §3](PolarRoots.md#3-more-than-one-circuit) the expression equals
$$
    \sum_{m\equiv l\bmod d}
       \frac{d(e^{-2\pi i ql/d}-1)}{2\pi i q}\,
                 f_{N,m}g_{N,l}r^{-(m+l)/N}.
$$
The multiplier is bounded by $\min(|m|,|l|)$ and tends to $-l$ for fixed $l$. The weighted tightness argument there still applies. For positive indices there is more damping than at a fixed inner radius. For negative indices $r^{1/N}\to1$, so there is still a fixed margin to the outer radius. For each difference $l-m=jd$ with $j\ne0$ we now have at least one index of absolute value at least $N/4$, and an extra factor $e^{-\eta |j|/2}$ from the two margins, some $\eta>0$. Thus the off-diagonal total tends to zero. The diagonal gives (2).

The bounds here are uniform on pairs $f,g$ of sup norm at most one on the closed radius $R$ disk. Indeed choose an outer circle of radius $E$ with $1<E<R/2$. The exponential coefficient estimate there bounds the entire negative-index weighted sum on the inner circle by a common constant. The positive-index bound then follows from Green's formula and nonnegativity of the interior norm. These are all the norms needed for the sum bounds. Now apply the product result to $f(c)=c^u$ and $g(z)=z^v$ using an intermediate radius $2<R_1<R$ to bound the resulting functional by $C_{R_1} R_1^{u+v}$. The double Taylor series of $H$ with coefficients bounded by $\|H\|_\infty R^{-u-v}$ justifies passing to the limit in the series. It also handles varying kernels.

## 2. Counting the factors and the phase

Since $k\equiv2\bmod4$ and $N$ is divisible by four, the map $j\mapsto k-j$ has no fixed point among the even labels. It is an involution there. Formula [UnitMatch (2)](UnitMatch.md) proves that every factor and its inverse are algebraic integers. At the even labels $b_j=\sqrt{r-x_j}$ with the positive-real-part branch.

On any fixed bidisk and for all sufficiently large $r$, use
$$
 L_r(c,z)=\log\left(\frac{\sqrt{1-c/r}+\sqrt{1-z/r}}2\right),
 \quad H_r(c,z)=r^2\big(L_r(c,z)-L_r(c,0)-L_r(0,z)\big).
$$
The analytic logarithm vanishes at $(0,0)$. Taylor expansion gives $H_r\to -cz/16$ uniformly. The two subtracted terms give zero under $\mathcal B_{N,k}$ by permutation. Thus, writing $a=|M|/\pi$,
$$
 D_{N,k}=\sum_{j\ {\rm even}}
                \left(L_r(x_j,x_{k-j})-L_r(x_j,x_{-j})\right)
          =\frac{2\pi i q}{r^2}\left(-\frac a{16}+o(1)\right).          \tag{3}
$$

Each term with $x_{-j}=\bar x_j$ is real. The other terms sum the chosen logarithms over the ordered version of the product, with real normalizing factor $(2\sqrt r)^{N/2}$. Consequently
$$
                \frac{\overline{U_n}}{U_n}
                  =\exp\big(-i\Im D_{N,k}\big).
$$
Equation (3) gives $D_{N,k}\to-i|M|$ when $k/r^2\to16$. This proves (1) including the ordering convention.

In fact there is a formula that uses no conjugation operation on the algebraic quantities. Write $U_n(j)$ for the same unordered product with $k$ replaced by $j\equiv 2\bmod4$. Equation (3) for the two indices gives
$$
 \boxed{\displaystyle
       \frac{U_n(2)}{U_n(32r^2+2)}
         =\exp\left(\frac{D_{N,2}-D_{N,32r^2+2}}{2}\right)
               \ \longrightarrow\ e^{i|M|}.}                         \tag{4}
$$
The factor $1/2$ is exact because identical logarithms are used on the two orders of each edge. This avoids taking any square root of a limiting expression.

## 3. Why multiplying all the units loses the phase

For each row $i$ one has
$$
                         \prod_{j\ne i}(b_i+b_j)=1
$$
when $n\ge1$. Indeed the monic polynomial of the marks is $P(r-z^2)-z$ since $\deg P$ is even. At $z=-b_i$ it has value $2b_i$. Factoring it and using even $N$ gives the formula. Here $b_i\ne0$ since $r>2$. Thus the full product is known. To evaluate (1) or (4), the phase of a selected subset is still needed.
