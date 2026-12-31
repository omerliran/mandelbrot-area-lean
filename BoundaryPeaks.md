# A power estimate on harmonic measure from the critical orbit

Informal argument, December 31, 2026. Let $\mu$ be harmonic measure at infinity for the Mandelbrot set $M$, normalized to mass one. Use $c=\Psi(w)$ on the circle with $w$ distributed by normalized angular measure. Its law is $\mu$. In this note the norm $\|\cdot\|_2$ of a function in the parameter plane is taken against $\mu$, and $dm=dA/\pi$ always denotes normalized planar area.

We give an elementary power estimate for approximation in $L^2(\mu)$ by analytic polynomials. This concerns the actual critical orbit. In particular it distinguishes the ellipse examples of [ProductNorm](ProductNorm.md). We track its effect on the finite projections and a limitation for area at the end. There is no refinement of the numerical area estimate here.

## 1. Separation of frequencies

Write
$$
        p_0(z)=z,\quad p_{j+1}(z)=p_j(z)^2+z,\quad
        L_j(z)=p_j(z)/z .
$$
The quotient is polynomial even at zero. On $M$, $|p_j|\le2$. On $\partial M$, $|z|\ge1/4$ by the invariant disk of radius $1/2$ for parameters of modulus at most $1/4$. Hence $|L_j|\le8$ there and on $M$ by the maximum principle.

Let $D=2^j\ge16$ and $Q$ be a polynomial of degree at most $m_0\le D/8$. Then
$$
       \left|\int L_j |Q|^2\,d\mu\right|
                 \le 80\sqrt{(m_0+1)/D}\ \|Q\|_2^2 .                \tag{1}
$$
The gap used below is $p_j(\Psi(w))=w^D+O(w^{1-D})$, from [the parameter expansion](ParameterBands.md#5-exact-inputs-and-a-signed-recovery). No decay of the Dirichlet tail of $\Psi$ is assumed beyond summability.

Here are the estimates. If $Q(\Psi(w))=\sum_{k\le m_0}a_k w^k$ then
$$
  \sup_M |Q|\le\sqrt{e(m_0+1)}\,\|Q\|_2,\qquad
  \sum_{k>0} k|a_{-k}|^2\le\sum_{k>0} k|a_k|^2\le m_0 \|Q\|_2^2 .
$$
For the first take $|w|^2=1+1/m_0$ when $m_0>0$ and use Cauchy–Schwarz with the geometric sum through $m_0$, then the maximum principle. Constants are immediate. For the second, the difference of the positive and negative energies is $\int_M |Q'|^2\,dm\ge0$ by Green's formula. For $f=1/\Psi$ with only strictly negative powers the Dirichlet energy is
$$
   \sum_{k>0} k|[w^{-k}]f|^2
      =\int_{\mathbb C\setminus M} |z|^{-4}\,dm\le16.
$$
Replace $f$ by its Fejér polynomial through $D/2$. The sup norm stays at most four and the angular $L^2$ error is at most $4\sqrt{2/D}$ by squaring the multiplier error. Multiplying by $p_j |Q|^2$ and integrating, this costs at most $8\sqrt{2e(m_0+1)/D}\,\|Q\|_2^2$.
Next drop the powers below $-D/8$ from $Q(\Psi)$. Their squared norm is at most $8 m_0\|Q\|_2^2/D$. Changing the absolute square under the integral now costs at most $16\sqrt{8m_0/D}\,\|Q\|_2^2$ by Cauchy–Schwarz. The remaining integral is zero, since the absolute square has frequencies within $[-D/4,D/4]$ and the product of the orbit with the Fejér polynomial has no such frequencies. This gives (1).

## 2. Small norm and value one

Put $t=1/1024$ and $\delta=1/40000$. For every $N\ge1$ and every $y\in\mathbb C$ there is a polynomial $Q_N(z,y)$ in $z$ of degree at most $N$ with
$$
        Q_N(y,y)=1,\qquad
        \|Q_N(\cdot,y)\|_2\le C N^{-\delta} .                       \tag{2}
$$
The choice will be Borel in $y$. On $y\in M$ one can take a bivariate polynomial with rational coefficients. In particular this is a uniform upper bound $C^2 N^{-2\delta}$ for the Christoffel function of $\mu$.

Take $j=24,48,\ldots,24J$ with $J$ maximal subject to $\sum_{k=1}^J 2^{24k+1}\le N$ and allow $J=0$. At each step use a factor
$$
       \frac{1+t R_j(z,y)}{1+t}.
$$
For $y\in M$ take
$$
         R_j(z,y)=L_{j+1}(z)-p_j(y)L_j(z)
              =1+L_j(z)(p_j(z)-p_j(y)).                             \tag{3}
$$
This has value one on the diagonal and modulus at most 24 for $z\in M$. For $y\notin M$ take $R_j=L_i(z)/L_i(y)$, $i$ the first of $j,j+1$ with $|L_i(y)|\ge1/2$. Such an index always exists. When $|y|\le2$ this follows from $L_{j+1}=1+y L_j^2$, and for $|y|>2$ the orbit increases in modulus starting at $|y|$. Again $R_j(y,y)=1$ and the same bound holds on $M$.

Let $Q$ be the product before this step. Its degree $m_0$ satisfies $m_0+1\le 4D/2^{24}$. By (1) applied at $j,j+1$,
$$
         \left|\int R_j |Q|^2\,d\mu\right|
                         \le (240/2048)\,\|Q\|_2^2 .
$$
Thus the squared norm is multiplied by at most
$$
              \frac{1+(480/2048)t+576 t^2}{(1+t)^2}\le1-t.
$$
The total degree is at most $N$, and $N<4\cdot 2^{24(J+1)}$. Since $1/(2\cdot 1024\cdot24\log 2)>\delta$, this gives (2).

## 3. Approximation on the boundary

For any bounded measurable $b$ supported in $|y|\le R$ put
$$
       H(z)=\int \frac{b(y)}{z-y}\,dm(y),\qquad
       H_N(z)=\int b(y)\,\frac{1-Q_N(z,y)}{z-y}\,dm(y).
$$
The second is a polynomial of degree at most $N-1$ by (2). Its coefficients are integrable because the construction uses bounded coefficients on compact sets at each finite size, and division is by a monic linear polynomial with zero remainder. We obtain
$$
             \|H-H_N\|_2
               \le C_R \|b\|_\infty N^{-\delta}\sqrt{\log(2N)} .    \tag{4}
$$
Indeed on $|z-y|\le N^{-1/2}$ use the sup estimate of §1 on $Q_N$ and the integral of $1/|z-y|$, obtaining a pointwise bound on $M$ of order $N^{-\delta}\|b\|_\infty$. Off this disk use Cauchy–Schwarz in $y$ with the integral of $|z-y|^{-2}$ over the remaining support bounded by $C_R\log(2N)$. Integrate the squared estimate against $\mu$ and apply (2) for each $y$.

By Cauchy–Pompeiu this applies to every compactly supported $C^1$ function with $b=\partial_{\bar z}H$, hence to a $C^1$ function on a neighborhood of $M$ after a smooth cutoff. In particular $\bar z$ admits the rate in (4). This proves density for physical boundary functions without using any theorem about the multiplicity of parameter rays or the area of the boundary.

For comparison, on the ellipse $z=w+\beta/w$ of [ProductNorm §7](ProductNorm.md#7-which-information-is-still-missing), a polynomial restricted to the circle has Fourier coefficients related by $a_{-1}=\beta a_1$. The conjugate coordinate violates the relation when $0\le\beta<1$. The construction uses both the large gap and the identity (3) with its uniform bounds.

## 4. A consequence for the projections

Let $P=P_d$ be the projection of [FiniteHankel §2](FiniteHankel.md#2-a-polynomial-identity-and-its-finite-cutoff), with the extension there. For $Q$ of degree at most $m_0\le d/2$ we have
$$
            \|P\,\overline{Q(c)}\|_{L^2(d\sigma)}
               \le \left(2m_0/d+\sqrt{m_0/d}\right)\|Q\|_2 .        \tag{5}
$$
Indeed write $Q=a_0+\sum_{r\ge1} a_r F_r$ in the Faber basis. The negative and positive coordinates of $\overline{Q(c)}$ are $\bar a$ and $-T^*\bar a$ by the Faber expansion. Here $T_{ij}=-i\Gamma_{ij}$ and only a finite vector is input to $T^*$. With $K=ATA$, $A_{ii}=(1-i/d)_+$, the projection norm equals
$$
          \|(I+K^*K)^{-1/2}(K^*-T^*)\bar a\|.
$$
Write the difference on this vector as
$$
           K^*(I-A^{-1})\bar a-(I-A)T^*\bar a,
$$
using the inverse only on the supported indices. The first term after the prefactor has norm at most $(2m_0/d)\|a\|$ by contraction. For the second, $(1-A_{ii})^2\le i/d$, so the energy estimate of §1 gives the other term of (5).

Apply (4) to the conjugate of a fixed smooth test function $H$ and use (5), taking $N=\lfloor d^{1/(1+2\delta)}\rfloor$ for large $d$. Then
$$
       \|P H(c)\|_{L^2(d\sigma)}
                       =O_H(d^{-\delta/(1+2\delta)}\sqrt{\log d}) .  \tag{6}
$$
The same applies for both real and imaginary parts. In particular, on any fixed smooth physical test the convergence to zero holds with a power. The assertion does not presume that the angular variable is a smooth function of $c$.

## 5. An obstruction visible in the area integral

Write $D_N$ for the terms of $w\Psi'(w)$ from $w^1$ through $w^{-N}$. For any polynomial $R$ of degree at most $N$ the exact constant term gives
$$
 \int D_N\, R(c)\,d\sigma=0,\qquad
 \int D_N\left(\bar c-R(c)\right)d\sigma
                  =1-\sum_{k=1}^{N} k |b_k|^2\ge a>0.              \tag{7}
$$
In the first integral lower powers cannot contribute. Before truncation this constant term vanishes by differentiating a primitive of $R$ composed with $\Psi$ on $|w|>1$. For the second use $\Psi(w)=w+b_0+\sum_{k\ge1}b_k w^{-k}$ and the area theorem.

Thus (4) forces
$$
           1+\sum_{k=1}^N k^2|b_k|^2=\|D_N\|_{L^2(d\sigma)}^2
                            \ \gtrsim\ N^{2\delta}/\log(2N).
$$
This bounds a derivative norm from below. Any approximation sequence $R_N$ to $\bar c$ in these degrees must leave enough error in the specific direction $\overline{D_N}$ to give the entire scalar in (7). Ordinary norm convergence, even the power estimate above, does not identify that pairing.

## 6. Quantitative separation in the product formula

Use the two factors of [ProductNorm (2)](ProductNorm.md#1-the-minimum), called $K^e_d$ and $K^f_d$ in their displayed order, so $\mathcal K_d=K^e_d K^f_d$. Put $d=2^n$. One consequence of (2) is
$$
          c_1 d^{2\delta}\le K^f_d(x,x)\le c_2 d
                      \qquad (x\in M).                              \tag{8}
$$
In fact for $R=a_0+\sum_{j=1}^{d-1}a_j F_j$ set
$$
     \|R\|_{(d)}^2=|a_0|^2+\|A^{-1}a\|^2+\|A T^* a\|^2 .
$$
Here the last expression uses the infinite matrix, with the output cutoff included in $A$ and zero extension on input. Inverses are on indices $1,\ldots,d-1$ only. Since $K^* A^{-1}a=A T^*a$, the squared norm of evaluation is $K^f_d(x,x)$. For degrees at most $d/2$ one has $\|R\|_{(d)}\le2\|R\|_2$, giving the first bound by (2). For any allowed degree, the negative frequencies of $R(c)$ with index in modulus at least $d/2$ have squared norm at most $2\|a\|^2$ by §1. The others are controlled by $4\|A T^*a\|^2$. Thus $\|R\|_2\le 2\|R\|_{(d)}$ and the upper bound follows by the sup estimate in §1.

By the product limit, on every compact subset of the interior
$$
             c_3/d\le K^e_d(x,x)\le c_4 d^{-2\delta} .              \tag{9}
$$
In particular the two factors have opposite behavior even at a single attracting center. On the ellipse of §3 both have finite positive limits at each interior point, by the diagonal formulas and the exponential decay of $F_j(x)$ and $q_j(x)$ there. For the decay use $\Psi(w)=w+\beta/w$ and the two roots of $w^2-xw+\beta$ of modulus less than one.

## 7. Each factor separately gives the disk kernel

Here is a way to separate the local dependence on two points. Let $U$ be an attracting component and $\phi:U\to\mathbb D$ a conformal coordinate with $\phi(x)=0$. For either $K=K^e_d$ or $K=K^f_d$,
$$
       \frac{K(z,y)K(x,x)}{K(z,x)K(x,y)}
           \longrightarrow \frac{1}{1-\phi(z)\overline{\phi(y)}}
                \qquad (z,y\in U),                                \tag{10}
$$
locally uniformly. In particular
$$
             \partial_z\partial_{\bar z}\log K(z,z)
                      \longrightarrow 1/r_U(z)^2                  \tag{11}
$$
for the ordinary Wirtinger derivatives. Both factors give the same curvature despite (8) and (9).

To prove this, first consider the absolute normalized correlation with $x$,
$$
                   \frac{|K(z,x)|}{\sqrt{K(z,z)K(x,x)}} .
$$
By [ProductNorm §§2 and 6](ProductNorm.md#2-a-rank-one-matrix-for-every-x), the vectors computing each correlation are the unit directions of $f$ or $e^*$ in the corresponding splitting. These agree up to phase and $o(1)$ with $u_{d,z}$ or $v_{d,z}$ of [FiniteHankel §4](FiniteHankel.md#4-a-missing-direction-at-each-interior-point). Indeed the two rank one matrices differ by $o(1)$ in Hilbert–Schmidt norm by the weight and cut estimates and (10) of that note. Their norms are bounded away from zero, so their left and right line projections agree up to $o(1)$.

Use the asymptotically orthonormal list $P h^i v_{d,x}$ of [FiniteHankel §6](FiniteHankel.md#6-the-full-singular-value-list), where $h$ extends $\phi$ on the boundary of $U$. For every fixed $i\ge0$ one has
$$
 \langle P h^i v_{d,x},v_{d,z}\rangle
            =\phi(z)^i\langle v_{d,x},v_{d,z}\rangle+o(1).
$$
For a polynomial in $c$ this follows from the adjoint eigenvector equation at $z$ and the small forward block. Approximate $\phi^i$ uniformly on $\overline U$ by such polynomials and use weak convergence of the measures of $v_{d,x}$ to harmonic measure on $\partial U$. For the list $(I-P)\bar h^i u_{d,x}$ the conjugate powers occur by the approximate eigenvector equation at $z$ on the second space. Bessel's inequality, first on each finite list and then with the length tending to infinity, gives the upper bound $\sqrt{1-|\phi(z)|^2}$ on the limit superior of each absolute correlation. Their product tends to $1-|\phi(z)|^2$ by the Bergman kernel formula, so both bounds are attained.

On compact subsets of $U$ the product correlation is uniformly bounded below for all large $d$, since the product kernel converges locally uniformly and its limit there has no zeros. Local uniformity of the weighted comparison used in §6 also follows by normal families. More explicitly, the Dirichlet tails of $1/(\Psi-z)$ tend to zero uniformly for $z$ on compact subsets, by norm continuity from the area integral of $|c-z|^{-4}$ on the exterior. Each individual correlation is at most one and must therefore stay bounded below there as well. Thus the quotients in (10) are defined and locally bounded for large $d$. On the diagonal they converge to $1/(1-|\phi(z)|^2)$. Holomorphic polarization and normal families give (10). Taking derivatives on the diagonal after normalization gives (11), since the omitted nonvanishing holomorphic factors make no contribution.

For instance every subsequential local limit of $\log K^f_d(z,z)/\log d$ is harmonic on $U$ with values in $[2\delta,1]$. The family is locally precompact there by the bounds and (11), or by (10) after separating the nonvanishing factor on each compact disk. The bounds do not determine this harmonic function. And the local formulas (10) and (11) also hold on the ellipses. A global evaluation would need information beyond that common local behavior.
