# The generating function of the last target coefficient

Informal proof, 1 January 2027. Use the signed return trace $S_m$ of [FastReturnTrace](FastReturnTrace.md). Set $h=4^{-m}$ and define
$$
     T_m=[\xi^4] S_m(\xi/h),\qquad
                 B(z)=\sum_{m\ge1} 256^m T_m z^m .
$$
Here $256^m=h^{-4}$ puts the first resonance of the short recurrence at $z=1$. There is a rational function plus a **single** exterior function giving $B$ exactly. We prove that $B$ is differentially transcendental over $\mathbb C(z)$. In particular the sequence $T_m$ satisfies no nonzero linear recurrence with polynomial coefficients in $m$ at all sufficiently large $m$. The stronger local conclusion is that after continuation past the earlier poles, the germ on a left interval ending at $1$ satisfies no polynomial differential equation with coefficients meromorphic at $1$.

This concerns an auxiliary signed trace for which the leading constants themselves are rational. It is a test of what the quadratic recurrence can compress. No assertion about the nonexistence of a closed form for the area follows.

## 1. Scalar reduction

Put $P_0=c$, $P_{i+1}=P_i^2+c$, $J_0=1$, $J_{i+1}=2P_iJ_i$. Let $\Lambda_p F=[c^{-1}](F/(c+2)^p)$ at infinity and use the parameter derivative throughout. Write
$$
   A_m=J_m^2 P_m'/P_m,\qquad \lambda=-8c,\qquad
   D_0=0,\qquad D_{\ell+1}=\lambda D_\ell+4 J_\ell^2 P'_{\ell+1},
           \qquad F_m=A_m-D_m .
$$
By [FastReturnTrace (2)](FastReturnTrace.md#1-five-residues-at-infinity) at $k=4$, $b=2$,
$$
    h^{-6} T_m
       =\Lambda_5(J_m^2/8-4J_{m-1}^2)
            +\Lambda_4(A_m/16-6 A_{m-1}).                           \tag{1}
$$
Indeed $J_m^2/P_m$ has polynomial part $4J_{m-1}^2$, and $J_m^2P_m'/P_m^2$ has the same polynomial part as $8 A_{m-1}$. The larger negative powers of $P_m$ in that formula have strictly negative degree at infinity.

## 2. The exterior generating function

For $|c|>2$ put
$$
   C(c)=\frac1c+\sum_{\ell\ge0}
      \lambda^{-\ell-1}J_\ell^2
           \left(\frac{8c^2P'_\ell}{P_\ell P_{\ell+1}}
                              -\frac{4c}{P_{\ell+1}}\right).
                                                                        \tag{2}
$$
This is exactly $\lim_m\lambda^{-m}F_m(c)$. Subtract consecutive normalized terms, use $J_{\ell+1}=2 P_\ell J_\ell$ and $P'_{\ell+1}=2P_\ell P_\ell'+1$, and start with $F_0=1/c$. The series converges locally uniformly since $|J_\ell/P_\ell|+|P_\ell'/P_\ell|=O(2^\ell)$ on compact subsets of $|c|>2$ by escape as in [FastReturnTrace §3](FastReturnTrace.md#3-the-matrix-bound-behind-the-expansion). The parenthesized expression after multiplication by $J_\ell^2$ is $O(8^\ell)$ there and $|\lambda|>16$.

Each summand starts at degree at most $-\ell-2$ at infinity. The locally uniform convergence on any such circle gives the Laurent coefficients term by term. Hence
$$
     C(c)=1/c-1/(2c^2)+O(c^{-3}),\qquad
                    \Lambda_4 F_m=\Lambda_4(\lambda^m C) .          \tag{3}
$$
In the second identity the omitted terms after multiplication by $\lambda^m$ are still strictly negative powers. This equality holds at every finite depth.

For $|z|$ small sum (3) on a fixed circle of radius above two with $|cz|<2$. The only exterior pole of $C(c)/((c+2)^4(1+cz/2))$ is at $-2/z$, with zero residue at infinity. Consequently
$$
      \sum_{m\ge0} \frac{z^m}{16^m}\Lambda_4 F_m
          =-\frac{2C(-2/z)}{z(2-2/z)^4}
          =-\frac{z^3}{8(1-z)^4} C(-2/z).                          \tag{4}
$$
Let $R(z)$ be the series from (1), with $A$ replaced by $D$ on the right and the result summed with weights $(z/16)^m$, $m\ge1$. Then $R$ is rational. The required jets of $J$ and $P$ at $-2$ are finite sums of exponential polynomials in $m$ by [FastReturnTrace (8)](FastReturnTrace.md#4-rational-data-from-the-negative-tip). The jets of $D$ satisfy a fixed triangular linear recurrence with just such forcing. This specifies $R$ by finite rational operations. From (1), (4), using $\Lambda_4 F_0=0$,
$$
       \boxed{\displaystyle B(z)=R(z)
                  -\frac{(1-6z)z^3}{128(1-z)^4}\ C(-2/z) .}         \tag{5}
$$
The right side continues meromorphically throughout $|z|<1$. The [rational checks](check_return_trace.py) compare (4)–(5) against the separate finite trace recurrence.

## 3. A second logarithmic derivative

Let $c=-2-t$ with $t$ in the right half-plane near zero. Take the fixed point $\beta=(1+\sqrt{1-4c})/2$ near two, $\sigma=\beta+c$, and $\rho=2/3$, so $\sigma=-\rho t+O(t^2)$. Define
$$
    L_\ell=\tfrac12\partial_c\log(P_\ell^2-\beta^2),\qquad
    Z_\ell=\tfrac12\partial_c\log(P_\ell^2+\sigma).
$$
These are logarithmic derivatives, independent of logarithm choices. Both denominators are nonzero for an escaping critical orbit, since a zero would force eventual equality to the fixed point. The factorization
$$
        P_{\ell+1}^2-\beta^2=(P_\ell^2-\beta^2)(P_\ell^2+\sigma)
$$
gives $L_{\ell+1}=L_\ell+Z_\ell$. Also
$$
   (P_\ell^2-\beta^2)L_\ell+(P_\ell^2+\sigma)Z_\ell=P'_{\ell+1}.
$$
This follows by adding the two half derivatives, using $\sigma-\beta^2=2c$. Since $4\beta^2=\lambda+4\sigma$, we get
$$
    4P_\ell^2 L_{\ell+1}=4P'_{\ell+1}+\lambda L_\ell+
                                             4\sigma(L_\ell-Z_\ell).
$$

In the definition of $C$ by the limit, replace $A_m$ by $J_m^2 L_m$. This leaves the limit unchanged. Indeed for large $|P_m|$ the absolute change before division by $\lambda^m$ is at most
$$
          C'\, |J_m/P_m|^2(1+|P'_m/P_m|)=O(8^m).
$$
Telescoping with the last identity now gives
$$
  C(c)=\frac{2\beta-3}{(2\beta-1)\sigma}+\sum_{\ell\ge0}E_\ell(t),
     \qquad E_\ell(t)=4\sigma\lambda^{-\ell-1}J_\ell^2(L_\ell-Z_\ell).
                                                                        \tag{6}
$$
The initial fraction is $L_0$, with expansion $-1/(2t)-7/36+O(t)$. The advantage of (6) is the explicit factor $\sigma$ and the behavior of the two logarithmic derivatives. For each fixed $\ell$, $P_\ell^2-\beta^2=P_{\ell+1}-\beta$ vanishes simply at $t=0$, with $t$ derivative $\rho 4^{\ell+1}$ by the critical recurrence. Thus $L_\ell=-1/(2t)+O_\ell(1)$, and $Z_\ell$ is regular there. Using $J_\ell(-2)^2=16^\ell$, the singularity of $E_\ell$ is removable and
$$
                            E_\ell(0)=1/12 .                        \tag{7}
$$

## 4. The whole dyadic sum, with a vanishing error

Put $K(x)=\tanh(\sqrt x)/\sqrt x$ with $K(0)=1$. As $t\to0$ in the right half-plane we have
$$
   \boxed{\displaystyle C(-2-t)=-\frac1{2t}-\frac7{36}
                 +\frac1{12}\sum_{\ell\ge0}K(\rho4^\ell t)+o(1).}    \tag{8}
$$
It will suffice to have this uniformly on closed angular subsectors. We give the three estimates for passing to the sum.

**A fixed range of scales.** Set $x=\rho4^\ell t$, $v=\sqrt x$. By the compact cosine limits of [ReturnCoordinates (9)](ReturnCoordinates.md#the-growing-list-of-real-centers), locally uniformly in $x$ with derivatives,
$$
        P_\ell\to2\cosh v,\qquad
                     4^{-\ell}J_\ell\to-\sinh v/v.
$$
The second follows by the starting-point derivative there. Away from $x=0$ on compact annuli with $\Re x\ge0$ the limiting factors $4\sinh^2 v$ and $4\cosh^2 v$ do not vanish. We obtain
$$
  4^{-\ell}(L_\ell-Z_\ell)\to
       -\rho\,\partial_x\log(\tanh v)
       =-\frac{\rho}{2v\sinh v\cosh v}.
$$
Also $(16/\lambda)^\ell\to1$ and $4^\ell\sigma\to-x$. Hence $E_\ell(t)\to(\rho/8) K(x)=K(x)/12$. For $\delta\le|x|\le A$ the number of scales is bounded for fixed $\delta,A$ and each index tends to infinity with $t\to0$.

**Small scales.** The functions $E_\ell(x/(\rho4^\ell))$ are analytic and bounded uniformly on a fixed small $x$ disk. Indeed divide the first denominator by $x$ at its simple zero and use the compact convergence with derivatives and the nonzero value of the quotient at zero. The other denominator is bounded away from zero. The prefactor $4^\ell\sigma$ removes the remaining simple pole. Finitely many small indices can be handled by shrinking the disk. By (7) and Cauchy's estimate the difference from $K(x)/12$ is $O(|x|)$ there. Thus the sum over $|x|\le\delta$ costs $O(\delta)$.

**Large scales.** Fix $A$ large enough that $|2\cosh\sqrt x|>6$ when $|x|\ge A$, $\Re x\ge0$. At the first $N$ with $|\rho4^N t|\ge A$, the compact convergence implies $|P_N|>5$ for small $t$. From here the escape estimates give
$$
       |J_{N+n}/P_{N+n}|+|P_{N+n}'/P_{N+n}|\le C_A 4^N 2^n.
$$
Subtracting the fractions for $L_\ell$ and $Z_\ell$ gives
$|P_\ell^2(L_\ell-Z_\ell)|\le C'(1+|P_\ell'/P_\ell|)$ on this tail. Thus $|E_{N+n}|\le C_A(8/|\lambda|)^n$ since $|t|4^N$ and $(16/|\lambda|)^N$ stay bounded. The kernel also has a summable bound from $K(x)=O(|x|^{-1/2})$. Apply dominated convergence to the differences from index $N$ onwards, using the compact comparison for each fixed $n$. This proves (8).

## 5. From the last coefficient to a family of grids

Write $G(t)=C(-2-t)+1/(2t)+7/36$, and put
$$
   a_n=\frac{\pi^2}{4\rho}4^{-n},\qquad
   H_p(s)=\sum_{\substack{j\in\mathbb Z\\ q\ge1\ \mathrm{odd}}}
                  \frac{4^{-j}}{(s+q^2 4^{-j})^p},\qquad p\ge3 .
$$
The series converges locally uniformly off the nonpositive real ray. For $j\ge0$ the cost is $O(2^{-j})$ by the mesh, and for $j<0$ it is $O(4^{(p-1)j})$. For every integer $k\ge2$,
$$
        a_n^k G^{(k)}(a_n s)\ \longrightarrow\
                   \frac{2(-1)^k k!}{3\pi^2}H_{k+1}(s)
                                      \qquad(\Re s>0).             \tag{9}
$$
Indeed,
$$
                       K(x)=\sum_{q\ge1\ \mathrm{odd}}
                                 \frac{2}{x+\pi^2 q^2/4}.
$$
Integrate $\tanh z/(z^2-x)$ on squares with vertical and horizontal sides at $\pm n\pi$. The integrals tend to zero by the uniform bound on $\tanh$ there. The residues at $\pm\sqrt x$ sum to $K(x)$ and those at the poles of $\tanh$ give the negative of the series. Substitute in (8), differentiate in $s$ and take $j=\ell-n$. The error tends to zero with all derivatives on compact subsets of the right half-plane by Cauchy's estimate. The differentiated sums are absolutely dominated by the grid bounds, giving (9).

Suppose $B$ had a differential algebraic relation on a left interval at $1$ over the field of meromorphic germs there. From (5), the rational substitution $z=2/(2+t)$ and the invertible triangular change of derivatives, the same would hold for $G$ at $0$. Then $G''$ would have such a relation. Indeed, in a relation of minimal order and then minimal degree in the top derivative, the derivative with respect to that formal variable does not vanish after evaluation, by minimality. Differentiate and solve for the next derivative. All higher derivatives lie in a field of finite transcendence degree over the coefficient field, so some finite list starting at $G''$ must be dependent.

In a relation among these higher derivatives use $t=a_n s$. For each distinct monomial $\prod_{k\ge2}(G^{(k)})^{e_k}$ with nonzero coefficient of order $b$ at zero, the exponent of $a_n$ is $b-\sum k e_k$. Divide by the smallest such power and use (9). This gives a nonzero polynomial relation among the formal grid variables with coefficients in $\mathbb C(s)$, since the retained monomials remain distinct and their leading coefficients are nonzero multiples of $s^b$. The relation holds on $\Re s>0$, hence on the slit plane by analytic continuation.

## 6. Why these grid functions are independent

We adapt [the binary argument for the area transform](TipStieltjes.md#2-rescaling-near-a-negative-argument). The weights here are $4^{-j}$ and the first index is three, so we give the details needed at the two different exponents.

Clear the denominators in a putative relation. Choose $x_0\in(0,1/2)$ with eventually alternating binary digits so that no nonzero coefficient polynomial vanishes at $-x_0^2$. This is possible by density. For every binary sequence $\beta$ with $\beta_0=0$ and eventually alternating digits put $b_k=\sum_{j=0}^k\beta_j 2^j$. Choose even positive integers $m_n$ with
$$
 x_n=2^{-n}m_n\to x_0,\quad
 m_n\bmod 2^{k+1}=b_k\ \text{eventually for each }k,\quad
 \operatorname{dist}(m_n,2^k(2\mathbb Z+1))\ge c_\beta 2^k
                                      \quad(k\ge k_\beta).           \tag{10}
$$
Use the high digits of $\lfloor 2^n x_0\rfloor$ and replace the lowest $\lfloor n/2\rfloor$ digits by the indicated digits of $\beta$. The runs of identical digits up to the leading one are bounded uniformly in $n$, including across the join. Approaching the odd lattice within $2^{k-B}$ for $k\ge B$ requires a run of $B$ equal digits just below position $k$. Above the leading one only the first following position needs the same check, since beyond it the relative distance is at least $1/2$. This proves (10).

Put $\delta=2^{-n}$ and $s_n=-x_n^2+2i x_n\delta$. Then for $p\ge3$,
$$
     (2x_n)^p\delta^{p-2}H_p(s_n)\to W_p(\beta)
       =\sum_{\ell\ge0}4^{-\ell}
                 \sum_{q\ {\rm odd}}(i+q2^{-\ell})^{-p}
          +\sum_{k\ge1}4^k\sum_{q\ {\rm odd}}(i+2^k q-b_k)^{-p}.    \tag{11}
$$
Both inner sums on the right include all signed odd integers. Indeed write $y=q2^{-j}$ in $H_p$ and restrict to $x_0/2<y<3x_0/2$. The complement is bounded before rescaling by comparison with $H_p(1)$. With $\ell=j-n$ the summand after scaling on the retained interval is
$$
        4^{-\ell}
          \left(i+\frac{y+x_n}{2x_n}(q2^{-\ell}-m_n)\right)^{-p}.
$$
For $\ell\ge0$ the translated lattice is unchanged since $m_n$ is even. Its absolute cost after the prefactor is $O(2^{-\ell})$. For $\ell=-k<0$ use the residue of $m_n$ modulo $2^{k+1}$. The shifted lattice has spacing $2^{k+1}$ and stays at distance at least $c_\beta2^k$ from zero for $k\ge k_\beta$, giving cost $O_\beta(2^{(2-p)k})$. The finitely many other grids are bounded by the imaginary part and summability at infinity. Each fixed shifted point eventually lies in the retained interval with $y\to x_0$. Dominated convergence proves (11).

Give $H_p$ weight $p-2$ and retain the monomials of largest total weight in the relation, using (11). This gives a nonzero complex polynomial vanishing for **every** vector $W(\beta)$ on the finite list of indices involved. Indeed only nonzero fixed scalars and the nonzero evaluations of coefficients at $-x_0^2$ enter the retained terms.

Choose such a polynomial of least total degree and let $p$ be its smallest index of dependence. Fix any admissible $\beta$. Keep the digits below $L$, put $B$ zeros from $L$ to $L+B-1$, then a one at $k_*=L+B$, followed by alternation starting with zero. Call the new sequence $\tilde\beta$. For every fixed $r\ge3$,
$$
    |W_r(\tilde\beta)-W_r(\beta)|=O_{\beta,r,B}(2^{-(r-2)L}),
   \qquad
    |W_p(\tilde\beta)-W_p(\beta)|\gtrsim_{\beta,p} 2^{-(p-2)L}
                                                                        \tag{12}
$$
for $B$ fixed sufficiently large, $L\to\infty$. To verify the lower bound, let $b=b_{L-1}$, which is between $2^L/4$ and $3\cdot2^L/4$ for large $L$ by eventual alternation. The old tail from $L$ is $O_{\beta,r}(2^{-(r-2)L})$. In the new one up to $k_*-1$ the residue is $b$, separated by at least $2^k/4$ from the odd lattice. At $k_*+1$ the new residue divided by $2^{k_*+1}$ is between $1/2$ and $3/4$. At larger $k$ the alternating highest digits keep the relative distance from the odd lattice bounded below. At $k_*$ the same bound holds except for $q=1$. All these nonexceptional terms together therefore cost $O_r(2^{-(r-2)L})$ independently of $B\ge2$. The exceptional term is
$$
                           4^{L+B}(i-b)^{-r}.
$$
Its modulus is comparable to $4^B 2^{-(r-2)L}$. This gives (12).

Subtract the two polynomial evaluations and divide by the change in $W_p$. All later coordinate changes divided by this denominator tend to zero. The partial derivative in coordinate $p$ therefore vanishes at every $W(\beta)$. It is a nonzero polynomial of smaller degree, a contradiction. This proves independence, hence the claimed differential transcendence.

Finally a finite linear recurrence with polynomial coefficients gives a linear differential equation for the generating series by multiplying by powers of $z$, summing and using $z\,d/dz$ for the index. A finite initial polynomial can be removed by differentiation. Rescaling by $256^m$ preserves this implication. The result therefore excludes such a recurrence while remaining consistent with the exact short calculation of each individual trace.
