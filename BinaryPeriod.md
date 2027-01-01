# Binary congruences of the Laplace weights and a single elliptic series

Informal, 1 January 2027. Let $\Psi(w)=w-1/2+\sum_{m\ge1}b_m w^{-m}$ be the inverse exterior map of the Mandelbrot set. Write $e_m=m b_m^2$ and use the odd labels from [the Laplace jumps](PositiveJumps.md), with
$$
 q=2n-1,\quad U_q=\sum_{\ell\ge0} e_{2^\ell q},\quad
 T_n=4\cdot16^q U_q,\quad T(z)=\sum_{n\ge1}T_n z^n,\quad \rho=1/256 .
$$
These normalizations give $1-|M|/\pi=4T(\rho)$ with absolute convergence. We use $v=v_2$ with $v(0)=+\infty$, and $s_2(n)$ for the binary digit sum. Every $T_n$ is a positive integer by [JumpModes (14)](JumpModes.md).

We prove for every $n\ge1$ that
$$
 \boxed{\begin{aligned}
 v(T_n)&=2s_2(n)-2,\\
 v(T_{2n}-T_n)&=2s_2(n)-2+1+v(n).
 \end{aligned}}                                                     \tag{1}
$$
In particular only the powers of two have odd $T_n$. We also prove that a fixed elliptic series and its Euler derivatives, with a polynomial correction, give every prescribed number of low binary digits **simultaneously at all indices**. The degree bound is linear in the number of digits. This statement uses the quadratic orbit recurrence at more than the level of (1). At the real endpoint, (29) separates one fixed product of Gamma values at sevenths from a convergent rational sequence. The rational limit remains unknown. The cusp gives a logarithmic lower bound on the error, even after eliminating an exponentially growing coefficient in (26). See the [exact checks](check_binary_period.py).

## 1. The Catalan term

Put
$$
      C_n=\frac1{4(2n-1)}\binom{2n}{n}^2
         =(2n-1)\operatorname{Cat}_{n-1}^2,\qquad
      \kappa_n=2s_2(n)-2 .
$$
Here $\operatorname{Cat}_j=\binom{2j}{j}/(j+1)$. Thus $v(C_n)=\kappa_n$ by the factorial valuation formula. The notation $\mathbb Z_2\langle x\rangle$ denotes series in $x$ with 2-adic integer coefficients tending to zero 2-adically.

We claim that
$$
  T_n=C_n R(n)^2 + Z_n,\qquad
  R\in 1+8x\mathbb Z_2\langle x\rangle,\qquad
  Z_n\in\mathbb Z,\quad v(Z_n)\ge2n+1.                               \tag{2}
$$
In fact $Z_n=4\cdot16^q\sum_{\ell\ge1}e_{2^\ell q}$. The vanishing for $2^\ell>(q+3)/2$ and the estimate
$v(e_{2^\ell q})\ge-3q-1/3$ for $\ell\ge1$ follow from [JumpModes §7](JumpModes.md). This gives the bound on $Z_n$ by integrality of the valuations and the dyadic denominators.

For the odd term use $Q_0=1$, $Q_j(t)=Q_{j-1}(t)^2+t^{2^j-1}$. We have $-q b_q=[t^{2n}]Q_j^{q/2^j}$ for large $j$. Retaining just $Q_1=1+t$ gives
$$
                \binom{n-1/2}{2n}=(-1)^n16^{-n}\binom{2n}{n}.
$$
After squaring, dividing by $q$ and multiplying by $4\cdot16^q$, the result is $C_n$. Define $R(n)$ to be the ratio of the true unsquared coefficient to the displayed binomial.

Here is a series for $R$ with uniform divisibility estimates. Take any finitely supported family of orders $u_i\ge0$, $i\ge2$, and put
$$
  r=\sum_{i\ge2} 2^{i-1}u_i,\qquad l=\sum_{i\ge2}u_i,\qquad
  s=2r-l.
$$
Write $(x)_{\underline j}$ and $(x)_{\overline j}$ for falling and rising factorials. The summand for this family is
$$
  \frac{(2x)_{\underline s}}
    {(x-1/2)_{\underline r}\ (1/2-x)_{\overline{r-l}}}
  \ \prod_{i\ge2}
    \binom{2^{-i}(2x-1-\sum_{j>i}2^j u_j)}{u_i}.                    \tag{3}
$$
Indeed after expanding down to $Q_1$, the remaining coefficient at $x=n$ is $\binom{n-1/2-r}{2n-s}$ if $s\le2n$ and zero otherwise. Dividing by the first binomial gives precisely the prefactor. Its numerator vanishes also in the second case. This is the odd specialization of the calculation in [Valuations](Valuations.md).

The empty family contributes one. In (3) there are $s$ denominator factors of the form $(a\pm2x)/2$ for odd $a$. The reciprocal of each $a\pm2x$ lies in $\mathbb Z_2\langle x\rangle$ and its coefficient of degree $j$ has valuation $j$. The numerator $(2x)_{\underline s}$ has a factor $x$ for $s>0$ and is divisible coefficientwise by $2^{\lceil s/2\rceil}$, by the even indices in the product. The binomials cost at most $\sum_i(iu_i+v(u_i!))$. Hence all coefficients in (3) have valuation at least
$$
  s+\lceil s/2\rceil-\sum_i(iu_i+v(u_i!))
    =\lceil s/2\rceil+\sum_i((2^i-i-2)u_i+s_2(u_i)).
$$
This is at least $\lceil s/2\rceil+1\ge3$ for nonempty families, as $s\ge3$. Only finitely many orders occur at bounded $s$. This proves (2) and gives $R(0)=1$.

## 2. Exactly how the digits change

The first assertion of (1) follows from (2), since
$\kappa_n\le n/2^{v(n)}-1$. For the latter inequality use $s_2(n)=s_2(n/2^{v(n)})$ and $s_2(u)\le (u+1)/2$ for odd $u$.

Let $h=v(n)$. The ratio of the two central binomials is
$$
  O_n=\frac{\binom{4n}{2n}}{\binom{2n}{n}}
    =\prod_{j=1}^n\left(1+\frac{2n}{2j-1}\right).
$$
Thus $O_n^2\equiv1\bmod 2^{h+2}$. Both $R(2n)$ and $R(n)$ are one modulo $2^{h+3}$. It follows that
$$
       \frac{C_{2n}R(2n)^2-C_nR(n)^2}{C_n}
             \equiv \frac{2n-1}{4n-1}-1
             =-\frac{2n}{4n-1}\pmod{2^{h+2}}.
$$
This has valuation $h+1$. Also $2n+1>\kappa_n+h+1$, by the bound just given and $h<n$. The two $Z$ terms therefore do not change the leading digit. This proves (1).

More generally, for $j>i\ge0$,
$$
               v(T_{2^j n}-T_{2^i n})=\kappa_n+h+i+1 .
$$
Indeed the successive differences have strictly increasing valuations. The same equality holds with the first term replaced by the limit in $\mathbb Z_2$. By (2) this limit is explicitly
$$
    -\frac14\binom{2n}{n}^2\prod_{j\ge0} O_{2^j n}^2 .
$$
The limit on each such sequence agrees exactly with the simpler system in which one keeps only the first quadratic step.

## 3. A power series with integral coefficients at two

Use formal series over $\mathbb Q$,
$$
     Z(z)=\exp\left(\sum_{n\ge1}\frac{T_n}{n} z^n\right)
         =\prod_{j\ge1}(1-z^j)^{-b_j^*},\qquad
     b_j^*=\frac1j\sum_{u\mid j}\mu(j/u)T_u .
$$
Here $\mu$ is the Möbius function. The product follows by taking a formal logarithmic derivative. All $b_j^*$ are integral at two. In fact, for $r\ge0$ and $u$ odd,
$$
                   b_{2^r u}^*\equiv \mu(u)\pmod 2.                 \tag{4}
$$
For $r=0$ only $T_1$ in the divisor sum is odd. For $r>0$ write the numerator as a sum over $v\mid u$ with weights $\mu(u/v)$ of $T_{2^r v}-T_{2^{r-1}v}$. Each difference has valuation $r+\kappa_v$ by (1). Again only $v=1$ survives after division and reduction. This proves (4). Binomial coefficients of any $2$-adic integer are integral at two, by approximating it by nonnegative integers. Thus $Z\in1+z\mathbb Z_2[[z]]$. This conclusion does not hold at all primes. For instance $T_1=9$ and $T_3=105620$ give a nonintegral exponent at three.

As real series both $Z$ and its first derivative converge at $\rho$ by positivity of $T_n$ and $T(\rho)<\infty$. The same logarithmic derivative therefore gives
$$
                 1-|M|/\pi=4\rho\,Z'(\rho)/Z(\rho).                \tag{5}
$$
The real series $Z$ has no zeros on the closed disk of radius $\rho$, since its logarithm converges absolutely throughout.

## 4. A single elliptic series suffices at every fixed binary precision

Use $\mathcal D=z\,d/dz$ and put
$$
 \mathcal E(z)=\sum_{n\ge1} C_n z^n
       =\frac14\left(1-\frac2\pi\int_0^{\pi/2}
                                 \sqrt{1-16z\sin^2 t}\,dt\right).
$$
The integral for $|z|<1/16$ follows by binomial expansion and the elementary recurrence for integrals of even powers of sine. Equivalently $1-4\mathcal E$ is the hypergeometric series with parameters $-1/2,1/2;1$ at $16z$.

For every integer $k\ge1$ there are explicit integer polynomials $P_k,H_k$ of degrees at most $8k,k$ respectively, $P_k(0)=1$, $H_k(0)=0$, such that
$$
 \boxed{\displaystyle
  v\left([z^n]\big(T-P_k(\mathcal D)\mathcal E-H_k\big)\right)
                     \ge k+v(n)\quad(n\ge1).}                       \tag{6}
$$
In particular the formal primitives with respect to $dz/z$, normalized to be zero at zero, agree modulo $2^k$. For $k\ge2$ the exponentials of these primitives also agree to this precision and lie in $\mathbb Z_2[[z]]$. Indeed their ratio is the exponential of a series divisible by $2^k$ with zero constant term, hence is one modulo $2^k$ using $v(j!)\le j-1$ for $j\ge1$.

To prove (6), in (3) discard all $s\ge 2k$. In each remaining family retain only degrees below $k$ in the **product** of the reciprocals of the odd linear forms after factoring out the twos. The discarded degrees of the product have coefficient valuations at least $k$. The remaining polynomial multiplier, including all scalar factors, is integral at two by the same estimate as for (3). Its degree is at most $s+l\le 4s/3$. Hence the polynomial for $R$ has degree less than $4k$ and agrees with $R$ coefficientwise modulo $2^k$, with constant one exactly. Choosing integer representatives for its coefficients, then squaring, gives $P_k$. Since $R^2-P_k$ has zero constant term, its value at $n$ is divisible by $2^{k+v(n)}$. Take $H_k(z)=\sum_{n=1}^k Z_n z^n$. For $n>k$ we have $2n+1>k+v(n)$. This proves the claim.

### Why integer squares alone diverge

In (6) write $P_k=p_k^2$. For **any** integer polynomial $p_k$ agreeing with $R$ modulo $2^k$, the positive evaluations $(P_k(\mathcal D)\mathcal E)(\rho)$ tend to infinity. Already $b_7=987/32768$ gives $R(4)=-987/5$ by (3). Thus $5p_k(4)+987$ is a nonzero integer divisible by $2^k$. The $n=4$ term alone gives a lower bound
$$
              C_4\rho^4\left((2^k-987)/5\right)^2
                  \qquad (2^k\ge987).
$$
So a device that reduces all the low bits to a simple function need not approximate its value at the real endpoint. We next give a construction that does converge there.

## 5. A common pair of special values for the whole area

Use the field $\mathbb F=\mathbb Q(\sqrt{-7})$ with the positive imaginary choice of square root, and set
$$
 u=\frac{-3+\sqrt{-7}}8,\qquad
 \lambda=\frac1{16u^2}=\frac{1+3\sqrt{-7}}{32},\qquad
 \rho_*=\lambda/16 .
$$
We have $|u|=1/2$, $|\lambda|=1/4$. At two use the embedding where $u$ is an odd unit. This is available by lifting the simple root of $4u^2+3u+1=0$ modulo two and gives $u\equiv1\bmod4$. The choice enables the binary comparison in §7 and the real Gamma evaluation in §8.

For complex $x$ off the cut $[1,\infty)$ use normalized functions with the **parameter** as argument,
$$
   E(x)=\frac2\pi\int_0^{\pi/2}(1-x\sin^2 v)^{1/2}dv,\qquad
   K(x)=\frac2\pi\int_0^{\pi/2}(1-x\sin^2 v)^{-1/2}dv .
$$
Thus $E(16z)=1-4\mathcal E(z)$. Put
$$
  L_0=1,\qquad L_m=u^{2m}T_m/C_m \quad(m\ge1),\qquad
  s=(1-z)^{1/3},\qquad t=1-s .
$$
For a function $Y$ analytic at $\lambda$ define the finite expression
$$
    D_N[Y]=[z^N]\frac{1}{1-z}
            \sum_{m=0}^N L_m\frac{(\lambda t)^m}{m!}Y^{(m)}(\lambda s).
                                                                    \tag{7}
$$
The notation $Y^{(m)}$ means differentiation in its argument. Only derivatives through order $N$ at $\lambda$ enter, since $s=1-t$ and $t$ vanishes at zero.

There are explicitly computable coefficients $A_N,B_N\in\mathbb F$ such that
$$
 \boxed{\displaystyle
       D_N[E]=A_N K(\lambda)+B_N E(\lambda)
              \longrightarrow a=|M|/\pi.}                           \tag{8}
$$
The same two constants occur for every $N$. No value of an elliptic function at another argument is ever needed. In particular §8 expresses these constants in Gamma values at sevenths, algebraic numbers and $\pi$. Complex quantities are auxiliary and one can take real parts in (8).

To form the coefficients, define the polynomial
$$
       P_N^*(x)=\sum_{j=0}^N \binom{x}{j}(\Delta^j L)_0
                                 [z^N]\frac{t^j}{1-z},               \tag{9}
$$
where $\Delta$ denotes the forward difference. For each nonnegative integer $n$,
$$
          P_N^*(n)=[z^N]\frac{1}{1-z}
                  \sum_{m=0}^n\binom nm t^m s^{n-m} L_m
$$
by the binomial theorem. Equivalently
$$
       D_N[Y]=\big(P_N^*(x\partial_x)Y\big)(\lambda).
$$
For the last identity it suffices to test on monomials, since both sides use only the $N$-jet at $\lambda$. With $\Theta=x\partial_x$, the power series for the two integrals give
$$
       \Theta E=(E-K)/2,\qquad
       \Theta K=\frac{E}{2(1-x)}-\frac K2,\qquad
       \Theta^2 E=-\frac{x}{4(1-x)}E .                              \tag{10}
$$
Reduce (9) by these identities and evaluate at $\lambda$ to obtain $A_N,B_N$. Fix this precise reduction, so no assumption on algebraic independence of the two special values is involved.

## 6. Convergence at the area endpoint

Define, for $m\ge1$,
$$
 H_m(v)=\frac{E^{(m)}(v)}{E^{(m)}(0)},\qquad
       F_m(z)=t^m H_m(\lambda s).
$$
Differentiating the integral shows that $H_m$ is the average of $(1-v\sin^2 y)^{1/2-m}$ under the probability proportional to $\sin^{2m}y\,dy$ on $[0,\pi/2]$. In particular $|H_m(v)|\le(1-|v|)^{1/2-m}$ when $|v|<1$. Since
$$
        L_m\lambda^m E^{(m)}(0)/m!
             =-4T_m/256^m=-U_{2m-1},
$$
we have the exact formula
$$
 D_N[E]=[z^N]\frac{E(\lambda s)-\sum_{m\ge1}U_{2m-1}F_m(z)}{1-z}.    \tag{11}
$$
For the finite coefficient, terms with $m>N$ are zero. We prove the uniform bounds, for some $c,C>0$,
$$
 \begin{aligned}
     \left|[z^N]\frac{F_m(z)}{1-z}\right|&\le C\exp(-c m/(N+1)^{1/3}),\\
     \left|[z^N]\frac{F_m(z)-1}{1-z}\right|&\le
                       C\min(1,m/(N+1)^{1/3}).                      \tag{12}
 \end{aligned}
$$

Take $\epsilon>0$ small and work in $|z|<1+\epsilon$, $|\arg(1-z)|<\pi/2+\epsilon$. Here $|\arg s|<\pi/6+\epsilon/3$ and $|s|\le(2+\epsilon)^{1/3}$. We have
$$
                      |1-s|+\tfrac14 |s|\le1-c|s|.
$$
Indeed $2\cos(\pi/6)-1/2>(15/16)2^{1/3}$. Squaring $|1-s|\le1-(1/4+c)|s|$ now proves the claim for sufficiently small $c,\epsilon>0$. It follows that
$$
  |F_m(z)|\le \left(\frac{|1-s|}{1-|s|/4}\right)^m
              \le e^{-cm|s|},\qquad
  |F_m(z)-1|\le C\min(1,m|s|).
$$
For the second bound use the first when $m|s|\ge1$. Otherwise differentiate along the segment from zero to $s$, using the integral for $H_m$. Similarly $|E(\lambda s)-1|\le C|s|$.

For large $N$, integrate against $z^{-N-1}dz/(2\pi i)$ on the circle of radius $1+\epsilon/2$ indented toward $1$ along $z=1+r e^{\pm i(\pi/2-\epsilon/2)}$. Connect the two rays at $r=1/(N+1)$ by the long arc on the left of $1$. The factor $|z|^{-N-1}$ is bounded there, decays like $O(e^{-cNr})$ along the rays and is exponentially small on the outer circle. The additional factor $1/|1-z|$ is canceled by arc length on the small arc. On each ray use
$$
          \int_{1/(N+1)}^\infty e^{-c N r} r^\alpha \frac{dr}{r}
                                 =O(N^{-\alpha})
                        \qquad (\alpha=0,1/3).
$$
For the first of (12) retain the exponential estimate using $|s|\ge(N+1)^{-1/3}$. The second follows by using separately the bounds $O(1)$ and $O(m|s|)$. Increase constants to handle bounded $N$, since $F_m$ vanishes to order at least $m$ at zero. The same argument gives $[z^N]\big(E(\lambda s)/(1-z)\big)=1+O((N+1)^{-1/3})$.

Combining (11) and (12) proves
$$
     |D_N[E]-a|\le C (N+1)^{-1/3}
      +C\sum_{m\ge1} U_{2m-1}\min(1,m/(N+1)^{1/3}).                  \tag{13}
$$
The bound tends to zero by summability. This establishes (8) without needing a rate for the tail of the area series. It also shows that the approximation near the endpoint still requires control of increasingly large labels.

## 7. Precision at two

For the odd part alone replace $L_n$ by $L^\circ(n)=u^{2n}R(n)^2$ in (9). Use $P_N^\circ$ for this polynomial. With $k=v(N+1)$ we have
$$
         v(P_N^\circ(n)-L^\circ(n))\ge k+2+v(n)
                                                   \qquad(n\ge1).  \tag{14}
$$
First $u^{2x}\in1+8x\mathbb Z_2\langle x\rangle$ by expanding $(1+(u^2-1))^x$ in binomials. The $j$th term has valuation at least $3j-v(j!)$ and has a factor $x$ for $j>0$. Hence $L^\circ\in1+8x\mathbb Z_2\langle x\rangle$.

Expand the binomial average at $s=0$, using the backward difference $\nabla L_m=L_m-L_{m-1}$:
$$
 \sum_{m=0}^n\binom nm t^m s^{n-m} L_m
          =\sum_{j=0}^n (-1)^j\binom nj (\nabla^j L)_n s^j.
$$
For $j>0$,
$$
       [z^N]\frac{s^j}{1-z}
       =(-1)^N\binom{j/3-1}{N}
       =(-1)^N \frac{3(N+1)}j\binom{j/3}{N+1}
$$
has valuation at least $k-v(j)$. Also $v(\binom nj)\ge v(n)-v(j)$. For the odd part $v((\nabla^j L^\circ)_n)\ge3+v(j!)$, by applying differences to each monomial. Indeed the $j$th difference of an integral monomial at an integer is divisible by $j!$ by its falling factorial expansion. Since $v(j!)-2v(j)\ge-1$ (use $v(j!)\ge 2^{v(j)}-1$), the error has valuation at least $k+v(n)+2$.

For the full sequence all the $L_n$ are integral at two by (1). Thus the same expansion gives
$$
      v(P_N^*(n)-L_n)\ge k+v(n)-2\lfloor\log_2 n\rfloor\quad(n\ge1).
$$
In particular there is simultaneous real convergence in (8) and convergence at two of each fixed polynomial sample along $N=2^k-1$. These are different statements. In the latter convergence we make no substitution of $\rho_*$ into an infinite series over the 2-adic field. Indeed $|\rho_*|_2=256$.

## 8. Evaluation of the two constants

Here are formulas using only Gamma values at sevenths, algebraic numbers and $\pi$. Define
$$
 \begin{aligned}
   \Omega&=\left(\frac1{14\pi}
             \prod_{j\in\{1,2,4\}}
                 \frac{\Gamma(j/7)}{\Gamma(1-j/7)}\right)^{1/2},\\
   C&=\lambda^{-1/4},\qquad
   B=\frac{1-\lambda}{8\lambda^{3/2}} .
 \end{aligned}
$$
All roots in this section are principal. Then
$$
 \boxed{\begin{aligned}
   K(\lambda)&=\left(\frac{16i}{\lambda(1-\lambda)}\right)^{1/6}
                        \Omega,\\
   E(\lambda)&=(1-\lambda)
       \left(K(\lambda)+\frac{2}{B-1}
          \left(\frac{K(\lambda)}4
               -\frac1{\pi C(1-\lambda)K(\lambda)}\right)\right).
 \end{aligned}}                                                     \tag{15}
$$

For the proof, combine the [descending Landen formula](https://dlmf.nist.gov/19.8#E12) with the [imaginary modulus transformation](https://dlmf.nist.gov/19.7#E2). They give
$$
       K(1-x)=x^{-1/4} K(f(x)),\qquad
          f(x)=-\frac{(1-\sqrt x)^2}{4\sqrt x}.
$$
Indeed the intermediate parameter is $v=((1-\sqrt x)/(1+\sqrt x))^2$, the first factor is $2/(1+\sqrt x)$ and the next $(1-v)^{-1/2}$. These formulas hold first on $(0,1)$ and by continuation near $\lambda$. For example one can use the right half of the unit disk, where $|v|<1$, $\Re(f(x))<1$ and $1-x$ stays off the cut.

Now $\sqrt\lambda=(3+\sqrt{-7})/8$ satisfies $4(\sqrt\lambda)^2-3\sqrt\lambda+1=0$. Thus $f(\lambda)=\lambda$ and $f'(\lambda)=B\ne1$. In particular
$$
             \tau=i K(1-\lambda)/K(\lambda)
                    =i C=(1+\sqrt{-7})/2 .
$$
For $J(x)=K(1-x)$ the [Legendre relation](https://dlmf.nist.gov/19.7#E1) and (10) give
$$
                 K J'-K' J=-1/(\pi x(1-x)).
$$
Substitute the differentiated transformation for $J$ at $\lambda$. Solving for $\lambda K'(\lambda)$ proves the second line of (15) by (10).

For the first line, use the [theta formulas for the periods](https://dlmf.nist.gov/20.9#E2) and the [theta product](https://dlmf.nist.gov/20.4#E6) with [the derivative product](https://dlmf.nist.gov/20.4#E2). They give
$$
           K(\lambda)^6=\frac{16\eta(\tau)^{12}}{\lambda(1-\lambda)} .
$$
Here $\eta$ is the Dedekind eta function. Indeed $K=\theta_3^2$, $\theta_2^4=\lambda\theta_3^4$, $\theta_4^4=(1-\lambda)\theta_3^4$, and $\theta_2\theta_3\theta_4=2\eta^3$. These identities use the nome $e^{i\pi\tau}$. Continuation from $x=1/4$ to $\lambda$ along $|x|=1/4$ in the first quadrant is legitimate. The integrals for $K(x)$ and $K(1-x)$ have arguments between $-\pi/4$ and $\pi/4$ there, hence $\Im\tau>0$.

The ring of integers of discriminant $-7$ has class number one and two units. For example, in the lattice generated by $1,\tau$, round the imaginary coordinate and then the real one. The squared distance to a lattice point is at most $7/16+1/4<1$, giving norm-Euclidean division. The only lattice points of norm one are $\pm1$. Apply [the Chowla–Selberg formula, Theorem 5.1 with (3.2)](https://link.springer.com/article/10.1007/s40993-017-0077-7) with conductor one.
The positive reduced residues for the quadratic character are $1,2,4$. As $\Im\tau=\sqrt7/2$, the formula reads $|\eta(\tau)|^2=\Omega$. All infinite product factors in the eta expansion after removing $e^{i\pi\tau/12}$ are positive real, so $\eta(\tau)^{12}=i\Omega^6$. Finally the defining integral gives $|\arg K(\lambda)|\le\frac12\arcsin(1/4)<\pi/6$. This fixes the sixth root and proves (15).

## 9. The two coefficients cannot be evaluated by taking their limits

For the precise $A_N,B_N$ of §5 we have
$$
  \boxed{\displaystyle
   \limsup_{N\to\infty}|A_N|^{1/N}
       =\limsup_{N\to\infty}|B_N|^{1/N}\ \ge\ 64/47 .}              \tag{16}
$$
Thus both sequences are unbounded despite the convergence in (8). We use a specific property of the Mandelbrot map to show this.

### The first weighted moment is infinite

We need
$$
                     \sum_{m\ge1}m U_{2m-1}=\infty.                 \tag{17}
$$
If finite, then $\sum_j j^{3/2}|b_j|^2<\infty$, since $j=dq$ with $d$ dyadic and $b_j\ne0$ implies $d\le(q+3)/2$, so $\sqrt j\le 2q$. In particular $\sum_j|b_j|<\infty$, and Cauchy–Schwarz gives for $0<x<1$
$$
  |\Psi(e^x)-\Psi(1)|\le Cx+C\left(\sum_j
                  j^{-3/2}\min(1,jx)^2\right)^{1/2}\le C' x^{1/4}.
$$
On the positive ray $\Psi(1)=1/4$. Indeed the normalized map is real and increasing on $(1,\infty)$ and takes it onto the positive unbounded component of the real exterior.

This estimate contradicts the real dynamics. Set $c=\Psi(e^x)=1/4+\delta$ and follow $P_0=c$, $P_{j+1}=P_j^2+c$. For $y_j=P_j-1/2$ we get $y_{j+1}=y_j+y_j^2+\delta$. When $\delta$ is small the first nonnegative value is at most $\delta$, since the preceding value is in $[-1/2,0)$. From there reaching $\sqrt\delta$ requires at least $(\sqrt\delta-\delta)/(2\delta)$ further steps, each of size at most $2\delta$ before crossing. At the first crossing index $j$, $P_j$ remains bounded. But
$$
       2^j x=\lim_{\ell\to\infty}2^{-\ell}\log P_{j+\ell}
                \le\log(1+P_j)
$$
by the escape formula and $1+P_{j+1}\le(1+P_j)^2$. Consequently $\delta\gtrsim(\log(1/x))^{-2}$, a contradiction. This proves (17).

### A logarithmic second solution

The last equation of (10) has another solution
$$
                 Y(x)= E(x)\log x+H(x),\qquad H(0)=0,
$$
with $H$ holomorphic on $|x|<1$. Indeed $E$ has positive real part there, and we can take
$$
    H(x)= E(x)\int_0^x \left(\frac{1}{E(v)^2}-1\right)\frac{dv}v .
$$
This gives $E\Theta Y-Y\Theta E=1$ directly. Take any branch near $\lambda$. The reduction in (10) applies with $K$ replaced by $Y-2\Theta Y$, so
$$
            D_N[Y]=A_N(Y-2\Theta Y)(\lambda)+B_N Y(\lambda).
$$
The two equations for $E,Y$ have constant invertible coefficient matrix by the Wronskian. It suffices to see that the Taylor radius of $\sum_N D_N[Y]z^N$ is at most $47/64$. In fact the combination in (8) stays bounded and both $E(\lambda),K(\lambda)$ are nonzero.

Continue from zero along the path
$$
      z=1-(1-\lambda r)^{-3},\qquad
      s=(1-\lambda r)^{-1},\qquad
      t/s=-\lambda r,\qquad 0\le r<1 .
$$
Its modulus increases to $47/64$. Indeed the sign of the derivative of $|z|^2$ for $r>0$ is that of
$\Re((3-3\bar\lambda r+\bar\lambda^2r^2)/(1-\lambda r))$, positive by $|\lambda|=1/4$. The endpoint follows from $|1-\lambda|=1$ and $\Re(1-\lambda)^3=5983/8192$. The cube root stays on the chosen branch.

Along the path $x=\lambda s$ satisfies $|x|\le1/3$. Uniformly for these $x$ we have
$$
         [v^m]Y(x(1+v))=\frac{(-1)^{m-1}}m+O(1/m^2)
                                                    \quad(m\ge1).
$$
Indeed $H(x(1+v))$ and $E(x(1+v))\log x$ are uniformly analytic on $|v|\le3/2$. In the term with $\log(1+v)$ write $E(x(1+v))=1+(1+v)J_x(v)$ with $J_x$ uniformly analytic on the same disk. The coefficients of $(1+v)\log(1+v)$ are $O(1/m^2)$, and convolution with an exponentially decaying sequence preserves the bound.

By (7) the continued sum after multiplication by $1-z$ is therefore
$$
  \begin{aligned}
      Y(x)+\sum_{m\ge1} L_m(-\lambda r)^m [v^m]Y(x(1+v))
       &=-\sum_{m\ge1}\frac{T_m}{16^m m C_m}r^m+O(1).
  \end{aligned}                                                     \tag{18}
$$
Here $C_m\asymp16^m/m^2$ by the central binomial estimate, and $T_m=256^m U_{2m-1}/4$. Thus the coefficient of $r^m$ in the positive sum is comparable to $m U_{2m-1}$ and the total error is bounded by a constant times $1+\sum U_{2m-1}$. These same estimates give locally uniform convergence in complex neighborhoods of the path up to each $r<1$ since $|t/s|<|\lambda|$ there. This justifies continuation from the convergent germ at zero.

By (17) the real part in (18) tends to $-\infty$. This proves the radius bound and (16).

## 10. Removing the divergent contribution

One cancellation involving the same two periods admits a uniform rate. Let $Q_N=P_N^{*\,\prime}$ be the ordinary polynomial derivative of (9). Write
$$
          L=4\log 2-2,\qquad
          g_m=\frac2{2m-1}+4\int_0^1\frac{r^{2m}}{1+r}\,dr.
$$
The numbers $g_m$ are positive and $O(1/m)$. With $C=\lambda^{-1/4}$ from (15),
$$
 \boxed{\begin{aligned}
   \frac{2 B_N}{K(\lambda)}
   &-\big(Q_N(\Theta)E\big)(\lambda)
   -(\log\lambda+\pi C)D_N[E]\\
       &=-L+\sum_{m\ge1}g_m U_{2m-1}+O((N+1)^{-1/3}) .
 \end{aligned}}                                                     \tag{19}
$$
All logarithms at $\lambda$ are principal. Thus there is genuine cancellation among terms growing as in (16). It yields a weighted constant with an $O(1/M)$ tail beyond $m=M$. The unweighted sum has no such conclusion from this estimate.

To obtain the identity, use the second solution
$$
             W(x)=\pi(E(1-x)-K(1-x)).
$$
By (10) one has $2\Theta W=\pi E(1-x)$ and $W$ solves the equation for $E$. Near $x=0$ the [complementary expansions](https://dlmf.nist.gov/19.12#E1) give $W(x)=\log x-L+o(1)$ on the positive axis. Thus $W=Y-L E$ with the branch of §9 continued from that axis. Write
$$
              J=W-E\log x=H-L E .
$$

We have $D_N[W]=\pi(B_N(E(1-\lambda)-K(1-\lambda))-A_N K(1-\lambda))$. By the Legendre relation in §8 and $K(1-\lambda)=C K(\lambda)$, this is
$$
                     2 B_N/K(\lambda)-\pi C D_N[E].
$$
Also $D_N[E\log x]=(\log\lambda)D_N[E]+(Q_N(\Theta)E)(\lambda)$ by the product rule. Subtraction gives the left side of (19) exactly as $D_N[J]$.

Write $e_m^\circ=[x^m]E(x)$ and $d_m=[x^m]H(x)/e_m^\circ$, with $d_0=0$. The equation for $Y$ in §9 gives
$$
    d_m-d_{m-1}=\frac{2(m-1)}{(m-1)^2-1/4}-\frac2m .
$$
Indeed $(1-x)\Theta^2 H+x H/4=-2(1-x)\Theta E$. With $\mathfrak h_m=\sum_{j=1}^m 1/j$ we obtain for $m\ge1$
$$
 d_m=4(\mathfrak h_{2m}-\mathfrak h_m)-2-\frac2{2m-1}=L-g_m .
$$
For the last equality integrate the finite geometric expansion of $1/(1+r)$ to degree $2m-1$ with remainder. Consequently
$$
          J(x)=-L+\int_0^1 (1-E(xr^2))
                            \left(\frac2{r^2}+\frac4{1+r}\right)dr .
$$
This is absolutely convergent throughout the open disk.

Apply (7) to the integral, permitted by local uniform holomorphy and cancellation to order two in $r$ at zero. Since $D_N[1]=1$ we can use (11) for $E(xr^2)$, replacing $\lambda s$ in both $E,H_m$ by $\lambda s r^2$ and multiplying the $m$th summand by $r^{2m}$.
The estimates of §6 are uniform for $0\le r\le1$ after this change and the estimate on the term $E(\lambda sr^2)-1$ gains $r^2$. Hence the error is bounded by
$$
          C(N+1)^{-1/3}\left(1+\sum_m m g_m U_{2m-1}\right).
$$
This proves (19) since $m g_m$ is bounded. Observe the distinction between this cancellation and a second equation for $a$. The logarithmic solution gives precisely the correction that switches from constant weight to $g_m$.

## 11. Which weights can give fast convergence?

For the original sequence in (8) the real error actually has a fixed sign for sufficiently large $N$ and is comparable in size to the upper bound of (13) without its first term. In particular, for some absolute $c>0$,
$$
   \boxed{\displaystyle
     \Re D_N[E]-a\ \asymp\
      \sum_{m\ge1}U_{2m-1}\min(1,m/N^{1/3})
             \ \ge\ \frac{c}{\log^5 N} .}                          \tag{20}
$$
Thus (19) has canceled a contribution that is larger than every inverse power of $N$.

### A bound on the odd-label tail

The logarithmic obstruction for the ordinary radial sum already appears in [MarkedStability (2)](MarkedStability.md). Here we need a tail estimate after grouping all dyadic multiples under their odd labels. We first sharpen the cusp test of §9 to give
$$
                  \Psi(e^x)-1/4\asymp (\log(1/x))^{-2}
                            \qquad(x\downarrow0).
$$
Indeed the lower bound was proved there. For the upper bound, when $c=1/4+\delta$ the increasing sequence $y_j$ takes at most $C/\sqrt\delta$ steps to reach $2$. Inside $[-\sqrt\delta,\sqrt\delta]$ use increments at least $\delta$. On each of the two intervals with $2^k\sqrt\delta\le |y_j|\le2^{k+1}\sqrt\delta$ it uses at most $1+1/(2^k\sqrt\delta)$ steps. Sum for the relevant $k\ge0$. At the crossing $2^j x\ge\log P_j$ by $P_{i+1}\ge P_i^2$, giving the upper bound.

For a large integer $L_0$ use $x=L_0^{-2}$ and $y=x^b$ with a fixed sufficiently large $b>1$. The two-sided estimate gives
$\Psi(e^x)-\Psi(e^y)\gtrsim(\log L_0)^{-2}$. The leading Laurent term and indices up to $L_0$ contribute only $O(x+xL_0)$, by $\sum_j j b_j^2\le1$ and Cauchy–Schwarz. The remaining terms have absolute sum bounded by
$$
 \left(\sum_{j>L_0} e_j\right)^{1/2}
 \left(\sum_{j\ge1} e^{-2jy}/j\right)^{1/2}
                  \lesssim\left(\log L_0 \sum_{j>L_0} e_j\right)^{1/2}.
$$
Consequently $\sum_{j>L_0} e_j\gtrsim(\log L_0)^{-5}$. Every nonzero term with odd label $q\le Q$ has index $j\le Q(Q+3)/2$. Taking $L_0$ at least this large and of order $Q^2$ proves
$$
                 \sum_{q>Q} U_q\gtrsim(\log Q)^{-5}.                 \tag{21}
$$

### The transition function

For $m\ge1$, uniformly in $m$, we claim
$$
  [z^N]\frac{F_m(z)}{1-z}
        =\mathcal A\left(\frac{(1-\lambda)m}{N^{1/3}}\right)
                            +O(N^{-1/3}),                            \tag{22}
$$
where
$$
 \mathcal A(y)=\frac{\sqrt3}{\pi}\int_0^\infty
     \exp\left(-\frac{2}{3\sqrt3} y^{3/2}\cosh v\right)
                     \frac{\cosh(v/3)}{\cosh v}\,dv .
$$
Use the indicated branch near the positive half-line. The integral at zero is one.

For the proof, in the region of §6 one has
$$
                    F_m(z)=e^{-(1-\lambda)m s}+O(|s|).              \tag{23}
$$
It suffices to work at small $|s|$, since $\Re((1-\lambda)s)\ge c|s|$ throughout. For $p=\sin^2 v$ in the integral of §6 the integrand including $t^m$ is
$$
   (1-\lambda p s)^{1/2}
      \exp\left(m(\log(1-s)-\log(1-\lambda p s))\right).
$$
The logarithm difference is $-(1-\lambda p)s+O(|s|^2)$ with real part at most $-c|s|$ for small $|s|$. Subtract the exponential in (23) by integrating its derivative along the segment between the exponents. This bounds the error by
$C(|s|+m|s|^2+m(1-p)|s|)e^{-c m |s|}$.
The average of $1-p$ is $1/(2m+2)$ by the sine integral recurrence. This proves (23). Thus its error term contributes $O(N^{-1/3})$ in (22) by §6.

For the remaining coefficient put $v=N(1-z)$ on the contour of §6 with small arc radius $1/N$. This gives, for $y=(1-\lambda)m/N^{1/3}$, the integral
$$
           \frac1{2\pi i}\int_{\mathcal H} e^{v-yv^{1/3}}
                              \frac{dv}{v}                            \tag{24}
$$
up to $O(1/N)$, where $\mathcal H$ starts at infinity with argument $-(\pi/2+\epsilon/2)$, circles zero at distance one through the positive axis, then returns to infinity at argument $\pi/2+\epsilon/2$.
Indeed $|e^{-y v^{1/3}}|\le1$ along this contour. For $|v|\le N^{1/3}$ the factor $(1-v/N)^{-N-1}$ differs from $e^v$ by $O(e^{\Re v}(|v|+|v|^2)/N)$. The rest of the original integration and the extended rays cost $O(e^{-c N^{1/3}})$ by the bounds in §6.

To evaluate (24), differentiate in $y$ and substitute $w=(3v)^{1/3}$. The result is $-3^{2/3}\mathrm{Ai}(y/3^{1/3})$ by the [Airy integral](https://dlmf.nist.gov/9.5#E4). The rays after substitution can be rotated to arguments $\pm\pi/3$ inside the sectors of cubic exponential decay. By [the Airy and Bessel identity](https://dlmf.nist.gov/9.6#E2) and [the integral for the modified Bessel function](https://dlmf.nist.gov/10.32#E9), this derivative equals
$$
    -\frac{\sqrt y}{\pi}\int_0^\infty
       \exp\left(-\frac{2}{3\sqrt3}y^{3/2}\cosh v\right)
                          \cosh(v/3)\,dv .
$$
It is the derivative of $\mathcal A$. Both (24) and $\mathcal A$ tend to zero along the positive ray by domination. At $y=0$ the integral (24) is one by closing on the left. Analytic continuation gives the equality also on the required ray, whose argument has modulus less than $\pi/6$. This proves (22).

Finally
$$
            1-\Re\mathcal A((1-\lambda)x)\asymp\min(x,1)
                                      \qquad(x>0).
$$
Near zero use $\mathcal A'(0)=-3^{2/3}\mathrm{Ai}(0)<0$ and $\Re(1-\lambda)>0$. Away from zero the exponential inside the defining integral is strictly less than one in modulus and tends to zero, since $\Re((1-\lambda)^{3/2})>0$.
Substitute (22) into (11). The total error $O(N^{-1/3})$ is smaller than the lower bound (21) from $2m-1>2N^{1/3}$. This proves (20).

A stronger distinction holds for bounded fixed nonnegative reweightings of the masses. Replace $U_q$ by $w_q U_q$ throughout (7)–(13), with the corresponding target $a_w=1-\sum_q w_q U_q$. If $\liminf w_q>0$, the same lower bound holds by the same proof. If $w_q\le C q^{-\gamma}$ for some $0<\gamma\le1$, the upper error is $O(N^{-\gamma/3})$ directly by (13). Thus simply switching to faster positive weights of this type changes the information requested from the large labels.

## 12. Removing one period by a high-degree correction

The exponential growth in (16) depends on the specified polynomials (9). We now eliminate $E(\lambda)$ exactly at each step, preserving convergence in (8) and the coefficient comparison at two. This gives one convergent sequence over $\mathbb F$ and its exact valuation in the chosen embedding at two.

For $j\ge0$ define $a_j,b_j^\dagger$ by the reduction
$$
       x^j E^{(j)}(x)\big|_{x=\lambda}
                   =a_j K(\lambda)+b_j^\dagger E(\lambda).
$$
There is no connection between the symbol $a_j$ here and component areas. Both coefficient lists $w_j$ satisfy
$$
 w_{j+2}=
     -\frac{(j+1)-(2j+1)\lambda}{1-\lambda} w_{j+1}
     +\frac{\lambda(j^2-1/4)}{1-\lambda}w_j.                           \tag{25}
$$
Indeed differentiate $x(1-x)E''+(1-x)E'+E/4=0$ exactly $j$ times. Initially $(a_0,b_0^\dagger)=(0,1)$ and $(a_1,b_1^\dagger)=(-1/2,1/2)$.

Take $J=3N+1$ and put
$$
  \begin{aligned}
   \widetilde P_N(x)&=P_N^*(x)-\frac{B_N}{b_J^\dagger}
                                      (x)_{\underline J},\\
   R_N^*&=A_N-\frac{a_J}{b_J^\dagger}B_N.
  \end{aligned}
$$
Then $\widetilde P_N$ has the same values as $P_N^*$ at every integer from zero through $3N$. By definition
$$
       \big(\widetilde P_N(\Theta)E\big)(\lambda)=R_N^* K(\lambda).
$$
We claim
$$
 \boxed{\begin{aligned}
  a&=K(\lambda)\lim_{N\to\infty}R_N^*,\qquad
     R_N^* K(\lambda)-D_N[E]=O((N+1)9^{-N}),\\
   v(R_N^*)&=3-N-v((N-1)!)\quad (N\ge4).
 \end{aligned}}                                                     \tag{26}
$$
In particular (20) retains its order of magnitude after the correction.

### Ordinary absolute value

We first have $|B_N|=O(3^N)$. For this use the second solution in §9 on $|z|\le1/3$. Here
$$
       |t/s|\le(1-|z|)^{-1/3}-1<1/4,\qquad |\lambda s|<1/3 .
$$
The first inequality uses positivity of the binomial series of $(1-z)^{-1/3}$. As in the proof of (18), the generating function for $D_N[Y]$ is analytic there. Cauchy estimates and the constant inverse matrix from §9 give the bound for $B_N$.

Apply the two solutions to the falling factorial of index $J$. Put $k_Y=Y-2\Theta Y$. The determinant of the rows $(K,E)$ and $(k_Y,Y)$ is $2$ by the Wronskian. Using the uniform logarithmic coefficient estimate of §9 at $x=\lambda$, and a Cauchy estimate on $E(\lambda(1+v))$ at $|v|=2$, gives
$$
 \begin{aligned}
 \frac{b_J^\dagger}{J!}
  &=\frac12[v^J]\left(K(\lambda)Y(\lambda(1+v))
                   -k_Y(\lambda)E(\lambda(1+v))\right)\\
  &=\frac{K(\lambda)}2\frac{(-1)^{J-1}}{J}+O(J^{-2}).
 \end{aligned}
$$
The power series coefficients of $E$ have absolute value at most one. Hence even the absolute error of the polynomial in the weighted sum is bounded by
$$
 \begin{aligned}
 \sum_{n\ge0} |e_n^\circ\lambda^n|\,
                 |\widetilde P_N(n)-P_N^*(n)|
 &\le \left|\frac{B_N}{b_J^\dagger}\right|
          J!\frac{(1/4)^J}{(1-1/4)^{J+1}} \\
 &\lesssim J\,3^{N-J}.
 \end{aligned}
$$
This proves the archimedean assertions of (26).

### Exact valuation

In the chosen embedding at two the first multiplier on the right of (25) is a unit since $v(\lambda)=-4$, and the second has valuation $-2$. Thus $2^j w_j$ is integral at two and its residues modulo two repeat with step two. In particular
$$
      v(b_j^\dagger)=-j,\qquad
             a_j/b_j^\dagger\equiv j\pmod 2.                         \tag{27}
$$
This also shows that the correction is always defined.

For the full data, a small term from the even indices controls all forward differences:
$$
                      v((\Delta^j L)_0)=3+v(j)\quad(j\ge1).          \tag{28}
$$
Indeed $u\equiv1\bmod 8$ by its quadratic equation. Consequently $L^\circ\in1+16x\mathbb Z_2\langle x\rangle$ by (2) and the binomial expansion, and the $j$th difference at zero of this part has valuation at least $4+v(j!)$. The remaining sequence is zero at zero and equals $u^{2n}Z_n/C_n$ at positive $n$. At $n=1$ it equals $8u^2$, since $T_1=9$, $C_1=R(1)=1$.
For $n\ge2$ its valuation is at least $2n+1-\kappa_n\ge 4+v(n)$ by the bound on $\kappa_n$ in §2. Thus in the difference only the $n=1$ term contributes at valuation $3+v(j)$, using $v(\binom jn)\ge v(j)-v(n)$. This proves (28).

By (9), the $j$th term for $B_N$ has valuation at least
$$
                 3-j-v((j-1)!)\qquad (1\le j\le N)
$$
since all coefficients of $t$ are integral at two. Equality holds for $j=N$ because $[z^N]t^N=3^{-N}$ is a unit. The lower bounds decrease strictly and are negative at $j=N$ for $N\ge4$. Thus for $N\ge4$ the last term determines $v(B_N)$, and
$$
 v(B_N)=3-N-v((N-1)!),\qquad A_N/B_N\equiv N\pmod 2
$$
by (27). The parity of $J=3N+1$ is opposite to that of $N$. Applying (27) again proves the second assertion of (26). For $N\ge4$ the correction itself has all coefficients divisible at two by $2^{3-N-v((N-1)!)+J}$, hence by $2^{N+4}$. This preserves the comparison of §7 for the full data.

### One real prefactor

Setting $b=\sqrt\lambda=(3+\sqrt{-7})/8$, we have $1-\lambda=-16\lambda^2$, so (15) gives $K(\lambda)=e^{i\pi/4}\Omega/b$ with the indicated branch. In particular
$$
    \boxed{\displaystyle
       |M|=\pi\sqrt2\,\Omega\lim_{N\to\infty}
                   \Re\left(R_N^*/b\right).}                          \tag{29}
$$
Every real part in this formula is rational. Section 14 computes the power of two in its reduced denominator along two subsequences.

The slow error persists even after taking this real part. Indeed $\delta=|\arg(1-\lambda)|<\pi/6$. For $w=x+iy$ with $x>0$ and $|y|\le x\tan(3\delta/2)$ one has
$$
   |\Im(1-e^{-w})|\le e^{-x}|y|
               \le\tan(3\delta/2)\Re(1-e^{-w}).
$$
The multiplier is less than one. Apply this inside the probability integral (22). The sum of the real and imaginary parts of the main error is therefore comparable to its real part. The errors in (22) and (26) are negligible by (21). Thus the rational sequence in (29) approaches its limit from above for all sufficiently large $N$, with error bounded below by a positive constant times $(\log N)^{-5}$.

The position of the constants in (29) is significant for interpreting the result. The one fixed Gamma expression can be separated from the growing calculation. The remaining rational limit depends on the full Laplace data. Its existence and the exact valuation in (26) have not given an independent finite value for it. In particular the argument cannot establish algebraicity of that limit, or exclude a closed form for the area.

## 13. What would have to distinguish the quadratic data?

For comparison, one can keep all the following information in a test of the coefficient identities and still change the sum.

* Retain all even Laurent coefficients, any prescribed finite initial segment and the congruences (1), (4), (27), (28) and (26) for the valuation in the quadratic field.
* Retain the entire integral series $T$ modulo $2^k$ for any one prescribed $k$. One can even keep the primitive of §3 to this precision.
* At any prescribed finite list of algebraic points of the unit circle, require the correction to the Laurent series to vanish through any given order. In particular this can include both real tips and any finite list of rational angles. The correction is analytic on an open annulus containing the unit circle.

Here the comparison uses Laurent data. We make no assertion that the changed series is univalent or realizes another dynamical set. Its failure of the quadratic recurrence is explicit.

Use $y=1/w$. Directly from §1,
$$
 b_{2n-1}=(-1)^{n+1}2^{1-4n}\operatorname{Cat}_{n-1} R(n).
$$
Set $f_n=(-1)^{n+1}2^{1-4n}\operatorname{Cat}_{n-1}$. Then for $N\ge1$ and $|y|<2$,
$$
   G_N(y)=\sum_{n\ge1} f_n\binom nN y^{2n-1}
      =\frac1y\binom{1/2}N (y^2/4)^N(1+y^2/4)^{1/2-N} .
$$
Indeed extract the coefficient of $z^N$ in $(\sqrt{1+y^2(1+z)/4}-1)/y$. In particular
$$
       G_{N+j}(y)=G_N(y)\,\frac{\binom{1/2}{N+j}}{\binom{1/2}N}
                         \left(\frac{y^2}{4+y^2}\right)^j .
$$

Choose a nonzero integer polynomial $P$ vanishing at the specified images $y^2/(4+y^2)$ to the required multiplicities, using the minimal polynomials. Write $h=\deg P$. There exist integers $c_{N,j}$ of size $O_P((1+N)^h)$ for $0\le j\le h$ such that $\sum c_{N,j}G_{N+j}$ is a nonzero multiple of $P(y^2/(4+y^2))G_N(y)$. Indeed the ratio of binomials has reciprocal $\prod_{i=1}^j 2(N+i)/(3-2N-2i)$. Multiply the coefficients of $P$ by these reciprocals and clear their common denominator using the full product of the $h$ odd denominators.

For $k\ge4$ define the perturbation of the ratio in (2) by
$$
        D(x)=2^{k+v((N+h)!)}
                    \sum_{j=0}^h c_{N,j}\binom{x}{N+j}.
$$
It takes integer values at positive integers, belongs to $2^k x\mathbb Z_2[x]$ and vanishes at all integers from zero to $N-1$. Replace $R$ by $R+D$ or $R-D$ with the same even terms $Z_n$. The change in the Laurent map is exactly the corresponding multiple of $\sum c_{N,j}G_{N+j}$. All new coefficients remain dyadic. The changes to $T_n$ are integral since they are dyadic and divisible at two by $2^{k+v(n)}$. The proofs of (1), (4), (26)–(28) for the valuations still apply. The perturbation preserves $R(1)$ for $N>1$, and every large-label estimate using the cusp still holds if $y=1$ is included.

This can be an arbitrarily small change in the area norm for fixed $P,k$. In fact
$$
       \left(\sum_{n\ge1} C_n\rho^n |D(n)|^2\right)^{1/2}
          \lesssim_{P,k} (1+N)^h (2/3)^N .
$$
Use $\sqrt{C_n\rho^n}\le4^{-n}$, $2^{v((N+h)!)}\le2^{N+h}$ and the sum $\sum_n4^{-n}\binom n{N+j}=(4/3)3^{-N-j}$. The average of the two changed totals $T(\rho)$ exceeds the original by the strictly positive sum inside the norm. Thus at least one changes the total, with both still in $(0,1/4)$ when $N$ is sufficiently large. At the first index where $D(n)\ne0$ the prescribed coefficient $[t^{2n}]Q_j^{(2n-1)/2^j}$ for large $j$ is no longer the correct one. This is where these controls fail the actual recurrence.

Consequently an evaluation from (29) must exploit more of the recurrence or another property of the true area. Fixed binary precision, arbitrarily many but finitely many coefficients and these finite local tests do not suffice.


## 14. The denominator after taking the real part

The valuation in (26) is at only one of the two primes above two. For the projected rational number $r_N=\Re(R_N^*/b)$ in (29) we find instead
$$
 \boxed{\begin{aligned}
     v(r_N)&=4-8N              &&(N=2^k,\ k\ge3),\\
     v(r_N)&=k+3-8N            &&(N=2^k-1,\ k\ge5).
 \end{aligned}}                                                     \tag{30}
$$
On the second sequence the sample values in §7 converge at two, while the reduced denominator of $r_N$ has binary part exactly $2^{8N-k-3}$. No formula for its odd part is asserted. Both statements in (30) are unchanged by the controls of §13.

### A formal transition at the opposite prime

For the remainder of the proof through the last-row calculation, take the **opposite** embedding of $\mathbb F$ into $\mathbb Q_2$. Now $v(u)=-2$, $v(b)=0$, $x=\lambda=b^2$ is a unit and $v(1-x)=4$ by $1-x=-16x^2$. Write
$$
   z=(1-x)/16=-x^2\equiv-1\pmod{16},\qquad
   \xi=(x-1)/x,\quad v(\xi)=4.
$$
First work formally in $z$ with $x=1-16z$. The differential system (10) in the coordinates $(E,2K)$ is
$$
       \frac{d}{dz}\binom{E}{2K}
        =\begin{pmatrix}
            -8/x&4/x\\ -1/(xz)&8/x
          \end{pmatrix}\binom{E}{2K}.
$$
We need the first row of the transition from $z$ to $z'=z(1+t)$. Its coefficients of $t^j$ are $(\beta_j,\alpha_j/2)$ where
$$
             \beta_j=\xi^j b_j^\dagger/j!,\qquad
             \alpha_j=\xi^j a_j/j!.
$$
This follows from $1-16z'=x(1+\xi t)$ and the initial conventions.

Use formal series
$$
 \begin{aligned}
 D(z)&=K(16z)=\sum_{n\ge0}\binom{2n}n^2 z^n,\\
 C(z)&=(K(16z)-E(16z))/2
       =\sum_{n\ge1}\frac{n}{2n-1}\binom{2n}n^2 z^n.
 \end{aligned}
$$
These are integral at two, $D\in1+4z\mathbb Z_2[[z]]$, $C\in4z\mathbb Z_2[[z]]$. The vector $(C,D)$ is a solution by direct substitution. With $g'=-1/(xz D^2)$ a fundamental matrix of determinant one is
$$
    \begin{pmatrix}1/D&C\\0&D\end{pmatrix}
    \begin{pmatrix}1&0\\g&1\end{pmatrix}.
$$
Write $\ell=g(z')-g(z)$, meaning the following formal series, without using any logarithm of $z$.
$$
 \ell=-\log(1+t)-\sum_{n\ge1}\frac{h_n}{n}z^n((1+t)^n-1),
 \qquad \sum_{n\ge1}h_n z^n=\frac1{(1-16z)D(z)^2}-1.
$$
Direct multiplication gives
$$
 \boxed{\begin{aligned}
     \sum \beta_j t^j&=D(z)/D(z')+D(z) C(z')\ell,\\
            \alpha_j+2C(z)\beta_j/D(z)&=2c_j/D(z),\qquad
                        c_j=[t^j]C(z').
 \end{aligned}}                                                      \tag{31}
$$

An important distinction is that $C,D$ need not converge at the unit $z$ of interest. We work with the coefficient valuation on $\mathbb Z_2[[z]]$, extended by powers of two in the denominator. The expressions $\alpha_j,\beta_j$ are rational functions of $z$ from (25), with denominators dividing a power of $2(1-16z)$ since the scaling $\xi^j$ cancels the possible poles at $1-x=0$. Their series in $z$ therefore converge at every $2$-adic unit. Uniform coefficient valuation bounds on them transfer to the unit, and finite polynomial reductions modulo the next power prove exact valuations if nonzero there. We use these observations only on $\alpha_j,\beta_j$ or their cross-products, with all intermediate identities formal.

### Valuation bounds

Write $\nu$ for the infimum of the valuations of the coefficients in $z$, and $s(n)$ for binary digit sum. Let $d_j=[t^j]D(z')$ and $\ell_j=[t^j]\ell$. For $j\ge1$,
$$
 \nu\!\left(\ell_j-\frac{(-1)^j}{j}\right)\ge3-v(j),\quad
 \nu(d_j)\ge s(j)+1,\qquad
 \nu([t^j]D(z')^{-1})\ge s(j)+1.                                    \tag{32}
$$
Indeed $h_n$ is divisible by eight and $n^{-1}\binom n j=j^{-1}\binom{n-1}{j-1}$. For $n\ge j$ the valuation of $[z^n]d_j$ is $s(n)+s(j)+s(n-j)$ by the factorial formula. The inverse bound follows by expanding in positive powers of $t$ and using $s(a)+s(b)\ge s(a+b)$.

For $n\ge\max(j,1)$,
$$
        v([z^n]c_j)=s(n)+v(n)+s(j)+s(n-j).                            \tag{33}
$$
In particular $\nu(c_0)=\nu(c_1)=2$, $\nu(c_2)=3$, and for $j\ge2$,
$$
 \nu(c_j)\ge s(j)+\min(s(j)+v(j),3).
$$
In fact the $n=j$ contribution is explicit. For $n>j\ge2$ use $s(n)+v(n)\ge2$. Thus $\nu(c_j)\ge s(j)+1$ for all $j$ and $\nu(c_j)\ge4$ for $j\ge3$. From (31) we get for $j\ge1$,
$$
     \nu(\beta_j)\ge2-\lfloor\log_2 j\rfloor.
$$
Another useful bound for $H=2^k$, $0\le j\le H-1$ is
$$
                   \nu(\beta_j)\ge1-s(H-1-j).                         \tag{34}
$$
For $j=0$ this holds for $k\ge1$. For a term $c_{j-l}\ell_l$ with $1\le l\le j$ set $r=v(l)$. The last $r$ bits of $j-l$ have at least $r-s(H-1-j)$ ones because they are the complements of the last $r$ bits of $H-1-j$. Apply (32)–(33). This proves (34).

### The last two rows

Define $\delta_j=\alpha_j-(\alpha_J/\beta_J)\beta_j$ in the rest of §14. To avoid evaluating divergent series we use
$$
           \alpha_j\beta_J-\alpha_J\beta_j
                    =2(c_j\beta_J-c_J\beta_j)/D(z)                   \tag{35}
$$
before division. All quoted exact values of $\beta_J$ and $\delta_j$ are at the unit $z\equiv-1\bmod16$.

#### $N=H=2^k$, $k\ge3$

Here $J=3H+1$. One has
$$
 \begin{aligned}
   v(\beta_N)=v(\beta_J)&=2-k,\\
   \nu(c_N)=4,\quad \nu(c_J)&\ge6,\qquad
          v(\delta_N)=5,\quad v(\delta_j)\ge3\quad (0\le j<N).
 \end{aligned}                                                       \tag{36}
$$
At $N$, the lowest term in $C(z')\ell$ is $c_0\ell_H$, with leading monomial from $4z$ in $c_0$. At $J$, the term $c_1\ell_{3H}$ has the indicated valuation. The only other $l$ of valuation at least $k$ are $H$ and $2H$, and the corresponding subscripts $J-l$ are at least three, hence $\nu(c_{J-l})\ge4$. All other terms have strictly larger valuation by (32)–(33). Again $c_1$ begins modulo eight with $4z$. These prove the two exact values of $\beta$.

For $c_H$ the unique coefficient of valuation four is at $n=H+1$. Indeed the case $n=H$ costs $k+2>4$. For $n>H$ equality requires $s(n)+v(n)=2$ and $n-H$ a power of two. For $n>H\ge8$ this forces $n$ odd, $n-H=1$. For $c_J$ one has $s(J)=3$ and $s(J)+v(J)=3$, giving its bound. Now use (35) and the bounds on the $\beta_j$ to obtain (36).

#### $N=H-1$, $k\ge5$

Now $J=3H-2$. The needed bounds are
$$
 \begin{aligned}
       v(\beta_N)&=1,\qquad v(\beta_J)=2,\\
       \nu(c_N)&=k+3,\qquad \nu(c_J)\ge k+5,\\
       v(\delta_N)&=k+4,\qquad v(\delta_j)\ge k+2-s(N-j)
                                      \quad(0\le j<N).
 \end{aligned}                                                       \tag{37}
$$

First consider $\beta_N$. With $l\ge1$, $r=v(l)$, the last $r$ bits of $m=N-l$ are ones. For $m\ge2$, $\nu(c_m)\ge s(m)+2$ ensures $\nu(c_m\ell_l)\ge2$. For $m=0$ we have $l$ odd, giving another bound of two. The unique term with valuation one is $c_1\ell_{H-2}$, with a nonzero leading monomial at $z$ odd.

For $c_N$, $s(N)=k$. By (33) the unique coefficient at valuation $k+3$ is $n=H+1$, since $n=N$ gives $2k>k+3$ and the equality condition when $n>N$ requires $n$ odd with $s(n)=2$ and $n-N$ a power of two. Then $n=2^j+1$ with $j\ge k$, and $n-N=2^j-H+2$ forces $j=k$.

For $c_J$, $s(J)=k$. At $n=J$ the bound holds. For $n>J$ we show $s(n)+v(n)+s(n-J)\ge5$. A putative value below five with $s(n)+v(n)=2$ requires $n=2^j+1$, $j\ge k+2$, but $n-J=2^j-3H+3$ has at least three ones. For $s(n)+v(n)=3$, the difference must be a power of two. If $n$ is odd it would equal $J+1$, which has too many ones. If it is even the only remaining possibility is $n=2^j+2$, again $j\ge k+2$, for which $2^j-3H+4$ is not a power of two. This proves the bound.

It remains to check $\beta_J$ more carefully because two contributions tie at valuation one. In the convolution $c_m\ell_l$ with $m=J-l$ the only surviving terms modulo eight at the chosen unit are $m=0,1,2,6$.

Here are the details of this last assertion.

1. For odd $m\ge3$, $l$ is odd, so (33) suffices. For even $m\ge4$ put $r=v(l)$. If $1\le r\le k$, the last $r$ bits of $m$ agree with $-2$ modulo $2^r$. For $s(m)\ge r$, $\nu(c_m)\ge s(m)+3$ suffices. The only remaining possibility is $m=2^r-2$ with $r\ge3$. When $r=k$ this instead has $v(l)=k+1$. The exceptional case $r=k+1$ is forced by $l=2H$, $m=H-2$.
2. For $p\ge3$ and $m=2^p-2$, the coefficient of $c_m$ at $n=m$ has valuation $2p-1$. At $n>m$ one has $s(n)+v(n)+s(n-m)\ge4$, with equality only for $n=2^p+1,2^p+2$ and, when $p=3$, also $n=7$. Indeed if $s(n)+v(n)=2$ then $n=2^j+1$, $j\ge p$, and $n-m=2^j-2^p+3$ has exactly two ones only at $j=p$. If $s(n)+v(n)=3$, a power-of-two difference forces $n=2^p+2$ or $n=m+1$ in the odd case. The latter only works for $p=3$, where $n=7$ is an additional equality case irrelevant to the required modulo calculation. Therefore for $p\ge4$, $\nu(c_m)\ge p+3$. For $p=3$ the coefficient at $n=m=6$ is the unique term of valuation five. For $p=k\ge5$ the two possible coefficients of valuation $k+3$ have monomials $z^{H+1}$ and $z^{H+2}$. Their sum vanishes modulo $2^{k+4}$ when reduced at the odd unit. In the formal reduction of $\beta_J$ this last fact is used only after reduction to a finite polynomial.
3. In the four terms $m=0,1,2,6$, replace $\ell_l$ by $(-1)^l/l$ by (32), as the error has valuation at least four after multiplication. The $D(z)$ factor may be replaced by one since it is one modulo four. Directly from (33) one has
$$
 \begin{aligned}
    c_0&\equiv4z+8z^2\pmod{16}, &c_1&\equiv4z\pmod8,\\
    c_2&\equiv24z^2+16z^3\pmod{32}, &c_6&\equiv32z^6\pmod{64}.
 \end{aligned}
$$
For $c_2$, the only $n>2$ for which $s(n)+v(n)+s(n-2)\le3$ is $3$. Evaluating the finite reductions at $z\equiv-1\bmod16$, the four contributions modulo eight are respectively $-2,4,-2,4$. The term $D(z)/D(z')$ has valuation at least $k+1$ at this index by (32). Hence $\beta_J\equiv4\bmod8$, as required.

Now $c_N\beta_J$ in (35) has valuation $k+5$ and the opposite term has valuation at least $k+6$. The leading coefficient is nonzero upon reduction at the odd unit. Dividing by $\beta_J$ gives $v(\delta_N)=k+4$. For $j<N$ use $s(j)=k-s(N-j)$ in (33) and apply (34) and (35) to obtain the last assertion of (37).

### From the last rows to the rational denominator

In the opposite embedding $v(L_j)=-4j$ by (1) and $v(u)=-2$. Thus $(\Delta^j L)_0$ has valuation $-4j$ for every $j\ge0$ since the last term is uniquely minimal. Write
$$
         \sigma_{N,j}=[z^N]\frac{(1-(1-z)^{1/3})^j}{1-z}.
$$
These coefficients are integral at two and $\sigma_{N,N}=3^{-N}$ is a unit. By the binomial representation (9) and (31),
$$
            R_N^*=\sum_{j=0}^N (\Delta^j L)_0\,
                            \sigma_{N,j}\xi^{-j}\delta_j .
$$
Each summand has valuation at least $-8j+v(\delta_j)$, with equality at $j=N$. The estimates (36) give a unique minimum $5-8N$ for $N=2^k$, $k\ge3$. For $N=2^k-1$, $k\ge5$ the minimum is $k+4-8N$ by (37), since $8r-2-s(r)>0$ for every $r=N-j\ge1$.

In the opposite embedding $b$ is a unit, so division by $b$ leaves these values unchanged. In the original embedding $v(b)=-2$ and $v(R_N^*/b)=5-N-v((N-1)!)$ by (26), strictly greater on both indicated subsequences. Taking the sum of the two conjugates and dividing by two gives exactly (30). In particular the real part cannot be analyzed by taking half the trace at only the original dominant prime of (26).

The arithmetic inputs from the Laurent coefficients in this proof are the divisibility identities (1), (28) and the initial normalizations. Thus all conclusions persist under the perturbations in §13. The one-period expression remains an infinite calculation even if those extra denominator data are imposed.

### A growing number of low digits

At $N=2^k$, $k\ge3$, one can go further. In the opposite embedding with $x=\lambda$,
$$
      \boxed{\displaystyle
       2^{8N-4}r_N\equiv \frac{\delta_N}{32b}
                     \pmod{2^{k+2}}.}                                \tag{38}
$$
The right side is a unit depending only on the elliptic equation, the two row indices and the chosen algebraic point. It is **independent of the Laurent data**. The only assumptions on that data used below are (1), (2) and the valuation from (26). This holds simultaneously at all $k$ for any one of the controls constructed in §13 above.

To prove this, use (33), (34) and (35) for $j=N-r$, $1\le r\le N$. Here $s(j)=k-s(r-1)$, $\nu(c_J)\ge6$, $v(\beta_J)=2-k$. These imply
$$
                    v(\delta_j)\ge k+2-s(r-1).
$$
After multiplication by $2^{8N-5}/b$ all earlier summands of the opposite embedding in the sum for $R_N^*$ have valuation at least $k+8r-3-s(r-1)\ge k+5$. The other embedding also vanishes at this precision.

Put $F_0=1$ and $F_m=T_m/C_m$ for $m\ge1$. All $F_m$ are units. By (2) one has $F_N\equiv1\bmod 2^{k+4}$, since $R(N)\equiv1\bmod2^{k+3}$ and $v(C_N)=0$. Hence
$$
 u^{-2N}(\Delta^N L)_0
       =\sum_{l=0}^N(-1)^l\binom Nl u^{-2l}F_{N-l}
                      \equiv 1\pmod{2^{k+4}},
$$
using $v\binom Nl=k-v(l)$ for $1\le l\le N$ and $v(u^{-2l})=4l$. Since $\xi=16x$ and $u^2=1/(16x)$, the surviving summand gives
$$
       2^{8N-4}r_N\equiv
         \frac{\delta_N}{32b}\left(\frac1{3x^2}\right)^N
                   \pmod {2^{k+4}}.
$$
Every odd $2$-adic unit raised to $2^k$ equals one modulo $2^{k+2}$, proving (38). In particular even this growing list of digits, taken across the entire subsequence, still allows multiple different real totals. The calculation supplies no finite evaluation of (29).
