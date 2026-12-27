# How many degrees does it take to select the area cycle?

Informal mathematics, December 27, 2026. Put $P=P_n=f_c^n(0)$, $D=2^{n-1}$, $n\ge2$, and
$$
 r\ge2,\qquad \rho=r^{1/D},\qquad t=\log\rho,\qquad L=\log(1/t).
$$
We take $n\to\infty$ with $t\to0$. Write $u=r e^{i\theta}$ and let $x_j$ be the $D$ inverse images of $u$ under $P$, in any common order for the rows and columns below. A polynomial $S(x,y)$ has error
$$
 \delta(S)=\sup_\theta \| S_\theta-I_D\|_{\rm op},
 \qquad S_\theta=(S(x_i,\bar x_j))_{i,j}.
$$
The aim is to extract the real oval $y=\bar x$ among all the pairings on $P(x)P(y)=r^2$ by polynomially weighted traces. We measure selection uniformly, so that the filter can work for a range of differentials. At any **one** angle exact selection is possible by interpolation of degree $D-1$ in each variable.

* Across all angles, if the degree in either one variable is at most $D+s-1$, $s\ge0$, then
$$
    s\,t\longrightarrow0
       \quad\Longrightarrow\quad
     \inf_S\delta(S)\ \longrightarrow\ 1 .                        \tag{1}
$$
  The zero polynomial has error one. This lower bound even allows complex coefficients depending on $n,r$. At any fixed radius $r\ge2$, $s=o(D)$ already implies that this infimum tends to one.
* Conversely, if we are free to choose $r$, **any** sequence of integers $s\to\infty$ suffices for $\delta\to0$, with rational coefficients. At fixed $r=2$ a larger block works too.
* The successful block trace has a short exact evaluation in terms of a Laurent prefix. It does not remove the infinite sum. These conclusions concern uniform selection, leaving open special cancellations for the single area differential.

## 1. Which integral is being approximated?

The roots of $P$ are simple and all critical values have modulus strictly less than two. For the latter see [Spirals](Spirals.md) for the weak inequality. Equality would give a product of a critical value and its conjugate equal to $4$, impossible by the negative dyadic valuations there. There is a univalent exterior inverse $\chi$ on a neighborhood of $|w|\ge 2^{1/D}$ satisfying $P(\chi(w))=w^D$, $\chi(w)\sim w$. Indeed the preimage of the outer annulus is one unramified covering of degree $D$ by the monodromy at infinity. Use
$$
 x_j=\chi(w_j),\qquad w_j=\rho\exp(i(\theta+2\pi j)/D),\quad 0\le j<D.
$$
Set $v_j=u/P'(x_j)=w_j\chi'(w_j)/D$ and let brackets mean normalized angular average. For a matrix weight $A$ define
$$
 I(A)=\langle v^{\mathsf T} A\,\bar x\rangle,\qquad
 I(I_D)=\frac{|\{c: |P(c)|\le r\}|}{\pi}=:a_n(r)
         \longrightarrow a=\frac{|M|}{\pi}.
$$
The equality follows from Green's formula since $dx_j/d\theta=i v_j$ and all sheets together go once around the sublevel. Convergence follows from $D^{-1}\log^+|P|\to G$ pointwise, $M$ in every sublevel and a common disk bound. For $|c|\ge4$, $|P_n(c)|\ge 2(|c|/2)^D$ by induction. The integral $I(S_\theta)$ adds the integrals of $S(x,y)y\,dx/(2\pi i)$ over all paired lifts of the circle. By Cauchy–Schwarz,
$$
 |I(S_\theta)-a_n(r)|\le \delta(S)\sqrt{E H},\qquad
 E=D\langle\|v\|^2\rangle,\qquad H=D^{-1}\langle\|x\|^2\rangle=O(1).
                                                               \tag{2}
$$

Write
$$
 \Psi(w)=w-\tfrac12+\sum_{j\ge1}b_j w^{-j},\qquad
 \chi(w)=w+c_0+\sum_{j\ge1}c_{-j}w^{-j},\qquad c_1=1.
$$
Both expansions are real. By $P(\Psi(w))=w^D+O(w^{1-D})$ at infinity (see [Linear](Linear.md)), $\chi-\Psi=O(w^{2-2D})$. In particular $c_{-j}=b_j$ through $j=2D-3$. Thus
$$
 E=\rho^2+\sum_{j\ge1} j^2 |c_{-j}|^2\rho^{-2j}\longrightarrow\infty.
$$
Indeed $\sum j^2 b_j^2=\infty$. Otherwise the exterior layer area divided by $\pi$,
$e^{2t}-1+\sum j b_j^2(1-e^{-2jt})$, would be $O(t)$, contradicting the [real cusp lower bound](MarkedStability.md#a-real-cusp-supplies-a-lower-bound).

When both degrees are below $D$ there is a quick proof of (1). Put $C=D r^2[x^{D-1}y^{D-1}]S$. One has
$$
               I(S_\theta)=C,\qquad Dv^{\mathsf T}S_\theta\bar v=C
                         \quad\text{pointwise in the second identity}.
$$
In fact $\sum_j v_j x_j^k=u\,{\bf1}_{k=D-1}$ for $0\le k<D$ by Lagrange interpolation. Moreover $\sum_j x_j^{l+1}$ is independent of $u$ for $0\le l<D-1$, and is a constant plus $D u$ at $l=D-1$ by Newton's identities. Hence $|C-E|\le\delta(S)E$. Combining with (2) gives
$$
    \delta(S)\ge\frac{E-a_n(r)}{E+\sqrt{E H}}\longrightarrow 1 .
$$

## 2. A frequency constraint at every degree

Let $s\ge0$ be any integer. For any polynomial $H$ put
$$
       H(\chi(w))=\sum_{l\le\deg H} h_l w^l.
$$
For every $S$ of degree at most $D+s-1$ in its **second** variable, with no degree constraint in the first,
$$
 \boxed{\displaystyle
 \delta(S)^2\sum_l l^2 |h_l|^2\rho^{2l}
           \ge\sum_{j\ge s}j^2 |h_{-j}|^2\rho^{-2j}.}             \tag{3}
$$
A symmetric restriction holds in the first variable by taking adjoints.

Indeed put $p_i=v_i H'(x_i)$. The $j$th entry of $p^{\mathsf T}S_\theta$ equals
$$
                  \sum_{m\ge1} u^m A_m(\bar x_j)
$$
for polynomials of degree at most $D+s-1$, only finitely many nonzero. This follows by summing over the roots of $P(x)=u$. For each monomial $x^k$ the sum $\sum_i x_i^k/P'(x_i)$ is the coefficient in degree $D-1$ of the remainder of $x^k$ modulo the monic polynomial $P(x)-u$, hence polynomial in $u$. The factor $u$ in $v_i$ is essential.

Write $w_j=\rho e^{i\varphi}$. Then $u=w_j^D$ and $\bar x_j=\overline{\chi(w_j)}$ has lowest Fourier frequency $-1$. Thus the expression above has no frequencies below $1-s$. On the other hand
$$
 p_j=\frac{1}{D}w_j(H\circ\chi)'(w_j)
$$
has coefficient $l h_l\rho^l/D$ at frequency $l$. Integrating the squared error over $\theta$ and summing the sheets covers a full circle in $\varphi$. Parseval now gives (3) from $\|p^{\mathsf T}(S_\theta-I_D)\|\le\delta(S)\|p\|$.

This holds also when $H$ is holomorphic on a neighborhood of the closed sublevel. For instance one may approximate $H'$ by polynomials there by Runge's theorem, integrate the polynomials and pass in the differentiated boundary series in $L^2$.

## 3. A real estimate for the finite exterior

Write $X(v)=\chi(e^v)$ for $v\ge t$ real. Uniformly for small $v$,
$$
 X(v)-\tfrac14\asymp (\log(1/v))^{-2},
       \qquad X'(v)\asymp\frac{1}{v(\log(1/v))^3}.               \tag{4}
$$

Indeed $x=X(v)>1/4$ satisfies $P_n(x)=e^{Dv}\ge2$ and tends to $1/4$ as $v\to0$, since for every fixed $x>1/4$ the normalized log of $P_n(x)$ tends to a positive number and $P_n$ is increasing for positive $x$. Write $b=x-1/4$, $y_k=P_k(x)-1/2$, $p_k=y_k^2+b$. Let $N$ be the first $k$ with $P_k(x)\ge2$. Then
$$
    y_{k+1}=y_k+p_k,\qquad
    p_{k+1}=p_k(1+2y_k+p_k).
$$
As in the [real cusp estimate](MarkedStability.md#a-real-cusp-supplies-a-lower-bound), $N\asymp b^{-1/2}$ and $\sum_{k=1}^N1/p_k\asymp b^{-3/2}$. For the lower bounds the central interval $|y_k|\le\sqrt b$ takes at least a constant times $b^{-1/2}$ steps, each of size at most $2b$. For the upper bound each dyadic band $u\le |y_k|\le2u$ for $u\ge\sqrt b$ takes $O(1+1/u)$ steps, and $p_k\ge b$ throughout.

Put $Y_k=P'_k(x)$. The recurrence
$$
 \frac{Y_{k+1}}{p_{k+1}}=
 \frac{1+2y_k}{1+2y_k+p_k}\frac{Y_k}{p_k}+\frac1{p_{k+1}}
$$
gives $Y_N\asymp b^{-3/2}$ because $Y_1=1$, $p_N\asymp1$, $1+2y_k\ge1/2$ and $\sum_{k<N}p_k=O(1)$, so the product of all the prefactors is bounded below.

Finally $\log P_n(x)\asymp2^{n-N}$ by repeated squaring with bounded positive correction. For $k\ge N$,
$$
 \frac{Y_{k+1}}{P_{k+1}(x)}
    =\frac{2}{1+x/P_k(x)^2}\frac{Y_k}{P_k(x)}+\frac1{P_{k+1}(x)}.
$$
The product of $(1+x/P_k(x)^2)^{-1}$ is bounded below since $P_{N+j}(x)\ge 2^{2^j}$. Thus $Y_n/P_n(x)\asymp 2^{n-N}b^{-3/2}$. Since $v=D^{-1}\log P_n(x)\asymp 2^{-N}$, differentiation gives (4).

## 4. Using two logarithms

Put $\eta=(s+1)t$ and $m=\log(1/\eta)$. For $\eta$ sufficiently small we prove
$$
      1-\delta(S)^2\ \lesssim\
       \begin{cases}
           \eta m^6 &\eta<\sqrt t,\\
           \eta m^3 &\eta\ge\sqrt t .
       \end{cases}                                               \tag{5}
$$
For any test $H$ as in (3) write $E_H=\sum_l l^2 |h_l|^2\rho^{2l}$, $E_H^+$ for the sum over $l>0$, and $B_H^+=\sum_{l>0} l |h_l|^2\rho^{2l}$. Green's formula gives $\sum_{j\ge1}j|h_{-j}|^2\rho^{-2j}\le B_H^+$ by nonnegativity of the integral of $|H'|^2$ in the sublevel. Therefore
$$
       (1-\delta(S)^2) E_H\le E_H^+ +s B_H^+.                     \tag{6}
$$

The contribution of negative frequencies to $(H\circ X)'(2t)$ has modulus at most
$$
        \sqrt{E_H}\left(\sum_{j\ge1} e^{-2jt}\right)^{1/2}
                      \lesssim \sqrt{E_H/t}.                     \tag{7}
$$
For $\eta<\sqrt t$ take $H(x)=x$. The positive contribution to the derivative is $e^{2t}$, while by (4) the full derivative is comparable to $1/(t L^3)$. This gives $E_H\gtrsim 1/(t L^6)$. Now $E_H^+=B_H^+=\rho^2$ and $L<2m$, proving the first bound.

For $\sqrt t\le\eta$ set
$$
       u_1=t/\eta,\qquad u_2=t/\eta^{3/2},\qquad
       H(x)=\log(X(u_1)-x)-\log(X(u_2)-x).
$$
The logarithms are holomorphic on a neighborhood of the sublevel by taking cuts along the positive real rays from their zeros. Between $2t$ and $u_2$ the logarithm of the reciprocal argument is comparable to $L$ since $u_2\le t^{1/4}$. Consequently (4) gives
$$
 X(u_1)-X(2t)\asymp X(u_2)-X(u_1)\asymp m/L^3,
       \qquad |(H\circ X)'(2t)|\asymp 1/(t m).
$$

For $k>0$ the positive coefficients are
$$
                 h_k=-\frac{e^{-k u_1}-e^{-k u_2}}{k}.
$$
Indeed $(X(v)-\chi(w))/(e^v-w)$ is analytic and nonvanishing on the exterior including infinity, with the removable point filled. Its logarithm there has no positive coefficients. The remaining $\log(e^v-w)$ has the stated expansion for $|w|<e^v$. In particular the positive contribution to the derivative is $O(1/u_1)=o(1/(tm))$ as $\eta\to0$. By (7), $E_H\gtrsim1/(t m^2)$. Also $E_H^+\lesssim1/u_1$ and
$$
        B_H^+\lesssim\sum_{k\ge1}
        e^{-k u_1}\min(1,k u_2)^2/k\lesssim 1+\log(u_2/u_1)
                          \lesssim m,
$$
by splitting at $1/u_2$ and $1/u_1$. This proves the second part of (5) via (6), and hence (1).

## 5. Constructing filters

For $k\ge0$ let $F_k$ be the monic polynomial part of $P^{k/D}$ at infinity. These polynomials have rational coefficients, and $F_k(\chi(w))=w^k+\sum_{j\ge1}A_{kj} w^{-j}$. Take $s\ge1$ and use
$$
          S(x,y)=\frac1D \sum_{k=s}^{s+D-1}
                  \rho^{-2k} F_k(x)F_k(y).                        \tag{8}
$$
Choose any $\rho_0<\rho$ such that $\chi$ is univalent in a neighborhood of $|w|\ge\rho_0$, and let $q=\rho_0/\rho$. Then
$$
 \delta(S)\le 2B+B^2,\quad
 B^2=\log\left(\frac1{1-q^2}\right)\sum_{k\ge s} k q^{2k},
 \qquad E\le \rho^2+\rho_0^2\sup_{j\ge1} j q^{2j}.              \tag{9}
$$
Indeed Green's formula applied to $|F_k'|^2$ inside $\chi(\{|w|=\rho_0\})$ gives $\sum j |A_{kj}|^2 \rho_0^{-2j}\le k\rho_0^{2k}$, also giving the bound for $E$ at $k=1$. By Cauchy–Schwarz on $|w|=\rho$,
$$
     \left|\rho^{-k}(F_k(\chi(w))-w^k)\right|
        \le \sqrt{k}\, q^k \sqrt{\log(1/(1-q^2))}.
$$
Thus the evaluation matrix with columns $D^{-1/2}\rho^{-k}F_k(x_j)$ in (8) differs in Frobenius norm by at most $B$ from the unitary matrix using $w_j^k$ instead. Multiplication by its adjoint gives (9).

With freedom to choose the radii, replace $s$ by $\min(s,D)$ if necessary and take
$$
      \rho=1+\frac{\lceil\log_2(s+1)\rceil^2}{s},
      \qquad r=\rho^D,\qquad \rho_0=2^{1/D}.
$$
For $s\to\infty$ this gives $\rho\to1$, $\log(1/q)\gtrsim(\log s)^2/s$ and hence $B$ and the right side of (2) decrease faster than any inverse power of $s$. Here $S$ is rational. For fixed $r>2$, $\rho_0=2^{1/D}$ gives $s$ of order $D\log D$ for any prescribed inverse power of $D$, with the constant depending on $r$ and the power. For $r=2$ take $\rho_0<2^{1/D}$ sufficiently close to that endpoint for each $D$. One can still make both errors arbitrarily small by taking $s$ large for that $D$. The [sharp threshold at 2](Collar.md) is $s/D^3\to\infty$.

## 6. Exact trace and the missing scalar

For the block (8) one has the exact identity, for **every** $s\ge1$,
$$
        \boxed{\displaystyle I(S_\theta)
               =\rho^2-\sum_{j=1}^{s-1}j c_{-j}^2 \rho^{-2j}.}   \tag{10}
$$
Indeed $\sum_i v_i F_k(x_i)$ and $\sum_i x_i F_k(x_i)$ are polynomials in $u$. The first vanishes at zero by simplicity of the roots. For the coefficients of $u^m$, $m\ge1$, sum over $w_i^D=u$ in the Laurent products. They are respectively
$$
         (mD-k)c_{mD-k},\qquad D c_{mD-k}
$$
with $c_l=0$ for $l>1$. The negative part of $F_k(\chi(w))$, multiplied by $w\chi'(w)$ or $\chi(w)$, has no positive powers.

Angular averaging pairs equal exponents. Therefore each pair $(m,k)$ with $m\ge1$, $s\le k\le s+D-1$ and $l=mD-k\le1$ contributes $l c_l^2 \rho^{2l}$. For each integer $1-s\le l\le1$ there is exactly one such $k$, and smaller $l$ are impossible. This proves (10). In particular the trace always overestimates the true sublevel area divided by $\pi$, by exactly $\sum_{j\ge s} j c_{-j}^2\rho^{-2j}$.

When $s\le D$, the right side uses just the original Laurent coefficients of $\Psi$. The averaging may be arbitrarily accurate for the sublevel yet still leave the ordinary exterior layer between that sublevel and $M$. In the rational construction the excess of (10) above $a$ is at least the normalized area of the layer $0<G<t$, since the omitted terms all have the same sign. The cusp alone bounds this error below by a constant times $(\log s)^{-5}$. Thus making the polynomial selection very accurate does not on its own evaluate the limiting area.
