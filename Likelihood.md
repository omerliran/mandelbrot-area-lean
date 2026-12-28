# Positive binomial sums for the lifted area

Informal argument for review, 28 December 2026. Use [GaussianPowers](GaussianPowers.md) §6, [Cells](Cells.md) §4. Let $N=2^n$, $K=Y$ a finite strictly upper triangular kernel, $c=2N$, $A=K/c$, and $u$ a uniform unit vector in $\mathbb C^N$. Thus $\|A\|\le1$. Write
$$
 q=\|Au\|^2,\qquad d=|u^*Au|^2,\qquad X=1-q+d,\qquad
 g_{j,m}=\sum_{b=0}^{\min(j,N-m-1)}
       \binom{N-m-1}b\binom jb d^b X^{j-b}.
$$
For $dm(w)=dA(w)/\pi$, $a=|M|/\pi$, $\Omega=\{w:w-w^2\in M\}$, any fixed positive integer $m$, and $B$ a sufficiently large fixed integer, I get
$$
 \boxed{\displaystyle
 \int_\Omega |w|^{2m-2}\,dm(w)=
 \lim_{n\to\infty}\frac{(N-m-1)!}{(N-1)!c^{2m}}
       \sum_{j=0}^{N^B}\frac{(j+m-1)!}{j!}\,\mathbb E g_{j,m}.}       \tag{1}
$$
Thus $a$ is twice the $m=2$ limit minus half the $m=1$ limit. Every finite expression on the right is a nonnegative rational. The integer powers can be replaced by a common cutoff $N^n$ to avoid choosing a constant. No determinant evaluation at a continuum of parameters remains.

## 1. A probability law at every radius

For any nilpotent $H$ on $\mathbb C^l$ take $g$ a standard complex Gaussian, $Q=\|Hg\|^2$, $Z=g^*Hg$. For $j\ge0,v>0$ put
$$
 p_j(v)=\frac{v^j}{j!^2}\mathbb E\big[e^{-vQ}|Z|^{2j}\big].
$$
Its probability generating function for $0\le z\le1$ is
$$
 \begin{aligned}
 \mathcal P_v(z)&=\sum_j z^j p_j(v)\\
 &=\int_{\mathbb T}\frac{dm_{\mathbb T}(\zeta)}
      {\det(I+(1-z)v R(w)^*R(w))},\\
 w&=\sqrt{vz}\,\zeta,\qquad R(w)=H(I-wH)^{-1}.                       \tag{2}
 \end{aligned}
$$
Indeed angular averaging of $\exp(2\Re(wZ))$ gives the series by multiplying the two exponential series and taking the constant term, with nonnegative averaged coefficients. Complete the square in the Gaussian exponent,
$$
 -\|g\|^2+2\Re(wZ)-vQ=-\|(I-wH)g\|^2-(1-z)vQ .
$$
The change of variables $(I-wH)g$ has unit Jacobian by nilpotence. Gaussian integration gives (2), so in particular $\mathcal P_v(1)=1$.

Use the following specific dilation with $l=2N$,
$$
 T=(c^2 I-K^*K)^{1/2},\qquad
 H=\begin{pmatrix}K&0\\ T&0\end{pmatrix},\qquad
 R(w)=\binom KT(I-wK)^{-1}\begin{pmatrix}I&0\end{pmatrix}.
$$
It is nilpotent, and $H^*H=c^2\operatorname{diag}(I,0)$. In particular
$$
 \|R(w)\|_F^2=c^2\|(I-wK)^{-1}\|_F^2
              =c^2(N+|w|^2\|K(I-wK)^{-1}\|_F^2).
$$

## 2. Polynomial cutoff

Write $L(w)=K(I-wK)^{-1}$. For any fixed compact set, [GaussianPowers](GaussianPowers.md) §6 gives
$$
       \log\|L(w)\|_F=N G_M(w-w^2)/4+O(n).                            \tag{3}
$$
The stated disk of radius two there can be replaced by any larger fixed disk, since all coefficient and transfer bounds away from the removable singularity near $w=1$ are on compact sets.

For $0<z<1$ the nonnegative sums and (2) give
$$
 \int_0^\infty v^{m-1}\mathcal P_v(z)\,dv
 =z^{-m}\int_{\mathbb C}
    \frac{|w|^{2m-2}\,dm(w)}
    {\det(I+((1-z)/z)|w|^2 R(w)^*R(w))}.                             \tag{4}
$$
Set $z=\exp(-N^{-b})$ with $b$ fixed and sufficiently large. On $\Omega$ the trace of the positive increment in the determinant tends uniformly to zero by (3). Outside $\Omega$ it tends pointwise to infinity. Use
$1+\operatorname{Tr} D\le\det(I+D)\le\exp(\operatorname{Tr} D)$ for $D\ge0$.

For the tail one can use only the local recurrence. On the rightmost column $u$ of $L(w)$, $u_N=u_{N-1}=0,\ u_{N-2}=1$, and for $3\le j\le N-2$ we have
$$
 |w|\,|u_j|\le C_0 \max_{|l-j|\le2}|u_l|
$$
by $(T_0^2-I-w)u=0$ at these rows. Here $C_0$ is an absolute row sum bound, for example 16. For $|w|\ge2C_0$, start at $N-2$ and always move to a maximizing site. Magnitudes grow strictly and the last two sites cannot occur. Thus the process reaches site 1 or 2 after at least $(N-4)/2$ steps, giving $\|L(w)\|_F\ge (|w|/C_0)^{(N-4)/2}$. This gives an integrable tail in (4) going to zero, even after multiplication by any fixed polynomial in $N$. Consequently (4) tends to the left side of (1).

For $J=N^B$ take two exponents $b_-<B<b_+$ both sufficiently large. The partial mass up to $J$ without any tilt is bounded above by the $b_+$ sum times $\exp(J N^{-b_+})$. It is bounded below by the $b_-$ sum minus the $b_+$ sum times $\exp(-J(N^{-b_-}-N^{-b_+}))$. These bounds have the same limit. For the choice $J=N^n$ one may instead take $z=\exp(-J^{-2})$ for the upper bound, since $2n\log N=o(N)$.

## 3. Integrating each term

By the elementary Gamma integral and Tonelli,
$$
 \int_0^\infty v^{m-1}p_j(v)\,dv
    =\frac{(j+m-1)!}{j!}\ \mathbb E
                  \left[Q^{-m}\frac{(|Z|^2/Q)^j}{j!}\right].         \tag{5}
$$
Write $g=(r u,h)$ with independent standard complex Gaussian $h$, uniform $u$, and $r^2$ of law $\Gamma(N,1)$. Then $Q=c^2r^2$ and
$$
 \frac{Z}{\sqrt Q}=r u^* A u + h^* T u/c .
$$
Given $u,r$, the second term is circular Gaussian of variance $1-q$. Thus for $0\le z<1$,
$$
 \mathbb E\left[Q^{-m}\exp(z|Z|^2/Q)\mid u\right]
 =\frac{(N-m-1)!}{(N-1)!c^{2m}}
       \frac{(1-z(1-q))^{N-m-1}}{(1-z X)^{N-m}}.
$$
Indeed the Gaussian integral contributes the inverse of $1-z(1-q)$ times the exponential of $zr^2d/(1-z(1-q))$, after which the radial integral is Gamma. Rewrite the final fraction as
$$
       \frac1{1-z X}\left(1+\frac{zd}{1-z X}\right)^{N-m-1}.
$$
Its $j$th coefficient is $g_{j,m}$, proving (1).

## 4. Finite rational evaluation and cancellation

Use the rising factorial $(N)_k=N(N+1)\cdots(N+k-1)$. The ordinary Gaussian integral with three independent formal variables gives exactly
$$
 U_{a,b}:=[s^at^bv^b]\det(I-sA^*A-tA-vA^*)^{-1}
  =\frac{(N)_{a+2b}}{a!\,b!^2}\mathbb E\left[q^a d^b\right].          \tag{6}
$$
Indeed expand the exponential of the corresponding quadratic form and integrate the radial variable. Thus these expectations are rational. In the diagonal unitary gauge of [Cells](Cells.md) §3, all entries are rational or rational multiples of $\sqrt2$ according to the parity of the distance. Changing the sign of $\sqrt2$ is diagonal conjugation and preserves (6).

There is also a direct expansion by the number of symmetric tensor factors. Put
$$
 b_{l,p}=\left\|[y^{l-p}]\operatorname{Sym}^p
                          \left(A(I-yA)^{-1}\right)\right\|_F^2
 \qquad(0\le p\le l).
$$
Use normalized symmetric tensors, with the induced norm from the tensor product. In particular $b_{0,0}=1$, $b_{l,0}=0$ if $l>0$, $b_{l,1}=\|A^l\|_F^2$. Then
$$
 \boxed{\displaystyle
 \mathbb E g_{j,m}=
 \sum_{l=0}^j \binom jl \frac{l!}{(N)_{2l}}
 \sum_{p=0}^l(-1)^p(l+m)_p (N-m)_{l-p}\,b_{l,p}.}                  \tag{7}
$$
For the proof use the generating function from §3 and expand with $y=z/(1-z)$,
$$
 \begin{aligned}
 \sum_{j\ge0}g_{j,m}z^j
 &=\frac1{1-z}\frac1{1+yq}
          \left(1-\frac{yd}{1+yq}\right)^{-(N-m)}\\
 &=\frac1{1-z}\sum_{l\ge0} y^l
   \sum_{b=0}^l(-1)^{l-b}\binom lb\frac{(N-m)_b}{b!}d^b q^{l-b}.
 \end{aligned}
$$
Taking expectations gives the inner sum
$$
 l!\sum_{b=0}^l(-1)^{l-b}\frac{(N-m)_b}{(N)_{l+b}}U_{l-b,b}.
$$
To simplify it form the polynomial
$$
 V_l(x)=\sum_{b=0}^l(-1)^{l-b} x^b U_{l-b,b}.
$$
This is the coefficient of $h^l$ in the angular mean of
$$
 \det\left(I+hA^*A-vA-\bar v A^*\right)^{-1},
             \qquad |v|^2=h x,\quad 0\le x\le1 .
$$
Completing the square as in (2) and using nilpotence, the determinant becomes
$\det(I+h(1-x)D(v)^*D(v))$ with $D(v)=A(I-vA)^{-1}$. By expanding the reciprocal product over its singular values, the coefficient of $(-h(1-x))^p$ at fixed $v$ is
$\|\operatorname{Sym}^p D(v)\|_F^2$. Averaging in angle picks the equal powers in $v,\bar v$ exactly. Thus
$$
          V_l(x)=\sum_{p=0}^l (-1)^p(1-x)^p x^{l-p} b_{l,p}.          \tag{8}
$$
In particular the initial determinant cancellation $V_l(1)=0$ holds at every $l>0$. Now use the beta integral
$$
 \frac{(N-m)_b}{(N)_{l+b}}=
 \frac{\Gamma(N)}{\Gamma(N-m)\Gamma(l+m)}
 \int_0^1 x^{N-m+b-1}(1-x)^{l+m-1}\,dx.
$$
Substitute (8), integrate term by term and extract the coefficient of $z^j$. This proves (7).

## 5. An arbitrarily slow factor above linear

There is a variant of (1) with a much smaller upper index. Take any integers $J=J_N$ with
$$
             J/N\longrightarrow\infty,\qquad \log J=o(N).
$$
For instance $J=Nn$. Put
$$
 L=\max(2,\lceil\log_2(J/N)\rceil),\qquad e^{-h}=1-1/L,\qquad
 K=Y_h,\quad c=2L,\quad A=K/c.
$$
Then **(1) holds with upper index $J$**, using these new $A,c$. The coefficients remain rational. The norm bound now follows by summing each row and each column in absolute value, using $|(Y_h)_{jk}|\le2e^{-h(k-j)}$ at $k>j$. In fact $\|A\|\le1-1/L$.

To justify the improved bound on the lifted set we first claim that at zero bias for every interval of length $d$, independent of the position and of $N$, the scalar transfer on $\Omega$ has norm at most $C(1+d)^C$. Take a dyadic length $D$ between $d$ and $2d$ for $d\ge8$. Split at a multiple of $D$ if needed. In the ordinary sign sequence $s_j$, translating the block $1,\ldots,D$ by any nonnegative multiple of $D$ can change signs only at $D/2$ and $D$. Indeed away from them the odd part is unchanged modulo four. Thus the signs $b_j$ and the resulting potential differ from those in the unshifted prefix at only boundedly many sites, including possible endpoints. Split at those sites and apply the transfer estimate from §6 of [GaussianPowers](GaussianPowers.md) in the prefix of length $D$ with $G_*=0$. The exceptional single matrices are uniformly bounded on this compact set. This proves the claim.

Consequently $Y_0(I-wY_0)^{-1}$ has entries bounded by $C(1+k-j)^C$ for $k>j$ and $w\in\Omega$, by the product of the two scalar kernels. At bias $h$ each entry is multiplied by $(1-1/L)^{k-j}$. Thus for the dilation in §1,
$$
 \sup_{\Omega}\|R(w)\|_F^2\le C N L^C=o(J).
$$
At every fixed $w\notin\Omega$ that bias loses at most $e^{-hN}=\exp(-o(N))$ from the unbiased norm, so the exponential rate survives. The same comparison gives the tail bound in §2 with a larger fixed radius.

For any $s>0$ apply (4) with $z=\exp(-s/J)$. Call the left side $F_N(s)$ and the untilted sum through $J$ in (1) $M_{N,m}(J)$. The above estimates give $F_N(s)\to\int_\Omega |w|^{2m-2}\,dm(w)$. By positivity
$$
 F_N(s)-e^{-s/2}F_N(s/2)\le M_{N,m}(J)\le e^s F_N(s).
$$
Let $N\to\infty$, then $s\to\infty$ on the left and $s\downarrow0$ on the right. This proves the assertion.
