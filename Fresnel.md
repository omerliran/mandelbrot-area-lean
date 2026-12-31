# A complex oscillatory integral from all the heat branches

Informal proof, 31 December 2026. Use $dm=dA/\pi$ and $a=m(M)$, where $M$ is the Mandelbrot set. Write $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$, $p_n(z)=P_n(-z)$ and $d=2^n$. The polynomial $p_n$ is monic for $n\ge1$. We will show, for example, that
$$
     \lim_{n\to\infty}\ \lim_{T\to\infty}
       \int_{|p_n(z)|\le T}\exp(2i\Re p_n(z)/n)\,dm(z)=a .         \tag{1}
$$
The integral separates **exactly** into products of one-variable functions. The scale in (1) is much larger than the one in [Heat §5](Heat.md#5-the-scale-which-survives). The issue is to compute a pairing over the branches. We locate the contributions of the gamma poles and express the pairing by ordinary integrals on rays.

## 1. The separation

Let $P$ be any monic real polynomial of degree $d\ge3$. Define $X$ near infinity by
$$
       P(X(\zeta))=\zeta^d,\qquad
       X(\zeta)=\sum_{m\ge-1}a_m\zeta^{-m},\qquad a_{-1}=1 .
$$
Averaging the $d$ rotated branches gives the constant mean of the roots, so $a_{jd}=0$ for every positive integer $j$. For $r=1,\ldots,d-1$ set
$$
  H_r(v)=\sum_{\substack{m\ge-1\\m\equiv r\bmod d}}
           \frac{-m a_m}{\Gamma(1+m/d)} v^{m/d}.
$$
These series converge absolutely locally uniformly on the punctured logarithm surface. For $P=p_n$, $\sum_r H_r$ is precisely the continued positive integral of [Heat (2)](Heat.md#2-continuation-and-the-area). It determines every summand by a finite Fourier projection over the $d$ sheets.

For independent logarithms of $v,w$ put
$$
 {\cal J}_P(v,w)=
      -\frac{\pi}{d}\sum_{r=1}^{d-1}
             \left(\cot\frac{\pi r}{d}-i\right) H_r(v)H_r(w).
                                                                    \tag{2}
$$
For $\lambda=t e^{i\phi}$, $t>0$, use arguments $\pi/2+\phi,\pi/2-\phi$ respectively. Then
$$
 \boxed{\displaystyle {\cal J}_P(i\lambda,i\bar\lambda)
      =\lim_{T\to\infty}\int_{|P|\le T}
                  e^{i(\lambda P+\overline{\lambda P})}\,dm.}        \tag{3}
$$
For complex coefficients use the conjugated coefficients in the second $H$ throughout. In particular the angular average of (3) is
$$
 \frac{\Gamma(1+1/d)}{\Gamma(1-1/d)}t^{-2/d}-
   \sum_{\substack{m\ge1\\d\nmid m}}
      m|a_m|^2\frac{\Gamma(1-m/d)}{\Gamma(1+m/d)}t^{2m/d}.           \tag{4}
$$
For example $P=z^d$ leaves just the first term, with a positive exponent in the numerator of the gamma quotient.

## 2. The ordinary interior integral is the exact finite part

Choose $R$ larger than every critical-value modulus, large enough for absolute convergence of the exterior Laurent series and its derivative at $R^{1/d}$. The inverse branch extends to the exterior because all the monodromy there is the single cycle at infinity. For $|u|>R$, the density of the image of $dm$ by $P$ is
$$
 \frac1d\sum_{m\equiv j\bmod d}
        m j a_m\bar a_j\,u^{-1-\alpha}\bar u^{-1-\beta},
 \qquad \alpha=m/d,\quad\beta=j/d .                               \tag{5}
$$
Both indices run from $-1$, omitting multiples of $d$. This follows by adding the squared inverse derivatives on the rotated branches. Conjugate arguments are used for $u,\bar u$.

To integrate any term down to zero, expand the test function there in monomials $u^k\bar u^l$. Retain only $k-\alpha=l-\beta$ after angular integration and give the radial integral up to $R$ its primitive $R^{2(k-\alpha)}/(k-\alpha)$, discarding the lower endpoint. There is no zero denominator. For the whole series this prescription is exact, even when the density inside looks quite different:
$$
 \int_{|P|\le R}P^k\bar P^l\,dm
   =\sum_{dk-m=dl-j}
            \frac{m j a_m\bar a_j}{dk-m} R^{2(k-\alpha)}.            \tag{6}
$$
Indeed if $Q_k'=P^k$, then up to a constant
$$
       Q_k(X(\zeta))=\sum_m \frac{-m a_m}{dk-m}\zeta^{dk-m}.
$$
Use Green's formula $(2\pi i)^{-1}\oint\overline{Q_l}\,dQ_k$ on the boundary parameterized by $|\zeta|=R^{1/d}$. The constant drops out. For $\exp(vu+w\bar u)$ the sum of the absolute bounds is finite since $|dk-m|\ge1$, $\sum_m|m a_m|R^{-m/d}<\infty$ and the Taylor majorant is $\exp(R(|v|+|w|))$.

## 3. Evaluating one exterior term

Let $h=\alpha-\beta$ be an integer. For $h\ge0$ first take $\alpha+\beta$ real strictly between $-1$ and $0$ with $1+\alpha>0$. Using the preceding prescription at zero and a disk cutoff at infinity, we claim
$$
 \int_{\mathbb C}^{\rm fp} e^{i(\lambda u+\bar\lambda\bar u)}
             u^{-1-\alpha}\bar u^{-1-\beta}\,dm(u)
 =\frac{(i\lambda)^h t^{2\beta}\Gamma(-\beta)}{\Gamma(1+\alpha)}. \tag{7}
$$
In this strip the integral at zero is ordinary. At infinity integrate by parts once in the phase direction. The integrated tail beyond $T$ is $O((1+|\alpha|+|\beta|)T^{-1-\Re(\alpha+\beta)})$ locally uniformly in $\lambda\ne0$ when $\Re(\alpha+\beta)>-1$, with the constant also depending on a lower bound for $1+\Re(\alpha+\beta)$. The same estimate holds with a Gaussian cutoff $e^{-\epsilon |u|^2}$ uniformly in $\epsilon>0$ because $x e^{-x}$ is bounded for $x\ge0$.

Insert this cutoff, write the power as $\bar u^h |u|^{-2-2\alpha}$, and use the gamma integral for the radial factor. Absolute convergence now permits integration in $u$ first. Differentiating the two real Gaussian integrals gives the answer
$$
  \frac{(i\lambda)^h}{\Gamma(1+\alpha)}
     \int_0^\infty q^\alpha(q+\epsilon)^{-1-h}
                        e^{-t^2/(q+\epsilon)}\,dq .
$$
Near zero use the exponential to bound the factor after $q^\alpha$, and near infinity use $O(q^{\beta-1})$. Letting $\epsilon$ decrease to zero proves (7) by a substitution. Keeping $h$ fixed, the finite part Taylor series at zero and integration by parts at infinity continue the result meromorphically to $\Re(\alpha+\beta)>-1$. This includes all pairs in (5). For $h<0$ swap $\alpha,\beta$ and conjugate $\lambda$ in (7). Equivalently the formula displayed works for both signs by gamma reflection.

In the exterior sum, the integrated tail is bounded termwise by the estimate above at $T=R$, summable even with the extra linear factor by the strict choice of $R$. On every bounded annulus termwise integration is immediate, so (6) and (7) give the full transform. Writing $m=kd+r$, $j=ld+r$ and $x=r/d$, reflection gives
$$
    i^{k-l}\Gamma(-\beta)\Gamma(1+\beta)
              =-\pi i^{k+l}(\sin \pi x)^{-1}.
$$
The powers in (2) supply the factor $i^{k+l}e^{i\pi x}$, and $e^{-i\pi x}/\sin\pi x=\cot\pi x-i$. This proves (3), and angular integration followed by reflection proves (4).

## 4. Uniform comparison on bounded sheets

The product continues in two independent variables. For $P=p_n$, every $R>2$ works throughout, by [Heat §2](Heat.md#2-continuation-and-the-area). We claim
$$
  {\cal J}_{p_n}(v,w)-
     \int_{|p_n|\le R}\exp(vp_n+w\bar p_n)\,dm\to0                 \tag{8}
$$
locally uniformly in the two logarithms. This includes a real exponential moment, obtained by taking $w=\bar v$ with opposite arguments. In that case (2) has real part a signed sum of squared moduli, and the imaginary part tends to zero.

In fact (8) also holds for sequences with bounded arguments, $|v|,|w|\asymp t_n$, $t_n\downarrow0$ and $\log(1/t_n)=o(d)$. Taking $v=i\lambda$, $w=i\bar\lambda$ at any directions with $|\lambda|=t_n$ gives
$$
               {\cal J}_{p_n}(i\lambda,i\bar\lambda)\to a .          \tag{9}
$$
Indeed the sublevels decrease to the reflected set $-M$, and the test functions there approach 1 uniformly. This proves (1). Neither (8) nor (9) uses nullity of the boundary.

Here are details of the comparison. For $m=dk+r$, $j=dl+r$, $x=r/d$ as in §3 put
$$
        B(s)=\frac{(vR)^{k+s}(wR)^{l+s}}
                     {\Gamma(1+k+s)\Gamma(1+l+s)} .
$$
Subtract (6) summed against the exponential from (2). After removing $m j a_m\bar a_j R^{-\alpha-\beta}/d$ the difference for this pair is exactly
$$
       \sum_{\nu\in\mathbb Z}\frac{B(\nu)}{x-\nu}
                    -\pi(\cot\pi x-i)B(x).                         \tag{10}
$$
Use the entire reciprocal gamma function at the integers. On fixed compact sets of logarithms (10) is uniformly bounded in $k,l\ge-1$ and $0<x<1$. Indeed all integer samples have summable absolute values bounded in total by the exponential majorant. The poles at zero and one cancel, by boundedness of $B$ and $B'$ on $[0,1]$ and boundedness of $\pi\cot\pi x-1/x-1/(x-1)$ there after extension. The gamma bounds follow also from the recurrence on shifting each index up from $-1$ or $0$.

For the sum of the removed absolute factors choose $2<R_0<R$ and put
$$
 e_{m,n}=|m||a_m|^2R_0^{-2m/d},\qquad
 b_{m,n}=|m a_m|R^{-m/d}/\sqrt d,\qquad \eta=R_0/R .
$$
Here the $a_m$ depend on $n$. The $e_{m,n}$ form a tight array with bounded totals by [Heat §2](Heat.md#2-continuation-and-the-area), including the one extra index $-1$. Cauchy in each residue class gives
$$
 \sum_r\left(\sum_{m\equiv r} b_{m,n}\right)^2
       \le C_\eta\sum_m e_{m,n}\frac{|m|}{d}\eta^{m/d}
        \longrightarrow0 .                                        \tag{11}
$$
Indeed the geometric sums of $\eta^{m/d}$ in one class are bounded independently of $d$, and the last multiplier is bounded and tends to zero at every fixed index. This proves (8) for bounded logarithms.

For shrinking arguments put $L=1+|\log t_n|$. When $k,l\ge0$, $k+l\ge1$, the bound for (10) stays uniform, since differentiation costs at most an extra factor $O(L)$ absorbed by a factor $t_n$. If one index is $-1$, then $x=1-1/d$ and only the estimate on $[x,1]$ is needed to treat the pole at one. The same bound holds for a mixed pair since $t_n^{1-2/d}L$ is bounded. The pair $k=l=-1$ costs $O(L)$ as $t_n^{-2/d}$ stays bounded, and its removed factor is $O(1/d)$. Finally, $k=l=0$ costs $O(\min(L,1/x))$ by using either the derivative bound or the absolute bound near zero, and the uniform derivative bound near one. Hence its total contribution is bounded by
$$
            C\sum_{1\le m<d} e_{m,n}\min(L m/d,1)=o(1)
$$
by the same tightness. This finishes (8) and (9).

## 5. What remains at fixed frequency

If $n=l!+h$ with fixed integer $h$, write $y_h(c)$ for the limiting phase of $P_n(c)$ at attracting parameters. Then (8), bounded convergence and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) give
$$
       {\cal J}_{p_n}(v,w)\longrightarrow
           \int_M e^{v y_h(c)+w\overline{y_h(c)}}\,dm(c).
$$
In particular all fixed mixed derivatives converge locally uniformly on the covers. This is generally a nonconstant transform. For fixed $k\ge1$ define $M_k=\int_M |y_h|^{2k}\,dm$. Then
$$
 \boxed{\displaystyle
    M_k=\lim_{l\to\infty}
       \sum_{0<|m-kd|<\epsilon d}
          \frac{m^2|a_m|^2}{kd-m},\qquad 0<\epsilon<1.}            \tag{12}
$$
Indeed in (6) with $k$ on both sides, the terms outside this range cost $o(1)$ by (11) and the fixed gap in $|k-m/d|$. Inside it the factor $R^{2(k-m/d)}$ can be replaced by one by (11) again, since the difference cancels the denominator. Only a neighborhood of the $k$th pole of the gamma quotient in (4) survives here.

These moments suffice without the constant coefficient. The only possible zeros of $y_h$ are centers, a countable set. Since $|y_h|\le2$,
$$
    a=\lim_{N\to\infty}\sum_{k=1}^N(-1)^{k+1}\binom Nk M_k/4^k
$$
by integrating $1-(1-|y_h|^2/4)^N$. Thus averaging away the other angular modes keeps all the information in these signed differences around multiples of $d$. A finite evaluation would still have to compute the surviving combination.

## 6. Pairing actual decay directions

Let $\omega=\exp(2\pi i/d)$ and for $j\bmod d$ put
$$
      C_j(v)=\int_0^{\infty\exp(i(\pi-\arg v+2\pi j)/d)}
                           e^{vP(z)}\,dz.
$$
These integrals are absolutely convergent. For real coefficients,
$$
 \begin{aligned}
   C_j(v)-C_{j-1}(v)&=\frac{2\pi i}{d}
                          \sum_r \omega^{-jr}H_r(v),\\
   {\cal J}_P(v,w)&=\frac1{2\pi i}
             \sum_j C_j(v)(C_{-j}(w)-C_{-j-1}(w)).                 \tag{13}
 \end{aligned}
$$
In the first formula follow a Hankel path in $u=vP(z)$ from the lower negative ray to the upper one, with the circle traversed from argument $-\pi$ to $\pi$ at radius greater than $R|v|$. Its lift $X(\omega^j (u/v)^{1/d})$ joins the indicated decay directions. Apply the reciprocal gamma contour integral term by term. Alternatively, shrink the Hankel circle in the single power integral for integrable powers, evaluate both negative rays by the gamma integral and use reflection, then continue in the exponent with the circle fixed. Absolute convergence on the original circle and exponential decay on the rays justify summation. Fourier inversion gives the second formula using $-\pi(\cot(\pi r/d)-i)/d=2\pi i/(d(1-\omega^r))$.

The [full matrix identity](OppositePhase.md) evaluates complementary pairings by polynomial residues and gives the determinant exactly. Its §5 gives test families with the same determinant for all frequencies and different areas. The equal-residue pairing in (2), or equivalently the mixed sum in (13), remains to be evaluated.
