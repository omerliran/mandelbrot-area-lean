# A fixed two-variable Fourier recurrence for all depths

Informal research, 1 January 2027. We use $dm=dA/\pi$, $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$, $d=2^n$, $a=|M|/\pi$. Write
$$
       E(z)=\exp(2i\Re z),\qquad
       g(x)=\Gamma(1+x)/\Gamma(1-x).
$$
Pair a frequency $s$ with a variable $z$ by $E(sz)$, conjugating the frequency label relative to [RieszOrbit](RieszOrbit.md).

For $n\ge1$ use the scalar function
$$
      K_n(s,t)=\int_{\mathbb C}^{\rm osc} E(sP_n(c)+tc)\,dm(c),
                      \qquad s\ne0,\quad t\in\mathbb C .
$$
Then
$$
 \boxed{\begin{aligned}
    K_1(s,t)&=\frac1{2|s|}E(-(s+t)^2/(4s)),\\
    K_{n+1}(s,t)
       &=\lim_{\epsilon\downarrow0}\frac1{2|s|}
              \int_{\mathbb C}e^{-\epsilon|u|^2}E(-u^2/(4s))
                                         K_n(u,t+s)\,dm(u),\\
    |K_n(s,t)|&\le g(1/d)|s|^{-2/d}.
 \end{aligned}}                                                      \tag{1}
$$
Thus the rule is independent of degree. The parameter shift is the translation $t\mapsto t+s$ in the second argument. The bound holds simultaneously at **all** such translations. There is no uniform integrable majorant for the limiting integral in (1) furnished by this bound.

## 1. The integral and the uniform bound

For a monic polynomial $P$ of degree $d\ge2$ define $K_P$ by the same oscillatory integral. Take smooth compact cutoffs $\chi(c/R)$ with $\chi=1$ near zero and let $R\to\infty$. On fixed compact subsets of $s\ne0$, $t\in\mathbb C$ the result is smooth, with all derivatives obtained in this sense. Indeed on an annulus $|c|\asymp L$ with $L$ sufficiently large, scale $c=L z$ and take out $L^d$ from the phase. The remaining real phase has gradient bounded away from zero and uniformly bounded derivatives on the rescaled annulus. Integrating by parts $N$ times along the gradient divided by its squared norm gives $O(L^{2-Nd})$ for a smooth annulus cutoff with bounded rescaled derivatives. Parameter derivatives cost at most fixed polynomial powers of $L$, so one can sum over dyadic scales. This also allows a Gaussian cutoff $e^{-\epsilon |P_*(c)|^2}$ tending to one for any fixed nonconstant polynomial $P_*$. The required rescaled derivatives are uniformly bounded by exponential decay in $\epsilon L^{2\deg P_*}$.

For fixed $t/s=z$ apply [RieszOrbit (8)](RieszOrbit.md) to $P+zc$. The oscillatory integral equals the distributional Fourier transform away from frequency zero by the preceding local uniform convergence, or by pairing in frequency first with a smooth compact test and using rapid decay. Thus
$$
          K_P(s,t)=g(1/d)|s|^{-2/d}
                            \int E(sv)\,d\kappa_{P+zc}(v).            \tag{2}
$$
This proves the bound.

For fixed $t$ the function $s\mapsto K_P(s,t)$, locally integrable at zero by (2), is the Fourier transform of the image of $E(tc)dm(c)$ under $P$ on the entire plane. It suffices to exclude a distribution supported at zero. On any test $h(s/r)$ with $h$ smooth of compact support, the transform of the image is $O_{P,h}(r^{2-2/d})$ as $r\to0$ by integrating $r^2\widehat h(rP(c))$ against $E(tc)dm(c)$ and using $|P(c)|\gtrsim |c|^d$ at infinity. The function from (2) has the same bound after testing. A point mass or any derivative would fail this bound on suitable tests. This proves the assertion.

## 2. Squaring and shifting

The elementary complex Gaussian formula with $A=1+4\epsilon^2|s|^2$ is
$$
 \frac1{2|s|}\int e^{-\epsilon|u|^2} E(-u^2/(4s)+uz)\,dm(u)
          =A^{-1/2}\exp(-4\epsilon|s|^2|z|^2/A)\,E(sz^2/A).          \tag{3}
$$
Rotate $u$ by half the argument of $s$ and integrate the two real coordinates with quadratic coefficients $\epsilon\pm i/(2|s|)$. The same calculation with $E(sc^2+(s+t)c)$ and a vanishing Gaussian cutoff gives $K_1$.

For $P=P_n$ and $t+s$ fixed, pair the last identity of §1 with $e^{-\epsilon|u|^2}E(-u^2/(4s))/(2|s|)$. Formula (3) turns the result into
$$
 A^{-1/2}\int e^{-4\epsilon|s|^2|P_n(c)|^2/A}
                          E(s P_n(c)^2/A+(t+s)c)\,dm(c).
$$
On compact sets this tends to the claimed integrand. The uniform dyadic integration by parts in §1 applies at infinity also with the factor $1/A$ in the leading coefficient, since $1/A\to1$. This proves (1).

## 3. Uniform removal of the Gaussian cutoff

There is a stronger version. Let $\chi$ be a smooth compactly supported function equal to one on the unit disk. For any $B\ge1$ and integer $N\ge1$,
$$
 \boxed{\displaystyle
   K_{n+1}(s,t)
      =\frac1{2|s|}\int \chi(u/L) E(-u^2/(4s))K_n(u,t+s)\,dm(u)
                     +O_{B,N,\chi}((|s|/L)^N)}                       \tag{4}
$$
whenever $0<|s|\le B$, $|t|\le B$, and $L\ge 1$. The constants are independent of depth. In particular the frequency region outside a fixed disk contributes less than any prescribed power of $|s|$ at small $s$, with a smooth partition. The proof uses the common bound on the critical values of the actual sequence.

### Frequency derivatives

For any real derivative of order $k$ in $u$, with $\lambda$ held fixed, we have bounds
$$
 \begin{aligned}
 |\nabla_u^k K_n(u,\lambda)|&\le C_{k,C}
                    && (|u|\ge1,\ |\lambda|\le C),\\
 |\nabla_u^k K_n(u,\lambda)|&\le C_{k,C}|u|^{-k-2/d}
                    && (0<|u|\le1,\ |\lambda|\le C |u|^{1/d}).          \tag{5}
 \end{aligned}
$$
To see this, partition the integral in $z=P_n(c)$ into $|z|\le8$ and smooth annuli of radii $R\ge4$ with $R\le|z|\le4R$, using uniformly bounded derivatives after rescaling. On the compact part the estimate follows from the bound on the sublevel area. In fact escape gives, for $T\ge1$,
$$
                         m\{|P_n|\le T\}\le16 T^{2/d}.
$$
On each annulus take a fixed finite partition into disks after rescaling by $R$, each with a fixed enlargement lying in $|z|>2$ in the original coordinate. There are $d$ holomorphic inverse branches $c_j(z)$ on each enlarged disk by [Heat §2](Heat.md). Write $b_j(x)=c_j(Rx)$ on a scaled disk. On the larger disk $|b_j|\lesssim R^{1/d}$ and
$$
                      \sum_j\int |b_j'|^2\,dm\lesssim R^{2/d}.
$$
Indeed the images are disjoint on one disk, by the inverse branch identities, and contained in a sublevel disk of this size. Interior Cauchy estimates, or the power series on still smaller disks, give for fixed $l\ge1$
$$
        |b_j^{(l)}|\lesssim_l R^{1/d},\qquad
                 \sum_j |b_j^{(l)}|^2\lesssim_l R^{2/d}
$$
uniformly on the partition support. For the second bound apply the derivative estimate to $b_j'$ using its integral of the squared modulus.

Thus the contribution from one annulus to the derivative in (5) is at most
$$
   C_{k,M} R^{k+2/d}
        \min\left(1,\left(\frac{1+|\lambda|R^{1/d}}{|u|R}\right)^M\right).
                                                                        \tag{6}
$$
Indeed in the scaled coordinate the amplitude, besides the polynomial of size $O_k(R^k)$ and the smooth cutoff, is
$\sum_j E(\lambda b_j)|b_j'|^2$. Its derivatives of order $l$ cost at most $C_l R^{2/d}(1+|\lambda|R^{1/d})^l$ by the two preceding bounds and Cauchy–Schwarz. Integrate by parts $M$ times in the linear phase $E(Rux)$. The sum of annuli represents the claimed integral since the partition converges distributionally by §1 and locally uniformly off zero by these bounds.

If $|u|\ge1$ and $|\lambda|\le C$, use $R^{1/d}\le\sqrt R$ to sum with $M>2k+4$. If $|u|\le1$ use a single direct absolute bound up to $R=1/|u|$ by the sublevel area, avoiding any loss from summing many annuli when $k=0$. Above this scale the ratio in (6) is at most $(1+C)(|u|R)^{-1/2}$ under the second hypothesis of (5). This proves (5).

### The large-frequency integral

On a smooth annulus $|u|\asymp L'\ge L\ge1$ outside the cutoff in (4) use $u=L'v$. The phase has size parameter $(L')^2/|s|$, with rescaled gradient bounded away from zero. Each of $M$ integrations by parts costs at most $C_{B,M,\chi}|s|/L'$ including the cost of differentiating $K_n$ by (5). The Gaussian cutoff has uniformly bounded rescaled derivatives. With the prefactor and the area, the bound is
$$
                    C_{B,M,\chi}|s|^{M-1}(L')^{2-M}.
$$
Sum over dyadic scales with $M=N+2$ and remove the Gaussian on each compact piece by dominated convergence. This proves (4).

## 4. A transition uniform even as the frequency tends to zero

Normalize $H_n(s,t)=|s|^{2\beta}K_n(s,t)/g(\beta)$ at level $n$, where $\beta=1/d$, so $|H_n|\le1$. Put
$$
          c_\beta=2^{-\beta}\frac{g(\beta)}{g(\beta/2)} .
$$
The change $u=\sqrt{2s}\,v$ gives
$$
 \boxed{\displaystyle
 H_{n+1}(s,t)=c_\beta\int^{\rm osc}
       e^{-i\Re(v^2)}|v|^{-2\beta}
                  H_n(\sqrt{2s}\,v,t+s)\,dm(v).}                       \tag{7}
$$
The choice of square root has no effect. The functional on the right sends constant one to one, as follows by using $P(c)=c^d$ in the square rule without the shift and with $t=0$. For a direct check, push $|v|^{-2\beta}dm$ through $v\mapsto v^2$ and use the Fourier transform of the power in [RieszOrbit §4](RieszOrbit.md). This gives
$$
          \int^{\rm osc}e^{-i\Re(v^2)}|v|^{-2\beta}dm(v)
             =2^{-\beta}\frac{\Gamma((1-\beta)/2)}
                                 {\Gamma((1+\beta)/2)}=c_\beta^{-1}
$$
by duplication. There is no positivity claim about the oscillatory functional.

Fix $B\ge1$, $0<|s|\le B$, $|t|\le B|s|^{1/(2d)}$. With the smooth cutoff $\chi(v/L)$ as in (4), the omitted part of (7) is bounded by $C_{B,N,\chi}L^{-N}$ for every $N\ge1$, uniformly in $s,n$. The absolute contribution of $|v|\le\delta\le1$ is at most $C\delta$.

Indeed on each annulus $|v|\asymp L'\ge1$ the amplitude apart from the phase is a bounded factor times
$$
                   |s|^\beta K_n(\sqrt{2s}\,v,t+s).
$$
For $|\sqrt{2s}\,v|\le1$ the second bound of (5) applies. After scaling $v=L'y$, derivatives of this amplitude are bounded by $C_{k,B}(L')^{-2\beta}$ there. For larger arguments use the first bound, giving $C_{k,B}(L')^k$. Now integrate by parts $M$ times against the phase with parameter $(L')^2$ to obtain $C_{B,M,\chi}(L')^{2-M}$ including the area. Sum with $M=N+2$. The small disk estimate follows immediately from $|H_n|\le1$ and $2\beta\le1$.

## 5. Gaussian damping is exactly a random quadratic map

There is a way to apply a damped rule at *every* step without a signed probabilistic interpretation of (7). Fix $\eta>0$ and put $B=1+\eta^2$. Define
$$
   W_\eta(s,u)=\frac1{2\sqrt B |s|}
        \exp\left(-\frac{\eta|u|^2}{2B|s|}\right)E(-u^2/(4Bs)).
$$
Let $Z$ have the plane Cauchy probability with density
$$
                     \frac1{2(1+|z|^2)^{3/2}}
$$
relative to $dm$. Then
$$
 \boxed{\displaystyle
    \int W_\eta(s,u) E(uz)\,dm(u)
             =E(sz^2)e^{-2\eta |s| |z|^2}
             =\mathbb E E(s(1+\eta Z)z^2).}                          \tag{8}
$$
Indeed use (3) with $Bs$ replacing $s$ and $\epsilon=\eta/(2B|s|)$ so $A=B$. For the last equality $\mathbb E E(sZ)=e^{-2|s|}$. The ordinary Gamma integral for the density followed by the Gaussian transform gives
$$
        \frac1{\sqrt\pi}\int_0^\infty x^{-1/2}e^{-x-|s|^2/x}\,dx.
$$
Its value at zero is one and differentiation with respect to $|s|>0$ gives minus twice itself by the substitution $x\mapsto |s|^2/x$.

Use independent copies $Z_j$ and put
$$
      T_j=1+\eta Z_j,\qquad
      Y_0(c)=c,\qquad Y_{j+1}(c)=c+T_j Y_j(c)^2 .
$$
In the second variable $t$ define $K_n^\eta(s,t)$ by Fourier transformation in $c$ of $\mathbb E E(sY_n(c))$. The initial transform is $\delta_{-s}$ with our area convention, meaning evaluation at $-s$ against tests with Fourier integrals using $dm$. For every $s\ne0$,
$$
 \boxed{\begin{aligned}
       K_1^\eta(s,t)&=W_\eta(s,-s-t),\\
       K_{n+1}^\eta(s,t)&=\int W_\eta(s,u) K_n^\eta(u,t+s)\,dm(u).
 \end{aligned}}                                                       \tag{9}
$$
This is a rule on ordinary functions from the first step onward. The integrals are **absolutely convergent** at every finite depth and every positive $\eta$. Indeed
$$
                \int |W_\eta(s,u)|\,dm(u)=\sqrt B/\eta ,
$$
so testing in $t$ and using (8) proves the distributional rule by Fubini. After the first step the bound $|K_n^\eta(s,t)|\le C_{n,\eta}|s|^{-2/d}$ follows inductively by integrating a power of $|u|$ against the absolute Gaussian kernel. The power is locally integrable and scales by halving the exponent. This proves absolute convergence, including for the fully expanded integral. Continuity off $s=0$ follows by induction on compact parameter sets.

### A sharp uniform bound despite the absolute kernel cost

The leading coefficient of $Y_n$ is
$$
         A_n=\prod_{j=0}^{n-1}T_j^{2^{n-1-j}},
$$
nonzero almost surely. Unlike the estimate from the absolute kernel, we have
$$
 \boxed{\begin{aligned}
  |K_n^\eta(s,t)|&\le g(1/d)|s|^{-2/d} b_n(\eta),\\
  e^{-(2-2/d)\operatorname{arsinh}\eta}
                &\le b_n(\eta):=\mathbb E|A_n|^{-2/d}
                      =\prod_{j=0}^{n-1}\mathbb E|1+\eta Z|^{-2^{-j}}
                          \le (1+\eta^2)^{-(1-1/d)}.                 \tag{10}
 \end{aligned}}
$$
The bound in the first line is sharp in the limit $t=0$, $s\to0$ at each fixed depth. Indeed for every realized polynomial apply (2) after extracting $A_n$, using frequency $s A_n$ and second variable $t$. Integrability of $|A_n|^{-2/d}$ permits taking expectations in the Fourier transform in $t$ by testing first, so by continuity the answer agrees pointwise with (9). At $t=0$ the probability transform in (2) tends to one at small frequency for every realization. Apply dominated convergence.

For the second line, first
$$
    \mathbb E\log|1+\eta Z|
       =\mathbb E\log^+|\eta Z|
       =\int_1^\infty\frac{\eta\,dr}{r\sqrt{\eta^2+r^2}}
       =\operatorname{arsinh}\eta .
$$
Use the angular mean and the Cauchy tail. Jensen's inequality gives the lower bound.

For the upper bound use concavity of $x^p$ when $0<p\le1$ and the special value
$$
                 \mathbb E|1+\eta Z|^{-1}=(1+\eta^2)^{-1/2}.
$$
To see this directly represent $|1+z|^{-1}$ and $\eta/(2(\eta^2+|z|^2)^{3/2})$ by real Gamma integrals with parameters $t,u$ respectively. Integrating first over $z$ gives the factor $(t+u)^{-1}\exp(-tu/(t+u))$ from the translated Gaussian. Put $x=t/(t+u)$ and integrate the sum. This gives
$$
          \frac{\eta}\pi\int_0^1\frac{dx}{\sqrt{x(1-x)}(\eta^2+x)}
                        =\frac1{\sqrt{1+\eta^2}}
$$
by the substitution $x=y^2/(1+y^2)$. The exponent sum in (10) is $2-2/d$.

In particular if $\eta=\eta_n\to0$ at *any* rate the leading normalization tends to one. This says nothing yet about the mass in bounded sets.

### Back to the area integral

From the ordinary Gaussian transform and (9)–(10) we get
$$
 \boxed{\displaystyle
 \mathcal I_{n,\eta}(q):=\int \mathbb E e^{-q|Y_n(c)|^2}\,dm(c)
              =\frac1q\int e^{-|s|^2/q}K_n^\eta(s,0)\,dm(s)
                    \qquad(q>0).}                                   \tag{11}
$$
The absolute integral on the right is at most
$\Gamma(1+1/d)q^{-1/d} b_n(\eta)$. For each realization the equality follows from the distributional Fourier statement in §1 with $t=0$ after leading rescaling. Now use Fubini by (10), more precisely by its realization-by-realization bound before taking expectations.

## 6. Cost of summing the absolute values of the expanded integral

Let $V_n(q,\eta)$ be the integral of the absolute value after fully expanding (11) by (9), including the initial row in (9). Put
$$
       M_\eta=\sqrt B/\eta,\qquad A=2B/\eta,\qquad h=\sqrt q/A .
$$
For $0<h\le1$ there are absolute constants $C,c>0$ such that
$$
 \boxed{\displaystyle
 e^{-cn} M_\eta^n A^{-2} h^{-2/d}
             \le V_n(q,\eta)\le C M_\eta^n A^{-2} h^{-2/d}.}          \tag{12}
$$

Indeed $|W_\eta(s,u)|$ is $M_\eta$ times the plane Gaussian density of variance $A|s|$. Let $G_0,\ldots,G_{n-1}$ be independent standard circular Gaussians with density $e^{-|z|^2}$ relative to $dm$. Write
$$
   X_0=hG_0,\quad R_j=|X_j|,\quad X_j=\sqrt{R_{j-1}}G_j
                         \quad(1\le j\le n-1).
$$
Changing all the frequency labels to $A X_j$, the last row is evaluated at the negative of their sum because of the successive translations $t\mapsto t+s$. Hence exactly
$$
  V_n(q,\eta)=M_\eta^n A^{-2}
       \mathbb E\left[\frac1{R_{n-1}}
        \exp\left(-\frac{|\sum_{j=0}^{n-1} X_j|^2}{R_{n-1}}\right)\right].
$$
Dropping the exponential gives the upper bound since
$$
          \mathbb E R_{n-1}^{-1}
                  =h^{-2/d}\prod_{j=1}^n\Gamma(1-2^{-j})
                   \le C h^{-2/d}
$$
by the Gamma integral for $|G_j|^2$ and smoothness at one.

For the lower bound restrict all $|G_j|$ to $[1/2,1]$, at cost $p^n$ for a fixed $p>0$. Then
$$
             h^{2^{-j}}/4\le R_j\le h^{2^{-j}}\le h^{2/d}.
$$
Condition on the radii. The independent uniform angles give conditional mean $\sum R_j^2$ for the squared norm of the sum. Thus Jensen's inequality bounds the conditional mean of the exponential below by $\exp(-4n)$, proving (12).

The [phase law](PhaseLaw.md) gives in particular $\mathcal I_{n,\eta_n}(q_n)\to a>0$ for $q_n,\eta_n\downarrow0$ with
$$
  \log(1/q_n)=o(2^n),\qquad
        \eta_n\big(n-\log_2(1+\log(1/q_n))\big)\to0 .
$$
In this range (12) implies
$$
      \log\left(\frac{V_n(q_n,\eta_n)}{\mathcal I_{n,\eta_n}(q_n)}\right)
                              \sim n\log(1/\eta_n).
$$
Indeed $\log A=O(1+\log(1/\eta_n))$ and $d^{-1}\log(1/h)=o(1)+O(d^{-1}\log A)$. The same growth holds for a finite nonzero limiting noise time, where the denominator tends to a smaller positive value. For any estimator based on sampling a single expanded frequency path with a positive probability density and dividing the integrand by that density, the second absolute moment is at least $V_n^2$ by Cauchy–Schwarz. This calculation concerns the fully expanded integral. The absolute cost of (11) after evaluating $K_n^\eta$ remains bounded by (10).

[WeightedChirp](WeightedChirp.md) carries a derivative product through the same two frequencies without random perturbations. Its endpoint is absolutely convergent and has the two Laplace scales of [ClockMellin](ClockMellin.md).
