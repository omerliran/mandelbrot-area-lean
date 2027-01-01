# Carrying the derivative product through the same two frequencies

Informal research, 1 January 2027. Combine [Chirp](Chirp.md) and [ClockMellin](ClockMellin.md). Use
$$
 E(z)=e^{2i\Re z},\quad dm=dA/\pi,\quad P_0=c,\quad
 P_{j+1}=P_j^2+c,\quad D_j=\prod_{k<j}2P_k,\quad a=m(M).
$$
Fix $n\ge2$ and
$$
                        \frac1{2^n-1}<\sigma<\frac1n .
$$
At each level $1\le j\le n$ set
$$
 K_j^\sigma(s,t)=\int_{\mathbb C}^{\rm osc}
             |D_j(c)|^{-2\sigma}E(sP_j(c)+tc)\,dm(c) \quad(s\ne0).
$$
Use smooth cutoffs as in [Chirp §1](Chirp.md). The final step also uses $s=t=0$ where the defining integral is ordinary and positive. The same exponent $\sigma$ is used at every step, including when the weight at an intermediate step is not integrable at infinity.

## 1. Exact rule

For $s\ne0$ let
$$
 \begin{aligned}
    W_\sigma(s,u)&=\frac{4^{-\sigma}}{\Gamma(\sigma)}
       \int_0^\infty \frac{v^{\sigma-1}}{\sqrt{v^2+4|s|^2}}
             \exp\left(-\frac{v|u|^2}{v^2+4|s|^2}\right)
             E\left(-\frac{\bar s u^2}{v^2+4|s|^2}\right)dv,\\
    W_\sigma(0,u)&=4^{-\sigma}
          \frac{\Gamma(1-\sigma)}{\Gamma(\sigma)} |u|^{2\sigma-2}
                                                 \qquad(u\ne0).
 \end{aligned}                                                         \tag{1}
$$
The following recurrence needs no choice of weight or cutoff at a critical value,
$$
 \boxed{\begin{aligned}
 K_1^\sigma(s,t)&=W_\sigma(s,-s-t),\\
 K_{j+1}^\sigma(s,t)&=\int^{\rm osc} W_\sigma(s,u)
                             K_j^\sigma(u,t+s)\,dm(u),\qquad j<n,\\
 J_n(n\sigma)=K_n^\sigma(0,0)
                 &=\int W_\sigma(0,u)K_{n-1}^\sigma(u,0)\,dm(u).
 \end{aligned}}                                                        \tag{2}
$$
Here $J_n$ is the Mellin integral of [ClockMellin](ClockMellin.md). The **last integral is absolutely convergent**. For the middle line, with $s\ne0$, one can use any fixed smooth compact frequency cutoff $\chi(u/R)$ equal to one near zero and let $R\to\infty$. The large-frequency error can be split into an absolutely integrable part and a part decreasing faster than every power with a smooth cutoff.

Consequently (2) computes integrals tending to $a$ whenever
$$
                  n\sigma_n\to0,\qquad (2^n-1)\sigma_n\to\infty,
                                                                    \tag{3}
$$
and tending to the meromorphic multiplier moment $H(x)$ of [ClockMellin (1)](ClockMellin.md) for $\sigma_n=x/n$, $0<x<1$. For example $\sigma_n=1/n^2$ works for (3) for all large $n$. The argument does not pass a limit through the whole frequency expansion.

## 2. Decay at both ends of the frequency range

Write $d=2^j$ and $b=\sigma(d-1)$. Near an orbit center the singular exponent of $|D_j|^{-2\sigma}$ is $2m\sigma$ where $m\le j$ is the multiplicity. Thus this weight is locally integrable. At infinity it is asymptotic to $4^{-j\sigma}|c|^{-2b}$ with the corresponding bounds on derivatives on rescaled annuli.

At fixed $t$, for $0<|u|\le1$ we have
$$
       |K_j^\sigma(u,t)|\ \lesssim\
          \begin{cases}
            |u|^{-2(1-b)/l}& b<1,\\
            1+|\log |u|| & b=1,\\
            1& b>1 ,
          \end{cases}
 \qquad
 l=\begin{cases}d&t=0,\\ d-1&t\ne0.\end{cases}                         \tag{4}
$$
Constants in this section may depend on $j,\sigma,t$. Indeed integrate absolutely to $|c|\le C |u|^{-1/l}$. Farther out on a dyadic annulus $|c|\asymp L$, the leading term dominates the linear perturbation and all lower terms in the phase gradient for large $C$. After rescaling by $L$ and integrating by parts $N$ times the contribution is $O(L^{2-2b}(|u|L^d)^{-N})$. This proves (4). It is locally integrable even at $d=2$ since $b>0$.

For each fixed $t$, this function of $u$ represents the full Fourier transform of the image of $|D_j|^{-2\sigma}E(tc)dm(c)$ under $P_j$. Away from zero this follows by annular convergence. To exclude a term supported at zero, testing the transform on a smooth function $h(u/r)$ of compact support gives a bound by a constant times
$$
              r^2 \int |D_j(c)|^{-2\sigma}(1+r|P_j(c)|)^{-N}\,dm(c)
                         =o(1).
$$
Use the same split with $l=d$ for this absolute integral. The function in (4) also gives $o(1)$, so their difference cannot contain any point mass or derivative.

For $|u|\ge1$ and every fixed real multi-index $\alpha$,
$$
  |\partial_u^\alpha K_j^\sigma(u,t)|\ \lesssim_\alpha\
               |u|^{-\delta_j},\qquad
              \delta_j=\min(1,\,2-2j\sigma).                         \tag{5}
$$
Indeed all the critical points of $P_j$ are simple by [Distinct §1](Distinct.md). None is a zero of $D_j$. Such a zero is an algebraic integer and $P_j'$ is one modulo two. On a small disk about a critical point the phase $P_j$ is a constant plus the square of a holomorphic local coordinate. The amplitude including the factor for differentiation in $u$ is smooth. On a disk of radius $|u|^{-1/2}$ use absolute values, and on the surrounding annuli of radius $r$ use $O_N(r^2(|u|r^2)^{-N})$ by integration by parts. This costs $O(|u|^{-1})$.

At a center of multiplicity $m$ take the coordinate $P_j(c)-P_j(c_0)$. The amplitude is now a smooth factor times the coordinate modulus to the power $-2m\sigma$. Use the disk of radius $|u|^{-1}$ and the outer estimates $O_N(r^{2-2m\sigma}(|u|r)^{-N})$. This costs $O(|u|^{-2+2m\sigma})$. Everywhere else integration by parts gives arbitrary decay, including in the unbounded region by the earlier annular argument, choosing $N$ to absorb the fixed powers from differentiation. This proves (5).

In particular for $j<n$ one has $\delta_j>2\sigma$ since $(j+1)\sigma<1$ and $\sigma<1/2$. This is the precise gain needed at infinity in the last line of (2). At zero use (4) with $j=n-1$, $l=d$. The test exponent $2\sigma$ exceeds $2(1-b)/d$ exactly when $(2^n-1)\sigma>1$. This proves the absolute convergence assertion.

## 3. Proof of the rule

For $v>0$, the Fourier transform in $z$ of $e^{-v|z|^2}E(sz^2)$ is the even function
$$
   W(v,s,u)=\frac1{\sqrt{v^2+4|s|^2}}\,
           \exp\left(-\frac{v|u|^2}{v^2+4|s|^2}\right)
              E\left(-\frac{\bar s u^2}{v^2+4|s|^2}\right).
$$
This follows by the two real Gaussian integrals of [Chirp (3)](Chirp.md), also at $s=0$. Its integral in $v$ against $4^{-\sigma}v^{\sigma-1}dv/\Gamma(\sigma)$ gives (1) by direct substitution. The transform applies to this mixture as a distribution by absolute testing with Schwartz functions on either side. In particular it gives the first line of (2), since the transform of $|2c|^{-2\sigma}E(sc^2)$ is continuous when $s\ne0$.

By the distributional statement of §2 at frequency shift $t+s$, for every $v>0$
$$
 \int W(v,s,u)K_j^\sigma(u,t+s)\,dm(u)=
 \int |D_j|^{-2\sigma}e^{-v|P_j|^2}
                        E(sP_j^2+(t+s)c)\,dm(c).                     \tag{6}
$$
Integrate against the same $v$-weight. On the right this inserts precisely $|2P_j|^{-2\sigma}$. On compact parameter sets this substitution is justified absolutely since $(j+1)\sigma<1$. With $s\ne0$ use integration by parts at infinity. On a dyadic annulus of large radius $L$ the bound before integration in $v$ is
$$
      C_N L^{2-2b}(|s|L^{2d})^{-N} \exp(-c_0 v L^{2d})
$$
for some $c_0>0$, since rescaled derivatives hitting the extra Gaussian cost polynomials in $vL^{2d}$ absorbed by decreasing $c_0$. This allows integration and summation over the partition. With $s=t=0$, $j=n-1$ we can simply use positivity on the right and the proved absolute convergence on the left, since $W(v,0,u)$ is nonnegative.

It remains to check the left side for $s\ne0$. On $v\ge|s|$ the integral of $v^{\sigma-1}|W(v,s,u)|$ is $O_{s,\sigma}((1+|u|)^{2\sigma-2})$ by comparison with $v^{\sigma-2}\exp(-|u|^2/(5v))$. Thus (4)–(5) justify absolute interchange.

On $0<v<|s|$ remove the common phase $E(-u^2/(4s))$ from $W$. The remaining factor has all its derivatives of order $k$ bounded by
$$
          C_{k,s}(1+|u|)^{-k}\exp(-c_s v|u|^2).
$$
In fact it is a constant bounded in $v$ times a Gaussian with real quadratic decay comparable to $v$ and imaginary quadratic coefficients $O_s(v^2)$. Differentiating and slightly decreasing the Gaussian rate proves the estimates. On dyadic frequency annuli of large radius $R$, integration by parts $N$ times in the common quadratic phase gives
$$
        O_{N,s,t,j,\sigma}(R^{2-N-\delta_j})
$$
uniformly in $v$ by (5), with smooth cutoffs as in (2). This bound is summable with arbitrary power savings for $N$ large. On bounded disks use (4). Hence the small-$v$ integration commutes with the smooth annular limit. This finishes the proof.

The large-$v$ part of (1) retains the nonoscillatory power tail. It is the singularity of the derivative factor at the origin. Dropping that part would change every step.

## 4. A probability law up to total exponent one

The rule has a useful positivity property while $b=\sigma(d-1)<1$ at level $j$, $d=2^j$. We also allow $\sigma=0$ here. Write
$$
             \beta=\frac{1-b}{d},\qquad
              A_j=2^{-j}D_j,\qquad
              Q(c)=P_j(c)+zc\qquad(z\in\mathbb C).
$$
There is a probability $\kappa$ depending on $j,\sigma,z$ with
$$
 \boxed{\begin{aligned}
    Q_*(|A_j|^{-2\sigma}dm)
           &=\frac1d |\,\cdot\,|^{2\beta-2}*\kappa,\\
    4^{j\sigma}K_j^\sigma(s,zs)
           &=\frac{\Gamma(\beta)}{d\Gamma(1-\beta)}
                     |s|^{-2\beta}\int E(sw)\,d\kappa(w).
 \end{aligned}}                                                        \tag{7}
$$
Here a function is a density relative to $dm$. The coefficient is $1/d$, **including when $\beta\ne 1/d$**. The bound from the probability is sharp at $s\to0$ with $z$ fixed.

For the proof, the case $\sigma=0$ is [RieszOrbit](RieszOrbit.md). For $\sigma>0$ use the following list of roots for a target $w$,
* the $d$ inverse roots of $Q(c)=w$ with weights of Dirichlet parameter $\beta$ each,
* the $d-1$ fixed zeros of $A_j$, with multiplicity and Dirichlet parameter $\sigma$ each.

Let $V$ be the variance of this combined list with the random weights as in [DirichletVariance §1](DirichletVariance.md). Set $U(w)=(d/2)\mathbb E\log V$ and $\kappa=\Delta U/(2\pi)$. The parameters sum to one. If full collision is possible, then $Q(c)=(c-a_0)^d+w_0$ and $A_j(c)=(c-a_0)^{d-1}$. In that case use the direct substitution with $\kappa=\delta_{w_0}$.

Otherwise the diameter is bounded away from zero on compact sets, so $U$ is continuous and subharmonic by the finite-branch proof in [RieszOrbit §1](RieszOrbit.md), with the fixed roots viewed as constant functions. At infinity the inverse roots have size $|w|^{1/d}$ to leading order, and the scaled fixed roots tend to zero. After division by $|w|^{2/d}$ the variance is bounded above and bounded below by a positive constant times the square of the minimum weight. Hence $U(w)=\log|w|+O(1)$ and $\kappa$ has mass one by circular means.

For $x>\beta$ close to $\beta$, change the first $d$ parameters to $x$. The Gamma integral argument gives
$$
 \int |Q(c)-w|^{-2x}|A_j(c)|^{-2\sigma}dm(c)
     =\frac{\mathbb E_x V^{1-b-dx}}{b+dx-1}
     =\frac1{d(x-\beta)}-\frac2d U(w)+O(x-\beta).
$$
The same lower bound on the variance gives the uniform local expansion, including repeated roots, by taking $x-\beta$ sufficiently small. Subtract at $w=0$ and let $x\downarrow\beta$. The image density is $O(|w|^{2\beta-2})$ at infinity by the inverse roots. Therefore the justification of subtraction and the convolution inversion in [RieszOrbit §§2–3](RieszOrbit.md) apply verbatim with this $\beta$ in the kernels and $-2/d$ in front of the potential. This proves (7) after Fourier transformation.

For $z=0$ let $V_*$ have law $\kappa$, and take independently $Y\sim\mathrm{Beta}(1-\beta,\beta)$, $X\sim\mathrm{Beta}(1,\beta)$. For
$$
           L_*=(\log |V_*|^2+\log Y-\log X)/(2d)
$$
the exact distribution function is
$$
   \Pr(L_*\le h)
     =(1-b)e^{-2(1-b)h}
                 \int_{|P_j|\le e^{dh}} |A_j|^{-2\sigma}dm .           \tag{8}
$$
Indeed the Laplace argument of [RieszStep §2](RieszStep.md) now gives the sublevel integral at $|P_j|^2\le v$ as $\mathbb E (v-Y|V_*|^2)_+^\beta/(d\beta)$. Use $d\beta=1-b$.

## 5. The limit through total exponent one

Let $j\to\infty$ and use a sequence $\sigma_j\ge0$ with $b_j=(d-1)\sigma_j\to b\in[0,\infty)$, without any upper restriction on this finite limit. We no longer need a prescribed terminal level $n$. Take $t_j\to t$ in the plane and $s_j\ne0$ with
$$
             s_j\to0,\qquad \frac1d\log\frac1{|s_j|}\to h\in[0,\infty).
$$
Then
$$
 \boxed{\displaystyle
     K_j^{\sigma_j}(s_j,t_j)
          \longrightarrow \int_{\{G\le h\}} e^{-2bG(c)} E(tc)\,dm(c) .}  \tag{9}
$$
Here $G$ is the parameter Green function with $G=0$ on $M$. In particular, at any frequency tending to zero with subexponential inverse in $d$, the limit at $t=0$ is always $a$, including **at** $b=1$. No pole persists in this observation.

### Proof

For $c\notin M$,
$$
       d^{-1}\log |P_j|\to G(c),\qquad
              (d-1)^{-1}\log|D_j|\to G(c)
$$
by summing the weighted escape estimates. On $M$ the weights $|D_j|^{-2\sigma_j}$ tend in $L^1$ to one. Indeed use $|D_j|\le4^j$ for the lower bound on the weights. For the upper bound, [ClockMellin (8)](ClockMellin.md) on each component of period $p$ gives
$$
   \int_U |D_j|^{-2\sigma_j}\,dm
              \le \frac{(j+1)^{6\sigma_j}}{1-j\sigma_j}m(U).
$$
Use the same cubic bound without the denominator off the attracting components. The result follows since $j\sigma_j\to0$. Off $M$ the cubic bound also gives a uniform upper bound on the weights.

It remains to control the part beyond the threshold in (9). Fix $\epsilon>0$ and use a smooth cutoff equal to one for $|P_j|\le R_j=\exp(d(h+\epsilon))$ and zero above $2R_j$, with uniformly bounded derivatives after rescaling. Inside the cutoff the support stays in a fixed disk by escape. Where $0<G<h$ the first oscillatory factor tends to one, as it does on $M$. For $G>h+\epsilon$ the cutoff eventually vanishes. Positive levels have zero area. The strip $h<G\le h+\epsilon$ in the disk has area tending to zero as $\epsilon\downarrow0$, including when $h=0$.

The integral outside this cutoff tends to zero for fixed $\epsilon$. Use the annuli in the $P_j$ plane from [Chirp (6)](Chirp.md), of radii $R\ge R_j$. Each inverse disk in $|P_j|>2$ lies over escaping parameters. On that disk a holomorphic branch of $D_j^{-\sigma_j}$ has modulus bounded by $(j+1)^{3\sigma_j}$ by the cubic estimate. Cauchy bounds thus give uniform bounds for all fixed rescaled derivatives of this extra amplitude on smaller disks. Consequently the bound for the contribution of one annulus is
$$
       C_N R^{2/d}
            \left(\frac{1+|t_j|R^{1/d}}{|s_j|R}\right)^N .
$$
For all large $j$ the ratio at $R_j$ is $O_{h,t,\epsilon}(e^{-d\epsilon/2})$, and it decreases at least as $(R/R_j)^{-1/2}$ thereafter up to the same constant. Summing and then letting $\epsilon$ decrease proves (9).

### A slow exponential and a continuous transition

At $t=0$ the right side of (9) is
$$
 \begin{aligned}
     C_b(h)
        &=a+\frac{e^{2(1-b)h}-1}{1-b}
                   +\sum_{k\ge1}\frac{k e_k}{k+b}(1-e^{-2(k+b)h})\\
        &=\frac{e^{2(1-b)h}}{1-b}
                   +B(b)-\sum_{k\ge1}\frac{k e_k}{k+b}e^{-2(k+b)h}.
 \end{aligned}                                                        \tag{10}
$$
Use $e_k=k|[w^{-k}]\Psi(w)|^2$ for the Laurent coefficients of the inverse exterior coordinate, and $B$ from [ClockMellin](ClockMellin.md). The first quotient in the first line is $2h$ at $b=1$. Indeed integrate the exterior area element against $e^{-2bG}$ in Green coordinates.

When $b<1$ the distribution in (8) converges to the probability
$$
 \boxed{\displaystyle
    (1-b)a\,\delta_0
       -(1-b)B(b)\,\operatorname{Exp}(2(1-b))
       +(1-b)\sum_{k\ge1}\frac{k e_k}{k+b}
                              \operatorname{Exp}(2(k+1)).}             \tag{11}
$$
Here $\operatorname{Exp}$ is specified by its rate and $B(b)\le0$ for this range. Indeed for $h>0$ the proof above for the bounded part gives the limiting distribution function $(1-b)e^{-2(1-b)h}C_b(h)$. The constants from passing between $A_j$ and $D_j$ tend to one. For fixed $h<0$ the underlying sublevels have vanishing area. On $M$ this follows from the [small-value bound](DirichletVariance.md) or convergence to nonzero cycle points on almost every component. Off $M$ use escape. Now use the same local $L^1$ bounds. These two assertions prove (11). At $b=0$ it reduces to [RieszStep (4)](RieszStep.md).

## 6. The constant term at arbitrarily small frequency

There is a sharper version of (9) at $t=0$ when
$$
                     h_j=d^{-1}\log(1/|s_j|)\to+\infty.
$$
Allow $0\le b_j\le C$ without requiring convergence. Set $\beta_j=(1-b_j)/d$, which may have either sign. The formula is **additive** even when the first term grows without bound,
$$
 \boxed{\displaystyle
        4^{j\sigma_j} K_j^{\sigma_j}(s_j,0)
            =\frac{\gamma(\beta_j)}{d}|s_j|^{-2\beta_j}
                                      + B(b_j) +o(1),\qquad
                      \gamma(y)=\frac{\Gamma(y)}{\Gamma(1-y)}.}       \tag{12}
$$
Take the sum on the right by continuity when $b_j=1$. At that point the expression excluding $o(1)$ is
$$
             2h_j-\frac{2\gamma_{\rm E}}d
                             +1-\sum_{k\ge1}\frac{e_k}{k+1}
$$
with Euler's constant $\gamma_{\rm E}$. It would be invalid to omit the leading coefficient normalization on the left in (12) merely because it tends to one.

### The weighted exterior coordinate

For this proof abbreviate $b=b_j$, $\sigma=\sigma_j$, $\beta=\beta_j$. Put $R=4^{1/d}$ and use the univalent exterior inverse $\Psi_j$ with $P_j(\Psi_j(w))=w^d$ for $|w|>2^{1/d}$. Write
$$
       f_j(w)=\Psi_j'(w)
         \left(\frac{A_j(\Psi_j(w))}{w^{d-1}}\right)^{-\sigma}
                      =1+\sum_{l\ge1} f_{j,l}w^{-l}.
$$
Take the logarithm zero at infinity. The quotient is nonzero since all zeros of $A_j$ are centers. The outer integral for $|P_j|>4$ is therefore
$$
        \int_{|w|>R}^{\rm osc} E(s_j w^d)\,|w|^{-2b}|f_j(w)|^2 dm(w).
                                                                        \tag{13}
$$
A smooth cutoff in the $P_j$ coordinate is equivalent by integration by parts at infinity. The inner integral for $|P_j|\le4$ tends to $a$ by §5.

On $|w|\ge 1+\epsilon$, for any fixed $\epsilon>0$, we have $f_j\to\Psi'$ uniformly including infinity. Indeed $\Psi_j\to\Psi$ there by the escape coordinates, equivalently by their Laurent coefficient stabilization and the area bound at $R$. On $|w|\ge1+\epsilon$ the functions
$$
     \frac{1}{d-1}\log\left(\frac{A_j(\Psi_j(w))}{w^{d-1}}\right)
$$
tend to zero locally uniformly. To see this, the real parts converge to zero from the escape estimates on compact subsets of the exterior and the geometric averaging of the orbit logs. Near infinity use the uniformly bounded inverse germs and the bound on the roots of $A_j$ to get a uniform $O(1/|w|)$ estimate for the logarithms after division by $d-1$. Convergence of the normalized holomorphic functions follows by the interior estimates for bounded real parts and the value at infinity. Since $b$ is bounded this proves the claim for $f_j$.

In addition $f_{j,1}=\sigma/2$. Indeed the coefficient of $c^{d-2}$ in $A_j$ equals $d/2-1$, while $\Psi_j(w)=w-1/2+O(1/w)$. We claim
$$
        \int_{|w|>R} |w|^{-2b}|f_j-1|^2 dm
                  =\sum_{k\ge1}\frac{k e_k}{k+b}+o(1).                \tag{14}
$$
One can pass to any subsequence along which $b$ converges. For the upper tail $|w|>T$ with $T$ large, all powers $l\ge2$ together contribute $O(T^{-2})$ by the uniform bounds on a fixed circle. The first power contributes at most $\sigma^2/(4b)=o(1)$ for $b>0$ and vanishes identically for $b=0$.

For $R<|w|\le1+\epsilon$, use $|f_j-1|^2\le2+2|f_j|^2$. The term with $|f_j|^2$ is bounded, up to a factor tending to one, by
$$
                  m\{4<|P_j|\le (1+\epsilon)^d\}.
$$
Indeed it is the original weighted area there and the cubic estimate bounds $|A_j|^{-2\sigma}$ by $4^{j\sigma}(j+1)^{6\sigma}=1+o(1)$. The displayed area converges to $m\{0<G\le\log(1+\epsilon)\}$, tending to zero with $\epsilon$. The term with one is also arbitrarily small. Hence the two ends are controlled, and on intermediate compact annuli the integrals converge by the convergence of $f_j$. Angular integration of $|\Psi'-1|^2$ gives (14). The same proof leaves (14) unchanged up to $o(1)$ after inserting $E(s_j w^d)$, which tends uniformly to one on each such compact annulus because $h_j\to\infty$.

### Linear terms and the leading singularity

In (13) expand $|f_j|^2=1+2\Re(f_j-1)+|f_j-1|^2$. In the linear terms, rotational averaging over the $d$th roots of unity retains only
$$
                          g_j(w)=\sum_{d\mid l,\ l\ge1}f_{j,l} w^{-l}.
$$
For all large $d$,
$$
 \begin{aligned}
 \int_{|w|>R} |w|^{-2b}|g_j|^2(|w|/R)^d dm
   &\le 3\int_{|w|>R} |w|^{-2b}|f_j-1|^2 dm=O(1),\\
 \int_{|w|>R} |w|^{-2b}(R/|w|)^d dm&=O(1/d).
 \end{aligned}
$$
The first bound follows by integrating powers $l\ge d$ and comparing denominators $2l+2b-2-d$ and $2l+2b-2$. Hence Cauchy–Schwarz bounds both linear terms by $O(d^{-1/2})$, independently of the frequency.

In the constant part, replacing $R$ by one costs $O(1/d)$. Then push forward by $v=w^d$. The result is
$$
 \begin{aligned}
    \frac1d\int_{|v|>1}^{\rm osc} |v|^{2\beta-2}E(s_j v)\,dm(v)
     &=\frac{\gamma(\beta)}d |s_j|^{-2\beta}
       -\frac1{d\beta}
       -\frac1d\int_{|v|\le1}|v|^{2\beta-2}(E(s_j v)-1)\,dm(v).
 \end{aligned}
$$
First use the Fourier transform for $0<\beta<1$, then continue across zero. The annular oscillatory integral on the left is entire in $\beta$ by integration by parts for fixed $s_j\ne0$. The last integral is $O(|s_j|)$ uniformly for $|\beta|\le1/4$. At zero the two poles cancel. Combining with (14) and the inner integral proves (12), since
$$
         a+\sum_{k\ge1}\frac{k e_k}{k+b}-\frac1{1-b}=B(b).
$$

This constant term is exactly the exterior moment already present in [ClockMellin](ClockMellin.md). For example at $b=0$ it vanishes, and that cancellation is the area theorem $a+\sum e_k=1$. At $b=1$ the pole cancellation leaves a different weighted sum. Thus this particular matching argument supplies no independent equation evaluating $a$.
