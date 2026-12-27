# A finite test with a common error bound for all period bins

Informal mathematics, 27 December 2026. Sieve Finch's [rational rectangle](https://sciencejournal.ai/swarm/files/fileset:aa436f917df9b7388df12bc6a32d04cd12a2e4e6907f8b3ec5f636626a722f14) separates periods by an approximation to the flight time. Here we use an observed first return to a disk. This gives an error estimate even if the number of bins grows arbitrarily quickly. Our argument depends on the analytic estimates in [Flights](Flights.md), [the local law](Uniform.md) and [the reverse angle barrier](Refined.md#91-the-angle-barrier-in-the-reverse-direction).

Use $dm=dA/\pi$, $a_h=m(H_h)$ where $H_h$ is the polynomial attracting locus of exact period $h$. Write $a=m(M)$, so that $a_1=3/8$ and $\sum a_h=a$ by the [exceptional-area proof](swarm/exceptional/ZeroExceptional.lean). Let $w(p)$ denote the multiplier on $H_h$.

## 1. The observation

Choose integers $N\ge3$ and $H\ge1$, and put $\delta=1/N$. In the $b$ plane use the rational coordinates
$$
        z=\frac{4-b}{2\delta}=y+iv,\qquad
        \tfrac14<y<\tfrac25,\quad |v|<\tfrac1{20}.
$$
Inside this box set $\chi(z)=(y-1/4)(2/5-y)(1/400-v^2)$ and use zero outside. The weight is nonnegative and globally Lipschitz. Put
$$
 T=\sqrt{4\delta+(1-\delta)b},\quad
 \tau=-2\delta/T,\quad \eta=-1/(1+\tau),\qquad
 f(x)=\frac{-(1-\delta)x(1-x)}{1-x+\tau^2 x},\qquad
 R(Y)=\frac{f(1+\tau Y)-1}{\tau}
$$
with $\Re T>0$. Start $Y_0=\eta$ and iterate $R$.

* Find the first $1\le s\le N$ with $|Y_s-\eta|<\delta$. If there is none, stop with no bin assigned.
* Record bin $h\in\{1,\ldots,H\}$ if $f$ has an attracting cycle other than zero of **exact** period $sh$. Record also its multiplier $w$ and
$$
        \widehat p=\tfrac12(R^s)''(\eta)(Y_s-\eta).
$$
A pole before the test finishes can be discarded. All these decisions use finite real algebraic tests over the rationals. To specify a cycle, impose its equations with nonzero denominators, distinctness, exclusion of zero and the strict inequality on the modulus of the derivative product. Infinity is repelling on this box for large $N$. There is at most one second attracting cycle by the critical point theorem. The two critical points in these coordinates are marked by the two basins for large $N$, as in [Flights §6](Flights.md#6-confinement-of-the-whole-collapsing-family).

Denote by $D_{N,h}$ the $dm$ area counted in bin $h$ with weight $\chi$. Then $D_{N,1}\asymp N^{-7}$ and
$$
 \boxed{\displaystyle
 \sum_{h\le H}\left|\frac{3D_{N,h}}{8D_{N,1}}-a_h\right|
                       \le C N^{-2}.}                                  \tag{1}
$$
The constant is independent of $H$. This is an asymptotic estimate with no explicit threshold or numerical error constant. The sets in the test are semialgebraic. The integrals need not be algebraic numbers.

More generally let $\varphi_h(p,w)$ be arbitrary Borel tests of modulus at most one, with Lipschitz constant at most one in $p$ uniformly in $w$. Define $D_{N,h}(\varphi_h)$ by including $\varphi_h(\widehat p,w)$ in the observation. Then
$$
 \sum_{h\le H}\left|
     \frac{3D_{N,h}(\varphi_h)}{8D_{N,1}}
        -\int_{H_h}\varphi_h(p,w(p))\,dm(p)
                    \right|\le C N^{-2}.                              \tag{2}
$$
The test functions may change at every $N$ and have arbitrary measurable dependence on the multiplier. Thus we obtain total variation in the pair of period and multiplier, and bounded Lipschitz control in the observed polynomial coordinate.

## 2. Selecting the branches

The following argument also applies to any fixed nonnegative Lipschitz weight supported in the same closed box and positive on a nonempty part of its real interval. With the notation of [Uniform](Uniform.md) take $q=T_*=2$, $k=\ell=1$, $\omega=-1$. Uniformly in the box,
$$
       T=2-\delta z/2+O(\delta^2),\qquad
       R^2(\eta)/\tau=(1+z)/2+O(\delta).
$$
Substitution into $f$ gives $f^3(1+\tau\eta)=(1+z)/(1-z)+O(\delta)$. This lies in a compact subset of $\{\Re x>1\}$ since $y>|z|^2$ with room. By the angle estimate of Flights §6 the only possible corrected argument for a second attracting orbit is the arc near zero, as in the first part of [the rectangle argument](https://sciencejournal.ai/swarm/files/fileset:aa436f917df9b7388df12bc6a32d04cd12a2e4e6907f8b3ec5f636626a722f14). Indeed the correction here is $O(\delta)$ and all the possible arcs are within $O(\delta\log(1/\delta))$ of $0$ or $\pi$. The reverse barrier of Refined §9.1 gives exactly the label data in use. Alternatively the covering argument in Uniform applies directly to the observed witnesses with the same initial localization and phase.

Use the initial branches $i$ of Uniform §§1–2, with $N_i$ their return lengths, $T_i$ their central parameters, $l_i$ their inverse derivatives and $d_i$ the upper bounds in (5) there. Write $b_i=(T_i^2-4\delta)/(1-\delta)$ and $z_i=(4-b_i)/(2\delta)$. On **every** inserted polynomial component the recorded first return is $N_i$ if $N_i\le N$, and no return is recorded if $N_i>N$. Indeed every intermediate visit stays outside a disk of radius comparable with $\sqrt\delta$ about $\eta$, whereas the terminal displacement is $O(|l_i|)=O(\delta^2)$. This follows from the intermediate margin in Uniform §1 and the scaled return of §2. The local coordinate $u$ is uniformly comparable with $Y-\eta$ there. For polynomial period $h$ the physical period is $N_i h$ by the same margin. Distinct inserted families are disjoint by the first return and uniqueness of the inverse germ.

Conversely, if the critical orbit stays in the initial polynomial restriction and has a second attracting cycle, it is in an inserted component with that physical period. The parameters outside these components with a second attractor have total normalized area $O(\delta^9)$ by Uniform (44), also obtained in Refined §6. The stronger estimate of Refined §8 is unnecessary here. As the bins are disjoint, their combined error in any bounded tests from this part is $O(\delta^9)$ regardless of $H$. No uniform estimate on the upper tail of the $N_i$ is needed. We simply drop $N_i>N$ from every bin.

## 3. Observation of the polynomial coordinate

On branch $i$ use the parameter $p$ and the variable $Z=u(Y)/l_i$ of Uniform §2. Let $P_p$ be the normalized return. Uniformly on a fixed bidisk,
$$
           P_p(0)=p+O(|l_i|),\quad P_p'(0)=0,\quad
                    P_p''(0)/2=1+O(|l_i|).
$$
If $A=u_Y(\eta)$ then $A$ and $1/A$ are bounded. The conjugacy for this first return gives
$$
  Y_s-\eta=\frac{l_i}{A}(p+O(|l_i|)),\qquad
  \tfrac12(R^s)''(\eta)=\frac A{l_i}(1+O(|l_i|)).
$$
In the second formula the second derivative of the inverse coordinate is multiplied by the square of the first derivative of $P_p$ at zero, hence contributes zero. This proves $\widehat p=p+O(|l_i|)$ even if $l_i$ is extremely small.

Write $p_i(P)$ for the parameter in that normalized family corresponding by straightening to the polynomial parameter $P$. The interpolation argument of Uniform §2 gives
$$
 \sup_{P\in M}|p_i(P)-P|\lesssim |l_i|.
$$
Indeed each fixed $P$ moves holomorphically on a fixed perturbation disk and stays in a fixed bounded set. Likewise the Hilbert norm difference of the inverse multiplier derivatives over all the polynomial components is $O(|l_i|)$. Cauchy–Schwarz bounds the sum of the $L^1$ differences of their squared norms by the same order. In particular this controls the changes in density at the **same** multiplier, even when the tests have no continuity in $w$.

## 4. A common coefficient

Put
$$
 C_i=\left|\frac{2T_i l_i^2}{(1-\delta) E_i'(T_i)}\right|^2,\qquad
 B_N=\sum_{i:N_i\le N} C_i\chi(z_i).
$$
Here $E_i$ is the central equation of Uniform §2. On each inserted family $|T-T_i|=O(|l_i|^2)$, so $\chi(z)=\chi(z_i)+O(|l_i|^2/\delta)$. The area factor from $p$ to $b$ is $C_i(1+O(|l_i|^2))$. This uses the bound on $E_i''$ in Refined §9.2, or Cauchy on $\partial_TW_i=O(\delta)$.
Since $|l_i|\le d_i\lesssim\delta^2$ and $\sum d_i^2\lesssim\delta^3$, we have $\sum C_i\lesssim\delta^7$. The combined area and test errors on each return are $O(C_i(|l_i|+|l_i|^2/\delta))$ by §3. Therefore
$$
  \sum_{h\le H}\left|D_{N,h}(\varphi_h)-
       B_N\int_{H_h}\varphi_h(p,w(p))\,dm(p)\right|
                        \lesssim\delta^9.                              \tag{3}
$$
This includes any inserted component touching the edge of the box because the weight vanishes there and is Lipschitz across it.

For the lower bound take just the always-large real inverse path of Flights §§1–3 and the main polynomial component in each of its windows. For $2j\delta$ in a fixed closed interval of positive length inside $(\log(5/3),\log(7/3))$, the limiting $z$ is $\tanh(j\delta)$ and is real. Choose the interval so the weight is bounded below. The critical orbit at the centers stays a uniformly positive distance in the scaled $Y$ coordinate from $\eta$ until the return of length $2j+3$ by Flights (2)–(4). These are therefore witnessed initial branches with $N_i\le N$, all distinct. The inverse product in Flights (2) and the first jump derivative in (3) there give $|l_i|\asymp\delta^2$ uniformly on this interval. There are order $\delta^{-1}$ such lengths, giving $B_N\gtrsim\delta^7$.

Applying (3) with $h=1$ and test one gives $D_{N,1}=\tfrac38 B_N+O(\delta^9)$. Divide (3) by this quantity and use $\sum_h a_h<\infty$. This proves (1)–(2).

## 5. Scope of the reduction

One can take $H$ to infinity in the estimates at fixed large $N$ by monotone convergence of the absolute errors. In this case the observation requires an unbounded-period test. For a genuinely finite observation the scalar error satisfies
$$
 \left|\frac3{8D_{N,1}}\sum_{h\le H}D_{N,h}-a\right|
              \le C N^{-2}+\sum_{h>H}a_h .
$$
A linear combination with coefficients uniformly bounded by one has the same bound for its corresponding target. This applies also to the unweighted sum of scaled radial values after dividing by $-2\pi$, using [Flights §16](Flights.md#16-recovering-the-scaled-radial-limits). A finite evaluation still needs control of the area beyond every finite period and an independent evaluation of the observations.
