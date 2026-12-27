# The negative tip is seen by the boundary potential

Informal mathematics, December 27, 2026. Write $dm=dA/\pi$, $M$ for the Mandelbrot set, $\Psi$ for the inverse exterior map, and $\mu$ for harmonic measure from infinity. With $X$ as in [ExteriorTrace](ExteriorTrace.md), put
$$
                    X(c)=\int_M |c-x|^{-2}\,dm(x).
$$
We show that $X(-2)$ belongs to the essential range of $X$ under $\mu$. More precisely, let $\nu_h$ be harmonic measure with pole $\Psi(-e^h)$, $h>0$. Then
$$
  \boxed{\quad X(-2)<\infty,\qquad
       X(c)\longrightarrow X(-2)\quad
                \text{in probability for }c\sim\nu_h,\ h\downarrow0.\quad}       \tag{1}
$$
In particular $\mathop{\rm ess\,inf}_\mu X\le X(-2)$. This matters to [the exponential decay rate](SparseRate.md). Proving a global minimum at $-2$ would now identify that rate. We do not assume the minimum is there.

The issue in (1) is that the kernel is singular near **each moving point** $c$. Small area near $-2$ alone would not control the integral. We prove a uniform area bound at every scale around a set of parameters whose $\nu_h$-probability tends to one. We do not use boundary nullity, local connectivity or the general measurable depth theorem for this.

## 1. Two orbit estimates

Use
$$
 \begin{gathered}
   f_c(z)=z^2+c,\qquad P_0(c)=c,\quad P_{j+1}=P_j^2+c,\\
   D_j(c)=(f_c^j)'(c)=\prod_{i<j} 2P_i(c),\qquad
                    T_j(c)=\sum_{i=0}^j D_i(c)^{-1}.
 \end{gathered}
$$
In particular $P'_j=D_j T_j$ when no denominator is zero. We claim that for an absolute $\tau>0$ and **each** sufficiently small $\sigma>0$, with probability $1-o(1)$ under $\nu_h$,
$$
       |D_j(c)|\ge 2^{\tau j},\qquad |P_j(c)|\ge 2^{-\sigma j}
                    \qquad\text{for all } j\ge0 .                  \tag{2}
$$
At $j=0$ the first inequality is equality. The second holds for parameters near $-2$.

Take $n=\lfloor\log_2(1/h)\rfloor$. In the angular variable $u$ on the circle, $c=\Psi(u)$ almost everywhere. Write $d\omega$ for normalized angular measure. Harmonic measure $\nu_h$ is represented by the Poisson density
$$
           \frac{1-e^{-2h}}{|u+e^{-h}|^2}\le C2^n
$$
against $d\omega$. We write $\mathbb E_h$ for expectation in either representation and put $p=\Psi(-e^h)<-2$. Harmonic extension of $\Psi(w)-w$ gives
$$
     \mathbb E_h c=p+e^h-e^{-h},\qquad
     \mathbb E_h |c+2|^2\le 4\mathbb E_h(2+\Re c)=O(h).
$$
Here $|c|\le2$ on the boundary. Hence $|c+2|\le 2^{-n/4}$ with probability tending to one.

## 2. All times follow the real model in mean square

For $j\ge1$, $d=2^j$, we have
$$
       P_j(\Psi(w))=w^d+E_j(w),\qquad
       |E_j(w)|\le3,\qquad E_j(w)=O_j(w^{1-d}).
$$
The gap at infinity follows from the Böttcher product as in [DyadicEnergy](DyadicEnergy.md#3-the-contradiction), and the bound follows by the maximum principle using $|P_j|\le2$ on $M$. Put
$$
            Y_j(w)=P_j(\Psi(w))-w^d-w^{-d},\qquad t=-2-p .
$$
At the real pole $w=-e^h$ the quantities $P_j(p)$ and $2\cosh(dh)$ are both at least two. Their difference $y_j=Y_j(-e^h)$ satisfies
$$
               y_j=\frac{y_{j+1}+t}{P_j(p)+2\cosh(dh)} .
$$
Since $|y_j|\le4$, iterating this identity gives $|y_j|\le t/3$. Also $0<t\le 2\sinh h$ by §1.

For $c\in M$, every point $z$ of the filled Julia set $K_c$ has
$|\Im z|\le C |c+2|^{1/2}$. Indeed the dynamical Green function $g_{-2}$ is $1/2$-Hölder on bounded disks by the Joukowski formula. This follows directly by pairing the two square roots in $(z\pm\sqrt{z^2-4})/2$ and using the larger modulus, at least one. Therefore $g_{-2}(f_c(z))=2g_{-2}(z)+O(|c+2|^{1/2})$. Iteration gives $g_{-2}(z)\le C|c+2|^{1/2}$ on $K_c$, and $|\Im z|\le 2\sinh g_{-2}(z)$.

Now $Y_j$ is bounded analytic on the exterior, and $\Im Y_j(u)=\Im P_j(c)$ at its boundary. Poisson extension of $Y_j^2$ gives
$$
     \mathbb E_h |Y_j(u)|^2=2\mathbb E_h (\Im Y_j(u))^2+y_j^2
                         \le C h^{1/2} \qquad (j\ge1).              \tag{3}
$$
The variable $u^d$ has Poisson law with real pole of modulus $e^{-dh}$ in the disk, by Fourier moments. Its density is uniformly bounded where $|\Re u^d|\le1/2$. Thus for $0<R<1/2$,
$$
      \nu_h\{|P_j(c)|<R\}\le C(R+h^{1/2}/R^2)                       \tag{4}
$$
by (3) and Chebyshev's inequality. This bound is uniform in $j$. It will serve up to any fixed multiple of $n$.

## 3. A test for large times

We first recall a uniform regularity fact. On each bounded set of pairs $(c,z)$ the dynamical Green function $g_c(z)=\lim 2^{-i}\log^+|f_c^i(z)|$ is jointly Hölder for some exponent $\gamma>0$. To see this, telescope using $\log^+|z^2+c|-2\log^+|z|$, a bounded Lipschitz function on the product of a bounded parameter disk with the sphere in its spherical metric. Near infinity use $\log|1+c/z^2|$. The map $(c,z)\mapsto(c,f_c(z))$ has a common Lipschitz bound $L$ there. Summing $C 2^{-i}\min(1,L^i d)$ at initial distance $d$ gives the result for $0<\gamma<1$ with $L^\gamma<2$.

It follows that
$$
                   \mu\{|P_i|<R\}\le C R^\gamma .                  \tag{5}
$$
Here is the [Jensen argument](MarkedStability.md#individual-orbit-points-seldom-approach-zero). Let $G(b)=g_b(b)$, $R<1/4$. For $|y|=2R$ each root $b$ of $P_i(b)=y$ satisfies $|b|\le2$ by escape, and
$$
             2^i G(b)=g_b(y)\le G(b)/2+C R^\gamma .
$$
On the level $c'=\Psi(e^\ell u)$, $\ell>0$, the angular mean of $\log|c'-b|$ is $\max(\ell,G(b))$ by Jensen's formula. Factor $P_i-y$ and subtract the formula for $P_i$, whose roots all have $G=0$. Averaging in $y$ around the circle gives
$$
       \int \log^+(2R/|P_i(c')|)\,d\omega
        = \mathop{\rm avg}_{|y|=2R}\sum_{P_i(b)=y}(G(b)-\ell)_+
                      \le C R^\gamma .
$$
All logarithms are integrable in these averages by subtraction from a common upper bound. Let $\ell\downarrow0$ and use Fatou to prove (5).

For $l=\lfloor15j/16\rfloor$, consider the possibility that the first failure of $|D_i(c)|\ge 2^{i/20}$ is at $i=l$. We show its $\mu$-probability is at most $C 2^{-\beta j}$ for some $\beta>0$. This will be used after excluding all early failures separately.
Let $v=e^{2^{-j}}u$ and $c'=\Psi(v)$. The bound
$$
                \int|P_i(c')-P_i(c)|^2d\omega\le C2^{i-j}
                                \qquad (i\le j)
$$
follows by Parseval. The positive power costs $O(2^{2(i-j)})$. On the negative side the sum of frequency times squared coefficient modulus is at most $2^i$ by Green's formula on filled equipotentials. Each multiplier difference satisfies $(1-e^{-k2^{-j}})^2\le k2^{-j}$. This includes $i=0$, allowing a constant term.

By the last bound and (5), outside a set of measure $O(2^{-\beta' j})$ for some $\beta'>0$, all $i<l$ have $|P_i(c)|\ge2^{-j/128}$ and $|P_i(c')-P_i(c)|\le2^{-j/64}$. Thus $D_i(c)/D_i(c')=1+o(1)$ simultaneously for $i\le l$.

By the exterior area theorem and Parseval, $\int|\Psi'(v)|^2d\omega\le C 2^j$, so we may assume $|\Psi'(v)|\le2^{2j/3}$ outside another exponentially small set. The term $w^{2^j}$ in §2 has derivative of modulus $(e+o(1))2^j$ at $v$. The error derivative has modulus at most $3/(|v|^2-1)\le(3/2)2^j$ by Schwarz–Pick. Hence $|P'_j(c')|\ge c_0 2^{j/3}$ with $c_0>0$.

If the first failure were at $l$, the comparison would give $|D_l(c')|\le 2\cdot 2^{l/20}$ and $\sum_{i<l}|D_i(c')|^{-1}\le C$. Thus $|P'_l(c')|\le 1+C 2^{l/20}$. Since $|2P_i(c')|\le2(e+3)<12$ through time $j$, the derivative recurrence would give
$$
       |P'_j(c')|\le C 12^{j-l}2^{l/20}=o(2^{j/3}),
$$
a contradiction. Every positive $l$ occurs, so the required exponential bound follows.

Fix $\tau=1/20$ and $0<\sigma<1$. Choose $C_0$ so large that $C_0\min(\beta,\gamma\sigma)>2$. Sum the first-failure bounds and (5) with $R=2^{-\sigma i}$ over $l,i\ge C_0 n$. By the density bound in §1 the $\nu_h$-probability that any such event occurs is $O(2^{-n})$.

## 4. The early times near the tip

Take $\alpha<\min(1/16,\sigma/20)$ positive. By §1 and (4) we may require
$$
     |c+2|\le2^{-n/4},\qquad |P_i(c)|\ge 2^{-\alpha n}
                              \quad(1\le i\le C_0 n).
$$
This costs only $O(2^{-\kappa n})$ probability for some $\kappa>0$, by a union bound. For $i\le n/10$, comparison with $P_i(-2)$ costs at most $C4^i |c+2|=o(1)$ since both orbits stay in the disk of radius two. Hence $|P_i(c)|\ge1$ there, and for $n/10<i\le C_0 n$ the displayed bound implies the required slow recurrence in (2).

Let $b_c$ be the fixed point close to two. Then $|c+b_c|\le C2^{-n/4}$, and for $\Delta(z)=|z^2-b_c^2|^{1/2}$ the exact identity is
$$
        \Delta(f_c(z))=\Delta(z)|z^2+c+b_c|^{1/2}.
$$
Excluding the single parameter $-2$, $\Delta(c)>0$ and $\Delta(c)\le C2^{-n/8}$. For $1\le i\le C_0 n$ we have
$$
        |P_i+b_c|\ge |P_{i-1}|^2-|c+b_c|
                                     \ge t_n:=2^{-2\alpha n}/2 .
$$
Furthermore $|P_1-b_c|=\Delta(c)^2$, and $|P_i-b_c|\ge\Delta(c)^2$ inductively for $i\ge1$ through these times. Indeed
$|P_{i+1}-b_c|=|P_i-b_c|\,|P_i+b_c|$, and if the second factor is below one, the first exceeds two, giving a product at least $2t_n>\Delta(c)^2$. In particular $\Delta(P_i)\ge\Delta(c)$, considering again which factor is below one.

It follows that
$$
    |D_l(c)|=\frac{\Delta(P_l)}{\Delta(c)}
       \prod_{i<l}\frac{2|P_i|}{|P_i^2+c+b_c|^{1/2}}
       \ \ge\ (2-o(1))^l\qquad (l\le C_0 n)
$$
because $|c+b_c|/|P_i|^2=o(1)$ uniformly. At $-2$ the conclusion holds directly. This and §3 prove (2), with failure probability $O(2^{-\kappa n})$ for some $\kappa>0$ depending on $\sigma$.

## 5. A contracting density for dynamical area

Assume (2) and take $c\in M$ close to $-2$. Fix $2^{-\tau}<\rho<1$. We have uniformly
$$
                 \sum_{j\ge1}\frac{\rho^{-j}}{|D_j(c)|}\le q<1       \tag{6}
$$
for $c$ sufficiently close to $-2$, since the terms have a summable majorant and the sum at $-2$ is $1/(4\rho-1)<1$. In particular $1-q\le|T_i|\le1+q$ for all $i$. Define the nonnegative density
$$
         V(z)=\sum_{j\ge0}\frac{\rho^{-j}}{|D_j(c)|\,|z-P_j(c)|}
$$
and the planar transfer operator
$$
              \mathcal L v(z)=\sum_{u^2+c=z}\frac{v(u)}{4|u|^2}.
$$
We claim $\mathcal L V\le\rho V$ almost everywhere. The key point for $x\ne0$ is
$$
    \mathcal L(|\cdot-x|^{-1})(z)
       \le\frac1{2|x|}
               \left(\frac1{|z-c|}+\frac1{|z-f_c(x)|}\right).        \tag{7}
$$
Writing $u^2=z-c$, the left side is $(|u-x|+|u+x|)/(4|u|^2 |u^2-x^2|)$. With $S=|u|^2+|u^2-x^2|\ge |x|^2$, the numerator squared equals $2(S+|x|^2)\le4S$, giving (7). Summing yields the claim since the shifted terms give $\rho(V-1/|z-c|)$ and the terms at $c$ give at most $q\rho/|z-c|$.

For the dynamical Green function this proves
$$
      m\{z:g_c(z)\le t\}\le C t^\beta,\qquad
                 \beta=-\log_2\rho>0,\quad 0<t<1.                  \tag{8}
$$
Indeed $V$ is bounded below by a positive constant on a common fixed disk containing $\{g_c\le1\}$, and its integral there is uniformly bounded by (6). The disk exists by the escape bound. The sublevel at $2^{-j}$ is the $j$-fold preimage of the sublevel at one, so its $V$-mass is at most $C\rho^j$ by change of variables. Interpolate by inclusion. The exponent $\beta$ here is independent of the small recurrence exponent $\sigma$.

## 6. Moving the parameter

Fix $0<\eta<\min(1/2,\beta\gamma/4)$ and then $0<\sigma<\eta\tau/2$ in (2). We show that for $\delta=\beta\gamma-2\eta>0$,
$$
                m(M\cap B(c,R))\le C R^{2+\delta}                   \tag{9}
$$
for all sufficiently small $R>0$, uniformly in the same parameters satisfying (2) and close to the tip, including $c=-2$.

Let $j$ be the first index with $|D_j|\ge R^{-1+\eta}$. By (2),
$$
     j\le 1+\frac{1-\eta}{\tau}\log_2(1/R),\qquad
             \max_{i\le j}|D_i|\le4R^{-1+\eta}.
$$
For $|v|\le 2R$, write $e_i=P_i(c+v)-P_i(c)$. The exact recurrence gives
$$
                 \frac{e_l}{D_l}
                    = v T_l+\sum_{i<l}\frac{e_i^2}{D_{i+1}}.
$$
Induction gives $|e_l|\le 6 R|D_l|$ for $l\le j$. Indeed assuming the previous bounds, the sum has modulus at most
$$
     18 R^2\sum_{i<l}|D_i|/|P_i|
             \le C R^{1+\eta}j 2^{\sigma j}=o(R)
$$
and $|vT_l|\le4R$. All estimates are uniform. Cauchy's derivative estimate on $|v|\le R$ now yields
$$
        P'_j(c+v)=D_j(T_j+o(1)).
$$
Since $|T_j|\ge1-q$, integration on segments proves injectivity on $B(c,R)$ and the derivative has modulus at least $(1-q)|D_j|/2$.

If $c+v\in M$ then $g_{c+v}(P_j(c+v))=0$. Hence $g_c(P_j(c+v))\le C R^\gamma$ by joint Hölder continuity. By (8) the image of $M\cap B(c,R)$ has area at most $C R^{\beta\gamma}$. The lower derivative estimate and change of variables give (9).

## 7. The boundary value

By summing (9) on dyadic annuli, $X$ is finite on the indicated set. Decrease $\delta$ if necessary so $0<\delta<1$. For two points of that set at distance $s$, the two local integrals on the union of the disks of radius $2s$ about the points are $O(s^\delta)$ by (9). Elsewhere the difference of the kernels is bounded by $C s$ times the inverse cube of the distance to the first point. Summing on dyadic annuli again gives
$$
                        |X(c)-X(-2)|\le C |c+2|^\delta .
$$
In particular for some $\alpha>0$ we have the quantitative statement
$$
         \nu_h\{|X(c)-X(-2)|>h^\alpha\}\le C h^\alpha
$$
by §§1–4. Every $\nu_h$ is absolutely continuous with respect to $\mu$, so (1) and the essential-range assertion follow. For example for $\Re z>0$ this also gives
$$
    \int e^{-zX(c)}d\nu_h(c)= e^{-zX(-2)}
                                     +O((1+|z|)h^\alpha).
$$
The value at the tip remains a global potential of $M$ and has not been evaluated here.
