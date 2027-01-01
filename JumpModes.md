# Recovering the missing Laplace mode with Riemann zeta

1 January 2027. Informal mathematics. The question in [Arithmetic tensor curve IV, section on recovery from a short profile](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/paper.tex#L12673-L12737) suggested testing what our nonconstant modes determine after dropping the total mass. None of the results below assumes any conjecture or conclusion of the paper.

Write $a=|M|/\pi$ and $\Psi(w)=w-1/2+\sum_{m\ge1}b_m w^{-m}$ for the inverse exterior map. Use the [positive jumps](PositiveJumps.md) of the Laplace transforms. Let $q$ range over **odd positive integers**, put $c=\log2$ and $\omega=2\pi/c$, and set
$$
    U_q=\sum_{j\ge0}2^j q b_{2^j q}^2,\qquad
    x_q=q^{i\omega},\qquad
    E_n=\sum_q U_q x_q^n\quad (n\in\mathbb Z).
$$
Each $U_q$ is a finite rational calculation since only $2^j\le(q+3)/2$ can contribute. The positive Laplace profile satisfies
$$
     \widehat{\mathcal P}(n)=\frac{\Gamma(1-i\omega n)}c E_n,
           \qquad E_0=\sum_q U_q=1-a.
$$

**Result.** One fixed recurrence with Riemann zeta coefficients expresses the missing $E_0$ as an ordinarily convergent series in the strictly positive modes. No averaging procedure is needed. One can even keep just the positive multiples of any chosen integer, with any finite initial segment removed. The coefficient vector can have arbitrarily small squared norm. The series cannot converge absolutely for the actual Mandelbrot data.

There is a different answer if one cuts a power of the coefficient series at a fixed multiple of its starting order. Section 4 gives a finite sum over the individual odd labels, with explicit weights. These results allow arbitrary summable masses on the same phases. They identify what would suffice from the quadratic recursion, but leave the evaluation of $a$ open. Sections 7–9 then use the specific recurrence to prove that a finite sum of absolutely convergent Euler products, even with different real slopes, cannot give the sequence $E_n$. See the [exact checks](check_jump_modes.py) of the valuation and determinant tests.

## 1. The recurrence

Fix **any** real $\sigma>1$. Set
$$
  A_n=\frac{\zeta(\sigma+i\omega n)}{\zeta(\sigma)},\qquad
  c_n=A_n-\sum_{j=1}^{n-1} c_j A_{n-j}\quad(n\ge1).
$$
We claim that for integers $k>0$, $l$ arbitrary,
$$
 \boxed{\displaystyle \sum_{n\ge1} c_n E_{kn+l}=E_l .}             \tag{1}
$$
In particular $a=1-\sum_{n\ge1}c_n E_n$. The impossibility of a finite identity of this kind for general masses follows at once. The points $x_q$ are distinct and dense on the unit circle, since $\log_2 q$ ranges through successively finer meshes modulo one. A polynomial with zero constant term cannot be one at all these points.

Define the disk functions
$$
    A(z)=\sum_{n\ge0}A_n z^n,\qquad
    C(z)=\sum_{n\ge1}c_n z^n=1-\frac1{A(z)},\qquad
    w_q=\frac{q^{-\sigma}}{(1-2^{-\sigma})\zeta(\sigma)} .
$$
The [Dirichlet series of zeta](https://dlmf.nist.gov/25.2#E1) and $2^{i\omega}=1$ give
$$
        A(z)=\sum_q\frac{w_q}{1-z/x_q},\qquad \sum_q w_q=1.          \tag{2}
$$
Thus $\Re A>1/2$, $|C|<1$ and $C(0)=0$. This is an instance of the [Aleksandrov–Clark construction](https://facultystaff.richmond.edu/~wross/PDF/Clark.pdf#page=10). We give direct proofs, including the uniform estimate needed for ordinary summation.

On the boundary the series in (2) converges absolutely almost everywhere. Indeed $\int\min(1,w/|1-e^{it}|)\,dt/(2\pi)\le C_0 w\log(e/w)$ for $0<w\le1$, and these bounds sum over the weights. Only finitely many terms can exceed one almost everywhere. On this set the radial limits agree with the series by domination. We have $\Re A=1/2$ there, hence $|C|=1$. In particular
$$
                \sum_{n\ge1}|c_n|^2=1 .
$$
More generally $C^h$ for $h=1,2,\ldots$ are orthonormal in the Hardy space by the mean value identity and $C(0)=0$.

At each individual $x_q$ there is a useful bound on the actual partial sums. Write $S_N$ for Taylor truncation through $N$. Then
$$
               \sum_{N\ge0}|1-S_N C(x_q)|^2\le 2/w_q .              \tag{3}
$$
Indeed $\left|1/A\right|^2\le2\Re(1/A)$ in the disk. Divide by $|1-z/x_q|^2$ at $|z|=r$ and integrate. The right side by the Poisson formula is
$$
    \frac{2\Re(1/A(r^2 x_q))}{1-r^2}\le \frac2{w_q}
$$
by the $q$th summand in (2), since all the other real parts are positive. Apply Parseval to $(1-C)/(1-z/x_q)$ and increase $r$ to one. Multiplication by $1+C+\cdots+C^{h-1}$ also proves convergence to one at each atom for $S_N C^h$.

In fact the left side of (3) is exactly $1/w_q$. Let
$$
  D_q(z)=\frac{1-C(z)}{1-z/x_q},\qquad
  D_{q,r}(z)=\frac{1-\overline{C(r x_q)}C(z)}{1-rz/x_q}.
$$
The first function is in the Hardy space by (3) and is orthogonal to $C$ times that space since $C\overline{D_q}=(z/x_q)D_q$ almost everywhere on the circle. The second reproduces evaluation at $r x_q$ on this orthogonal complement, by the ordinary geometric series. It belongs to the complement too, by testing against $C z^n$. Its squared norm is $(1-|C(rx_q)|^2)/(1-r^2)\to1/w_q$, since $(1-r)A(rx_q)\to w_q$ by domination. Thus $D_{q,r}$ converges weakly to $D_q$ by coefficientwise convergence and bounded norms. For all $p,q$,
$$
         \langle D_p,D_q\rangle
            =\lim_{r\uparrow1}D_p(r x_q)=\mathbf1_{p=q}/w_q .
$$
Consequently the corresponding sum in (3) for $C^h$ is exactly $h/w_q$ by orthogonality of the $C^j D_q$.

An estimate at each point individually does not suffice for (1). The right side of (3) grows like $q^\sigma$, while the area theorem gives only $\sum U_q<\infty$. We next show that the partial sums are uniformly bounded even at points other than the atoms.

## 2. Uniform boundedness of the partial sums

For every fixed positive integer $h$ we prove
$$
           \sup_{N\ge1,\ |z|=1}|S_N(C^h)(z)|<\infty .               \tag{4}
$$
Constants below may depend on $h,\sigma$. Use a cutoff $K\ge2$ and retain only $q\le K$ in (2) to give $A^{[K]}$, without renormalizing. Set $C^{[K]}=1-1/A^{[K]}$. Both denominators have real part at least $w_1/2$ in the disk and on the boundary away from the exceptional set. In particular these functions are uniformly bounded.

The spacing on the circle of $\{x_q:q\le K\}$ is at least $c_1/K$ for a positive absolute constant $c_1$. Indeed a near coincidence of two angles requires two distinct integers $q,2^j p$ of size at most $2K$ to be close in logarithmic distance, after ordering $q>p$ and choosing the nearest logarithmic shift $j\ge0$. The same argument gives spacing $\gtrsim 1/Q$ on each block $Q<q\le 2Q$.

On any arc of radian length $s$ the variation of $(C^{[K]})^h$ is $O(1+Ks)$. Between poles $A^{[K]}$ has constant real part $\sum_{q\le K} w_q/2$, and imaginary part a decreasing sum of cotangents with positive coefficients. Along that vertical line the map $v\mapsto(1-1/v)^h$ has bounded total variation, by integrating $O(1/|v|^2)$. The limits at the two ends agree. The arc meets $O(1+Ks)$ such intervals by spacing.

Integrate against the symmetric Dirichlet kernel to compute the Taylor sum, since negative Fourier coefficients vanish. Within distance $1/N$ of the evaluation point the integral is $O(1)$ by the trivial bound $2N+1$. On either side, at distances in $[s,2s]$ up to $\pi$, integrate $\sin((N+1/2)t)/\sin(t/2)$ by parts. The reciprocal denominator costs $O(1/s)$ in both supremum and variation on the interval. Thus the bound here is $O((1+Ks)/(Ns))$. Summing over doubled $s$ starting at $1/N$ gives
$$
        \|S_N((C^{[K]})^h)\|_\infty
              \le C_1(1+K\log(2N)/N).                              \tag{5}
$$

For the omitted terms let $\delta(t)$ denote distance to zero modulo $2\pi$ and put $x_q=e^{it_q}$. The difference of the two boundary functions $C^h$ and $(C^{[K]})^h$ is bounded almost everywhere by
$$
             C_2\sum_{q>K}\min(1,w_q/\delta(t-t_q)).
$$
Use boundedness and subtraction of the reciprocals. The absolute Dirichlet kernel centered at $\theta$ costs at most $C_3\min(N,1/\delta(t-\theta))$ for $N\ge1$. For $\eta=\delta(t_q-\theta)$ the integral of the product of this bound and the $q$th summand is at most
$$
           C_4 w_q\log(2N/w_q)\min(N,1/\eta).
$$
Indeed for $\eta\le1/N$ use the kernel supremum. Otherwise at every point at least one of the two distances is at least $\eta/2$. Bound that factor by the corresponding inverse-distance bound and integrate the other.

By the block spacing the sum of $\min(N,1/\eta)$ on $Q<q\le2Q$ is $O(N+Q\log(2Q))$. Sum over $Q=2^j K$, $j\ge0$, to get
$$
       \|S_N(C^h-(C^{[K]})^h)\|_\infty
              \le C_5 (N K^{-\sigma}+K^{1-\sigma})
                                 \log^2(2NK).                         \tag{6}
$$
Choose $K=\lceil N^\alpha\rceil$ with $1/\sigma<\alpha<1$. The bound in (6) tends to zero, and (5) stays bounded. This proves (4).

## 3. Missing modes and stability

Expand $C^h=\sum_{n\ge h}c_{h,n}z^n$. We obtain
$$
 \boxed{\displaystyle \sum_{n\ge h}c_{h,n} E_{kn+l}=E_l .}          \tag{7}
$$
Indeed, with any finite upper cutoff $N$, the left side equals
$\sum_q U_q x_q^l S_N(C^h)(x_{q^k})$. Each factor $S_N$ tends to one by §1, and (4) gives domination. This proves (7), including (1) at $h=1$.

For any finite $J$ the average of $C^h$ over $J$ consecutive positive powers still satisfies (7) with the same right side. Its coefficient norm is $J^{-1/2}$ by orthonormality, so the effect of any fixed square-summable noise on the $E_{kn+l}$ is at most that norm times the noise norm. This statement is in the **normalized** variables. Inverting the gamma normalization of the Laplace modes can amplify errors exponentially.

Absolute convergence in (7) is impossible if $E_l\ne0$. In fact suppose
$$
             D(z)=\sum_{n\ge h}c_{h,n} E_{kn+l} z^n
$$
were continuous on the closed disk. At every $x_p$ the radial limit is
$$
      \lim_{r\uparrow1}D(r x_p)
         =\lim_{r\uparrow1}\sum_q U_q x_q^l C(r x_{p q^k})^h=E_l
$$
by bounded convergence. The circle is the closure of those points, so the constant boundary value would contradict $D(0)=0$. For $l=0$, the actual $U_1=9/64$ alone ensures $E_0>0$. This argument also applies to the finite averages just described.

The analytic function $D$ even has a natural boundary in this case. On any arc across which it continued holomorphically the same dense radial values would give a constant by the identity theorem. The natural boundary argument concerns this generating function. It imposes no arithmetic restriction on that constant.

## 4. What a finite ratio of orders sees

Let $h=h_N\ge1$ with $h_N/N\to\lambda\ge0$ and let $\phi$ be a compactly supported continuous piecewise $C^2$ function on the real line, with finitely many pieces and bounded one-sided derivatives through order two. Then
$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\sum_{n\ge h} c_{h,n}\phi(n/N) E_{kn+l}
       =\sum_q U_q x_q^l\,\phi\!\left(\frac{\lambda}{w_{q^k}}\right).
 }                                                                   \tag{8}
$$
For $\lambda>0$ this last sum has only finitely many terms. It is a finite combination of rational numbers for $l=0$ if the displayed values of $\phi$ are rational. For $\phi(x)=(1-|x|)_+$ the weights are $(1-\lambda/w_{q^k})_+$. For $\lambda=0$, $\phi(0)=1$ and any $h_N\to\infty$ with $h_N=o(N)$ this gives the full mass from finite blocks with both endpoints growing.

To prove (8), put $g(t)=e^t\phi(t)$ and $\widehat g(y)=\int g(t)e^{-iyt}dt$. Its Fourier transform is integrable by two integrations by parts on the smooth pieces. For a fixed atom $x_p$ the cutoff applied to the powers of $x_p$ is exactly
$$
     \sum_{n\ge h}c_{h,n}\phi(n/N)x_p^n
        =\frac1{2\pi}\int_{\mathbb R}
                    \widehat g(y) C(x_p e^{(-1+iy)/N})^h\,dy .
$$
Use Fourier inversion and the absolute convergence after the radial damping. The integral is bounded independently of $N,p,h$. For fixed $y$,
$$
    \frac1N A(x_p e^{(-1+iy)/N})\longrightarrow \frac{w_p}{1-iy}.
$$
This follows by (2) and domination of the divided kernel by $1/(N(1-e^{-1/N}))$. The integrand therefore has the multiplier limit $\exp(-\lambda(1-iy)/w_p)$. Dominated convergence and Fourier inversion give precisely $\phi(\lambda/w_p)$, and another dominated convergence over $p=q^k$ proves (8).

For example, to recover exactly the odd labels up to a specified odd $Q$ in the limit, take $k=1,l=0$ and $\lambda=w_Q$. Choose a piecewise linear $\phi$ equal to one on $[0,1]$ and zero at and beyond $w_Q/w_{Q+2}$. The right side is $\sum_{q\le Q}U_q$. Thus separate labels are recoverable from the high modes, while no fixed positive ratio includes them all.

## 5. Approaching the zeta pole

There is also a way to isolate precisely the odd atoms even from contaminated data. Put $\epsilon=\sigma-1$ and write $A_\epsilon,C_\epsilon$ for the disk functions at this choice of $\sigma$. For a finite complex measure $\nu$ on the unit circle let $e_n=\int x^n\,d\nu(x)$. Then for any fixed integer $h\ge1$ and $t>0$,
$$
 \boxed{\displaystyle
  \lim_{\epsilon\downarrow0}
     \sum_{n\ge h} [z^n]C_\epsilon(z)^h\,e^{-2t\epsilon n}e_n
           =\sum_q \frac{\nu(\{x_q\})}{(1+t q)^h}.}                 \tag{9}
$$
All series on the left are absolutely convergent before the limit. The test removes any continuous part of $\nu$ and even the atoms outside the prescribed countable set. For $h=1$, $e_n=E_n$, the right side is a Stieltjes transform of the odd labels. Taking $t\downarrow0$ recovers $1-a$.

We show that for every fixed $|x|=1$, $r=e^{-2t\epsilon}$,
$$
          A_\epsilon(rx)\longrightarrow 1+
                \sum_q \frac{\mathbf1_{x=x_q}}{t q}.                 \tag{10}
$$
Write $W_\epsilon=\sum_q q^{-1-\epsilon}=1/(2\epsilon)+O(1)$ by integral comparison. Inside (2) each fixed $q$ supplies its displayed atom in (10). For a dyadic block $Q\le q<2Q$ with $Q\ge2$, approximate its contribution before division by $W_\epsilon$ by
$$
          \frac12\int_Q^{2Q}
              \frac{u^{-1-\epsilon}\,du}{1-rx u^{-i\omega}} .
$$
The error is $O_t(Q^{-1-\epsilon}/\epsilon)$ by total variation. Indeed the factor $(1-rx u^{-i\omega})^{-1}$ traverses a circle of radius $r/(1-r^2)$ once in the block and its supremum is $O_t(1/\epsilon)$.

After division by $W_\epsilon$ the total error for all blocks $Q\ge Q_0$ is $O_t(1/Q_0)$. Each integral before division is
$$
       \tfrac12 Q^{-\epsilon}
       \left(c+O_t(\epsilon\log(2/\epsilon))\right).
$$
Indeed substitute $u=Qe^v$ for $0\le v\le c$. The kernel has mean one, absolute mean $O_t(\log(2/\epsilon))$, and $e^{-\epsilon v}=1+O(\epsilon)$. Sum the geometric progression. For fixed $Q_0$ the normalized integral tail tends to one, since $1-2^{-\epsilon}\sim c\epsilon$. Taking $Q_0\to\infty$ proves (10). The multiplier $C_\epsilon(rx)^h$ has modulus at most one. Its pointwise limit by (10) gives (9) by integration against $\nu$.

There is a direct Laplace version. Keep $t>0$, use $t/h$ in place of $t$ and then let $h$ increase to infinity. The right side of (9) tends to $\sum_q e^{-tq}\nu(\{x_q\})$ by dominated convergence.

## 6. Exact finite recovery on the first labels

There is a second way to separate the odd atoms, using a block that can start **arbitrarily far out**. Its length is linear in the number of labels one wants to retain. Let $Q\ge64$ be integral and let $s$ be any positive integer. Use the $4Q+1$ consecutive modes $E_s,\ldots,E_{s+4Q}$. There are complex linear estimates $\widetilde U_q$ for every odd $q\le Q$, made from this block and the known phases, satisfying
$$
 \boxed{\displaystyle
       \sum_{q\le Q}|\widetilde U_q-U_q|
             \ \le\ \sum_{q>Q}|U_q|+\|\mathrm{noise}\|_2.}           \tag{11}
$$
Here the error vector added to the supplied block can be arbitrary. In particular the estimates are exact when the measure is supported on these first labels and there is no noise. The assertion works also for complex masses.

Here is the construction. Write $x_q=e^{2\pi i t_q}$. The separation in turns is at least $1/Q$ for $q\le Q$. Indeed if $p<q$ and $j$ is the nearest integer to $\log_2(q/p)$ then $j\ge0$, $2^jp\le\sqrt2 Q$ and $q\ne2^jp$. Thus
$$
     |\log_2(q/(2^jp))|\ge\frac1{\sqrt2 Q\log2}>\frac1Q .
$$
Use the interpolation construction of [Candès and Fernandez-Granda, Theorem 1.2, Proposition 2.1 and (2.4)–(2.6)](https://arxiv.org/pdf/1203.5871#page=15) with the even cutoff $f_c=2Q\ge128$. Their hypothesis $\Delta\ge 2/f_c$ holds. For arbitrary assigned unit phases their trigonometric polynomial of degree at most $f_c$ takes these values and has modulus at most one on the entire circle.

Importantly, this construction is linear in the assigned values. It uses the kernel
$$
       K(t)=\left(\frac{\sin((Q+1)\pi t)}
                              {(Q+1)\sin(\pi t)}\right)^4
$$
extended at the integers. Translates of $K,K'$ at the $t_q$ have coefficients obtained by solving the same invertible linear system prescribing the values and setting the first derivatives to zero. By convexity the bound therefore holds for the whole closed unit polydisk of assignments as well.

Given $v=(v_q)_{q\le Q}$ use assignments $v_q x_q^{-(s+2Q)}$ and multiply the resulting polynomial by $e^{2\pi i(s+2Q)t}$. This gives
$$
       B_v(x)=\sum_{n=s}^{s+4Q}d_n(v)x^n,\quad
       B_v(x_q)=v_q\ (q\le Q),\qquad
       \|d(v)\|_2\le\|B_v\|_\infty\le\|v\|_\infty
$$
where the coefficient bound is Parseval. Define the vector of estimates by
$$
       \sum_{q\le Q}v_q\widetilde U_q
             =\sum_{n=s}^{s+4Q}d_n(v)(E_n+\mathrm{noise}_n)
$$
for every $v$. Substitute the definition of the modes, use the two norm bounds on the omitted mass and on the noise respectively, and take the supremum over $\|v\|_\infty\le1$. This proves (11). The use of the separation theorem concerns the interpolation polynomial only. The infinite measure itself has dense support in the general problem.

In particular, for nonnegative masses take the block for $2Q$ and set $v_q=1$ for $q\le Q$, $v_q=-1$ for $Q<q\le2Q$. With exact modes,
$$
      2\sum_{Q<q\le2Q}U_q
          \le E_0-\Re\sum_n d_n(v)E_n
          \le 2\sum_{q>Q}U_q .                                      \tag{12}
$$
Every omitted term in this difference is nonnegative since $|B_v|\le1$. Formula (12) gives an explicit one-sided test using finite arithmetic in the phases and the supplied positive modes. Its right side tends to zero. One can use any larger label cutoff in place of $2Q$ with the corresponding larger block.

The dependence on the number of labels in (11) has the right order of growth for a universal linear recovery. Even without conditioning, an exact linear inverse for $m$ freely varying complex masses needs at least $m$ complex samples by dimension.

There is a shorter block as well. With $Q_*$ the largest odd integer at most $Q$, the exact spacing is $\delta=\log_2(1+1/Q_*)$. The distinct integer $2^jp$ is either at least $q+1$ or at most $q-1$, giving this lower bound. Equality is attained at $q=Q_*$ and $p$ the odd part of $Q_*+1$. Thus one can replace $Q$ in the kernel order, modulation and block length only by $L=\max(64,\lceil1/\delta\rceil)$, keeping the labels unchanged. This gives $4L+1\sim 4(\log 2)Q$ modes.

## 7. A test using the actual quadratic recurrence

Sections 1–6 allow arbitrary masses. Can the Mandelbrot modes themselves be obtained from Euler products? Here we can use the recurrence to give an exact test. It allows arbitrary local factors, with no rationality condition on the factors.

For every pair of distinct odd primes $p,r$, the infinite matrix
$$
                         (U_{p^i r^j})_{i,j\ge0}                     \tag{13}
$$
has **every square minor nonzero**. This includes arbitrarily late rows and columns. The same statement holds with $p=r$, giving a separate Hankel test. We will give a quantitative consequence for approximations of the modes on distant blocks.

Write $v=v_2$ with $v(0)=+\infty$ and let $s_2$ count ones in a binary expansion. Then for **every** odd positive $q$,
$$
        U_q\in\mathbb Z[1/2],\qquad v(U_q)=-f(q),
             \qquad f(q)=4(q+1)-2s_2(q+1).                         \tag{14}
$$
Indeed the stabilized Laurent coefficients are dyadic. Taking a square root of a power series with constant term one divides only by two in successive coefficient equations, and inversion of a series with linear term one uses no denominators.

Here are details of the valuation, using [Valuations](Valuations.md) at Laurent index $-1$. Set $D=2^\ell$, $m=Dq$, $J=\lfloor(m+1)/(2D-1)\rfloor$. For $Q_0=1$, $Q_i=Q_{i-1}^2+t^{2^i-1}$ one has $-m b_m=[t^{m+1}]Q_H^{m/2^H}$ for all sufficiently large $H$ by [LaplaceStep §1](LaplaceStep.md). Expand from the outermost square down to $Q_\ell$. The binomial orders $u_i$ used at stages $\ell+i$, $i\ge1$, satisfy
$$
     \sum_i(D2^i-1)u_i\le m+1,\qquad
     \sum_i 2^{i-1}u_i\le J.
$$
At stage $\ell+i$ the upper index is $(q-\sum_{j>i}2^j u_j)/2^i$. The negative of the valuation of the binomial coefficient is $i u_i+v(u_i!)$. The remaining series is an integer power of $Q_\ell$, with integral coefficients.

The total cost is at most $J+v(J!)$. In fact, putting $a_i=2^{i-1}u_i$, the multinomial inequality gives
$$
 J+v(J!)\ge\sum_i(a_i+v(a_i!))
            =\sum_i((2^i-1)u_i+v(u_i!)).
$$
The bound on cost is strict unless $u_1=J$ and all other orders vanish. For $D=1$ this choice leaves the constant coefficient one. Thus
$$
       v(m b_m^2)\ge-4J+2s_2(J)-\ell,
             \quad\text{with equality for } D=1.
$$
For $\ell\ge1$ and a nonzero term one has $2^\ell\le(q+3)/2$ and hence $3\ell\le q+3$. Also $J\ge1$ for such a term and $J\le(2q+1)/3$. Consequently $4J-2s_2(J)+\ell\le 3q+1/3<3(q+1)\le f(q)$, since $q+1$ is even. The first summand therefore fixes the valuation of the entire sum. This proves (14).

Now let $a',a,b',b$ be positive odd numbers with $a'\ge3a$, $b'\ge3b$. Then
$$
    f(ab)+f(a'b')-f(a'b)-f(ab')
     \ \ge\ 4(a'-a)(b'-b)-ab-a'b'+2>0 .                            \tag{15}
$$
Use $1\le s_2(n+1)\le(n+1)/2$ for odd $n$ and expand. The last inequality follows by dividing through by $ab$ and minimizing over both ratios at three.

In any square submatrix of (13) with rows and columns in increasing order, an inversion in the permutation can be removed to strictly increase the sum of the $f$'s by (15). Thus the identity permutation gives the unique determinant term of lowest valuation. For row and column indices $i_t,j_t$ in increasing order this proves
$$
             v(\det)=-\sum_t f(p^{i_t} r^{j_t}).                    \tag{16}
$$
In particular $|\det|\ge 2^{-\sum_t f(p^{i_t}r^{j_t})}$ in ordinary absolute value by dyadicity. The argument also applies on multiplying every label by the same odd integer.

## 8. The cost of separated local factors

Suppose $B_n=\sum_q V_q x_q^n$ with $\sum_q|V_q|<\infty$ and the $p,r$ matrix of $V$ has rank at most $R$ for some distinct odd primes. This includes sums of $R$ multiplicative coefficient sequences, allowing a scalar multiple on each. Products of absolutely converging Dirichlet series with multiplicative coefficients give multiplicative coefficients by convolution. Sample at $s_0-i\omega k n$ with $k$ a positive integer. Integer dilation preserves multiplicativity after inserting zeros at non-powers, and the powers of two just give a scalar. A derivative of order $j$ introduces a factor $(-\log m)^j$ on the $m$th Dirichlet coefficient, still of finite separation rank on the matrix by binomial expansion. Require absolute convergence with all indicated logarithmic weights.

Set $m=R+1$ and $H=(U_{p^i r^j})_{0\le i,j<m}$. Uniformly in all starting indices $s$,
$$
 \begin{aligned}
  \lim_{N\to\infty}\frac1N\sum_{n=s}^{s+N-1}|E_n-B_n|^2
       &=\sum_q|U_q-V_q|^2\\
       &\ge \sigma_{\min}(H)^2
       \ge 2^{-2\sum_{i=0}^{m-1} f((pr)^i)}.                        \tag{17}
 \end{aligned}
$$
The limit follows by expanding the absolutely convergent double sum. For each pair of distinct labels the corresponding average is bounded in modulus by $2/(N|1-x_q/x_{q'}|)$ independently of $s$. The matrix entries come from distinct labels, so their squared errors are counted without repetitions. Test the error matrix on a unit vector in the kernel of the rank deficient matrix. Each singular value of $H$ is at most its Frobenius norm, at most $\sum_q U_q\le1$. Thus the least singular value is at least $|\det H|$, giving the last bound by (16).

One may translate either sequence by an arbitrary integer, even one depending on $N$, before taking the block average. Indeed the off-diagonal convergence is still uniform since the moduli of the coefficients do not change. Each translation multiplies the matrix on each side by diagonal unitary matrices. The rank and singular value arguments survive. The conclusion in this case is the same lower bound for the limit inferior.

## 9. Arbitrary slopes

We can even allow an arbitrary **fixed real slope for each summand** in a finite sum of Euler products. Take
$$
 B_n=\sum_{\ell=1}^d b_\ell \xi_\ell^n
      \sum_{m\ge1} a_{\ell,m}(-\log m)^{h_\ell}
                  m^{-s_\ell+i\omega \alpha_\ell n}
$$
with multiplicative $a_{\ell,m}$, fixed complex scalars $b_\ell,s_\ell$, unit modulations $\xi_\ell$, nonnegative integer derivative orders $h_\ell$ and real $\alpha_\ell$. Assume absolute convergence as in §8 and interpret the zeroth power as one. Put $R=\sum_\ell(h_\ell+1)$. There are distinct odd primes $p,r$ among the first $2d+2$ odd primes for which the lower bounds of (17) hold with this $R$.

To see it, collect equal frequencies on the circle. Extra frequencies outside the odd grid contribute nonnegative squares to the limit. We only need to bound the rank contributed by each summand on a common grid $q=p^i r^j$. Dropping the summand index, a match requires
$$
                   \xi m^{i\omega\alpha}=q^{i\omega}
$$
where $i$ in the imaginary exponents denotes the imaginary unit. For zero slope the array has at most one entry. Otherwise compare with any one matching pair $m_0,q_0$ to get the necessary and sufficient condition
$$
             (m/m_0)^\alpha=2^k q/q_0\quad (k\in\mathbb Z).          \tag{18}
$$

If $\alpha$ is rational, clear denominators. Condition (18) separates into conditions on all prime exponents. Write $m=p^u r^v t$ with $t$ coprime to $pr$. The allowed $u$ depend only on the row, the allowed $v$ only on the column, and the conditions on $t$ involve neither. In fact each of $u,v$ has at most one allowed value, and all exponents of $t$ except at the prime $2$ are fixed. Absolute convergence and multiplicativity allow summing over $t$ first. Expanding $(-\log m)^h$ in powers of $u$ gives at most $h+1$ separated arrays, with zero rows or columns at impossible exponents.

Suppose $\alpha$ is irrational. The rational numbers $x>0$ with $x^\alpha$ rational have logarithms spanning a vector space over $\mathbb Q$ of dimension at most two. Three independent logarithms paired with $1,\alpha$ would contradict the [six exponentials theorem, Waldschmidt, Theorem 10](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SurveyTrdceEllipt2006.pdf#page=4). Multiplying the space by $\alpha$ and projecting away the coordinate of $\log 2$ therefore gives a space of dimension at most two in odd prime coordinates, using unique factorization. Select at most two pivot primes so projection to those coordinates is injective on that space. Any ratio $q/q_0$ in (18) has its prime exponent vector in this space. Choose $p,r$ avoiding the pivot primes for **every** irrational summand. This can be done within the stated list. Two matches in the grid would have ratio with zero pivot coordinates, forcing the same label. Hence each such summand contributes at most one entry. This proves the claimed rank bound and the estimate.

The result concerns fixed formulas on arbitrarily long blocks. It cannot hold uniformly over formulas chosen separately for each finite block. Even a polynomial in $3^{i\omega n}$ interpolates arbitrary data on such a block by ordinary polynomial interpolation, and uses just a single local factor.

In particular (1) and (17) are compatible. Zeta samples can provide universal coefficients to recover the mean, although finite sums of the indicated Euler products cannot provide all the input modes. These tests do not cover general quotients of sums, products mixing arbitrary irrational slopes, or identities for just one value. The remaining question is whether there is an independent way to sum the actual quadratic data at the missing mode.
