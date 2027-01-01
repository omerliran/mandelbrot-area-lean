# A Fourier mode that removes the dominant period term

1 January 2027. Informal proof. Take the **original** real contact values $A_n$ of [TraceProjection (2)](TraceProjection.md). These are mixed moments of finite rational functions. Put $A_0=0$. Write $a_p$ for the normalized attracting area in exact period $p$, $a=\sum_p a_p=|M|/\pi$ by [exceptional nullity](swarm/exceptional/ZeroExceptional.lean).

The zero frequency of the contact trace grows linearly. The first nonzero discrete Fourier frequency removes this growth and retains a logarithmic term,
$$
 \boxed{\displaystyle
 a=-\lim_{N\to\infty}\frac1{\log N}
              \sum_{1\le n<N}(1-n/N)A_n\cos(2\pi n/N).}              \tag{1}
$$
For the corresponding matrix this frequency gives the bottom eigenvalue to leading order. We obtain the entire negative eigenvalue counting exponent and the low-temperature exponent of the normalized exponential trace. [A change to one summand](MultiplierPlateau.md) gives an ordinary difference at two scales with a finite limit. None of these formulas yet supplies a finite evaluation.

## 1. Uniform control of the signed remainder

Write $g_U$ for the inverse multiplier on a component $U$ and put
$$
 E_p(v)=\sum_{U:p}\overline{g_U(v)}\,v g_U'(v),\qquad
 B_p(k)=\frac1k\sum_{v^k=1}E_p(v),\qquad
 C_{p,j}=-\sum_{U:p}\overline{g_U(0)}[v^j]g_U(v).
$$
These $B_p(k)$ and $C_{p,j}$ are real by conjugation. By the cyclic trace in [TraceProjection (1)](TraceProjection.md) and the partial fractions in [DoublingCorrection §1](DoublingCorrection.md),
$$
 A_n=\sum_{pk=n} B_p(k)=\sum_{pk=n}(1-1/k)B_p(k).
$$
We require the second version, in which the $k=1$ term disappears. Set
$$
 \epsilon_n=A_n-\sum_{pk=n}(1-1/k)a_p\quad(n\ge1),\qquad\epsilon_0=0.
$$
We claim
$$
 \boxed{\displaystyle
 \sup_\theta\left|\sum_{1\le n<N}(1-n/N)\epsilon_n\cos(n\theta)\right|
                   =o(\log N).}                                     \tag{2}
$$

In fact [DoublingCorrection (5)](DoublingCorrection.md) gives, with $\tau>1$ and nonnegative $L_p$ satisfying $\sum_{X<p\le2X} L_p\to0$ with bounded such sums,
$$
 B_p(k)=a_p-2\mathbf1_{k=2} C_{p,2}+O(\tau^{-k}L_p)
                  \qquad(k\ge2).
$$
Here $L_p$ includes $a_p$. Summing on $X<pk\le2X$ and using geometric domination in $k$ yields
$$
 \epsilon_n=-\mathbf1_{2\mid n} C_{n/2,2}+u_n,\qquad
 \lim_{X\to\infty}\sum_{X<n\le2X}|u_n|=0.                             \tag{3}
$$
The even term has triangular sum $o(\log N)$ by [LinearPhase (4)](LinearPhase.md) with $j=2$, length $N/2$ and frequency $2\theta$. The bound for the remaining terms follows by summing (3) over dyadic intervals. This proves (2).

The matrix $(\epsilon_{|i-j|})_{0\le i,j<N}$ has operator norm $o(\log N)$. First multiply its entries by $1-|i-j|/(2N)$. The resulting quadratic form integrates twice the symbol in (2) at length $2N$ against the squared modulus of a Fourier polynomial, giving the estimate by Parseval. To remove the weight extend $(1-|x|/2)^{-1}$ from $[-1,1]$ periodically with period two. Its Fourier series is absolutely summable since the continuous function has a piecewise smooth derivative of bounded variation. Substitution at $x=(i-j)/N$ expresses the desired matrix as an absolutely summable combination of diagonal unitary conjugates of the weighted matrix. The same estimate for $(\epsilon_{q|i-j|})$ at fixed $q$ follows by compression from size $qN$.

## 2. The two explicit matrices

For $q\ge1$ fixed write
$$
 T_N^{(q)}=(A_{q|i-j|})_{0\le i,j<N},\quad
 b_p=a_p\gcd(p,q)/q,\quad r_p=p/\gcd(p,q),\quad
 \alpha_q=\sum_p b_p.
$$
Then $\alpha_1=a$, and
$$
 T_N^{(q)}=D-aI-H+E,\qquad \|E\|=o(\log N),
$$
$$
 D_{ij}=\sum_p a_p\mathbf1_{r_p\mid i-j},\qquad
 H_{ij}=\sum_{p:\,r_p\mid i-j}\frac{b_p}{|(i-j)/r_p|}
                    \quad(i\ne j),\qquad H_{ii}=0.
$$
This uses $p\mid q(i-j)$ exactly when $r_p\mid i-j$. The diagonal of $D$ is $a$. Each period contributes to $D$ a positive semidefinite matrix made of constant blocks on residue classes. The row bound gives $\|H\|\le 2\alpha_q(\log N+O(1))$. The integrable symbol of $H$ is
$$
 h(\theta)=-2\sum_p b_p\log|1-e^{ir_p\theta}|
                   \ \ge -2\alpha_q\log 2 .
$$
Indeed the series converges in $L^1$ by summability of $b_p$, and the logarithm Fourier series gives the asserted entries.

Use the unit Fourier vectors $e_m(j)=N^{-1/2}\exp(2\pi i m j/N)$. The useful estimate on the large positive term is
$$
 \sum_{m=1}^{L}\langle e_m,D e_m\rangle\le C a L
                  \qquad(1\le L\le N/2).                            \tag{4}
$$
To verify it take a single unweighted residue matrix for $r=r_p$. When $r>N$ this is the identity. Otherwise put $Y=N/r$. The quadratic form is a sum of $r$ squared geometric sums divided by $N$. Each sum has length $Y+O(1)$ and phase step $2\pi m/Y$. When $Y\ge2L$, its numerator has modulus at most $C m/Y$ because $m$ is an integer. The denominator has modulus at least $c m/Y$. The resulting quadratic form is $O(1/Y)$. When $1\le Y<2L$, use the geometric bound or the length to obtain
$$
             C Y/(1+\operatorname{dist}(m,Y\mathbb Z)^2).
$$
Assigning each $m$ to its nearest multiple of $Y$ gives $O(Y(1+L/Y))=O(L)$ in total. Summing over $p$ proves (4).

For each fixed $p$, the contribution to $\langle e_m,H e_m\rangle$ for $1\le m\le L=o(N)$ is
$$
 2 b_p\sum_{1\le k<Y}\frac{1-k/Y}{k}\cos(2\pi m k/Y)
     =2 b_p\big(\log(Y/m)+O(1)\big),\qquad Y=N/r_p.                 \tag{5}
$$
Truncating the logarithm Fourier series at $Y$ costs $O(1/(Y|\sin(\pi m/Y)|))=O(1)$ by geometric summation and partial summation. The triangular correction costs at most one. Each omitted period contributes at worst $-2 b_p\log2$ from the lower bound on its symbol. At $m=1$ first use any fixed finite set of periods, then exhaust all periods. By the matching row bound, (4) and $D\ge0$ we obtain
$$
 \lambda_{\min}(T_N^{(q)})=
   \langle e_1,T_N^{(q)}e_1\rangle+o(\log N)
                   =-2\alpha_q\log N+o(\log N).                    \tag{6}
$$
At $q=1$ this gives (1). In contrast the constant vector has quadratic form asymptotic to $N\sum_p a_p/p$ by the residue blocks and dominated convergence.

## 3. Counting the negative eigenvalues

For every fixed $q$,
$$
 \boxed{\begin{aligned}
 \#\{\lambda(T_N^{(q)})\le -2t\log N\}
    &=N^{1-t/\alpha_q+o(1)}\quad(0<t<\alpha_q),\\
 \lim_{N\to\infty}
 \frac{\log\big(N^{-1}\operatorname{Tr}\exp(-s T_N^{(q)})\big)}{\log N}
    &=(2s\alpha_q-1)_+\quad(s\ge0).
 \end{aligned}}                                                     \tag{7}
$$
For $0<s<1/(2\alpha_q)$ convexity with weights $b_p/\alpha_q$ gives
$$
 \int e^{s h(\theta)}\frac{d\theta}{2\pi}
 \le \int |1-e^{i\theta}|^{-2s\alpha_q}\frac{d\theta}{2\pi}<\infty.
$$
Each eigenvalue of $H$ is the average of $h$ against the squared modulus of its normalized eigenvector polynomial. Jensen and summation over an orthonormal basis of such polynomials give $\operatorname{Tr}\exp(sH)\le C_s N$, since the squared moduli sum to $N$ at each angle. By the minimum principle, $D\ge0$ and $\|E\|=o(\log N)$ this implies $\operatorname{Tr}\exp(-s T_N^{(q)})\le N^{1+o(1)}$. Markov gives the upper counting exponent $1-2st$. Let $s$ approach the threshold.

Conversely take $L=\lfloor N^\beta\rfloor$ with $0<\beta<1-t/\alpha_q$. Choose finitely many periods with $(1-\beta)\sum b_p>t$. Equations (4) and (5), with the remaining periods bounded below in $H$ by their symbols, give an average Rayleigh quotient on $e_1,\ldots,e_L$ at most $-2(t+\delta)\log N$ for some fixed $\delta>0$ and all large $N$. The smallest $L$ eigenvalues have average no larger. By (6) a fixed positive fraction must be at most $-2t\log N$. Let $\beta$ increase to the indicated endpoint.

Finally the normalized exponential trace is at least one by the zero diagonal and convexity. By (6) it is also at least $N^{2s\alpha_q-1+o(1)}$. At or above the threshold compare to any $s'<1/(2\alpha_q)$, using the minimum eigenvalue to bound the additional factor by $N^{2(s-s')\alpha_q+o(1)}$. The upper bound follows by increasing $s'$ to threshold.

The proof locates the area as a sharp spectral exponent. Determining the exponent directly from the quadratic recurrence would be an additional step. The matrix comparison alone works for arbitrary summable nonnegative period weights of positive total with error satisfying (2).
