# A single fixed Fourier mode determines the critical polynomial

Informal proof, 1 January 2027. Let $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $d=2^n$. Starting with the Laplace polynomial of [CardioidPeriod](CardioidPeriod.md), form a twisted sum over translations. The product of two opposite twists is periodic in both variables. **Any one positive Fourier mode of this product determines all of $P_n$ exactly.** Even the first mode at every depth suffices. The input is the principal part of one meromorphic function, with $d$ rational coefficients. The inverse uses rational arithmetic and $d-1$ nearest-integer operations.

The idea of selecting one fibre by opposite character factors comes from the [December 31 release](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/history.md#december-31-2026), especially [the polynomial fibres in paper XIX](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex#L24620-L24672). Here the compact group is simply the circle. All we use from that idea is elementary Fourier orthogonality. The reconstruction below is specific to the integer critical polynomial and the quadratic multiplier disk. It requires no arithmetic conjecture.

The [direct rational sum](CuspCharacter.md) bypasses the rounding when the shift grows with $d$. The [fixed-target calculation](SlitTrace.md) isolates where the main cardioid enters a trace over an exterior chart. All these give limits for the area. None evaluates the limit in closed form.

## 1. Selecting one translate difference

Put
$$
 \begin{gathered}
       b=\tfrac14,\quad p(u)=b-\frac1{4u^2},\quad
       X(u)=b+\frac{\pi^2}{12}-\frac{\pi^2}{4\sin^2\pi u},\\
       H(u)=P_n(p(u))-P_n(b)=\sum_{s=1}^d B_s u^{-2s},
              \qquad B_s=\frac{(-1)^s P_n^{(s)}(b)}{4^s s!}.
 \end{gathered}
$$
For $\Re u>0$, $H(u)=-\int_0^\infty h_n(t)e^{-ut}dt$, where
$$
     h_n(t)=-\sum_s B_s\frac{t^{2s-1}}{(2s-1)!},\qquad
     h_0=t/4,\qquad h_{n+1}=2P_n(b)h_n-h_n*h_n+t/4.
$$
This is the exact convolution from the quadratic step.

For an integer $\ell\ge1$ define
$$
 \begin{aligned}
   G_\theta(u)&=\sum_{k\in\mathbb Z} e^{2\pi i k\theta}H(u+k),\\
   Y_\ell(X(u))
       &=\int_0^1 e^{2\pi i\ell\theta}G_\theta(u)G_{-\theta}(u)\,d\theta\\
       &=\sum_{k\in\mathbb Z} H(u+k)H(u+k+\ell).
 \end{aligned}                                                       \tag{1}
$$
Absolute convergence off the integers allows the Fourier projection. The two twists cancel under $u\mapsto u+1$. Evenness follows by $k\mapsto-k-\ell$. The last expression vanishes at both imaginary ends, since $\sum |u+k|^{-2}=O(1/|\Im u|)$ there.

At $u=0$ only $k=0,-\ell$ contribute poles. Hence the order is at most $2d$, and the function in (1) is a polynomial $Y_\ell$ in $X$ by matching negative powers and using Liouville's theorem on the remaining bounded periodic function. The constant is fixed by $Y_\ell(b+\pi^2/12)=0$. For the actual inversion we use only the negative powers in $u$. Regard their sum as a polynomial $S_\ell$ in $c=p(u)$ vanishing at $b$. Explicitly
$$
 \begin{aligned}
  L_\ell(u)&=H(\ell+u)+H(\ell-u)
       =\sum_{j\ge0} C_j u^{2j},\qquad
   C_j=2\sum_{s=1}^d B_s\binom{2s+2j-1}{2j}\ell^{-2s-2j},\\
  S_\ell(c)&=\sum_{k=1}^d (-4)^k(c-b)^k
                              \sum_{j=0}^{d-k}B_{k+j}C_j .
 \end{aligned}                                                       \tag{2}
$$
Thus $S_\ell$ is rational even though $Y_\ell$ in the slit variable involves $\pi^2$. Its leading coefficient is $A_\ell=C_0=2H(\ell)<0$ by the positive unit linear term and nonnegative coefficients of $P_n$, since $0\le p(\ell)<b$.

## 2. Inverting the product one degree at a time

Define
$$
    Q_\ell=S_\ell/A_\ell,\qquad
    D_\ell(u)=L_\ell(u)/A_\ell=\sum_{j\ge0}\delta_j(c-b)^{-j},
    \qquad
    \delta_j=(-1/4)^j C_j/A_\ell,\quad \delta_0=1.
$$
All of these expansions are at $u=0$, or equivalently at $c=\infty$.
By (2),
$$
             Q_\ell(c)=P_n(c)D_\ell(u)+O(1).
$$
Here $O(1)$ is at infinity for each fixed input. In particular the strictly positive powers of $c$ coincide. The key bound is
$$
           \boxed{\displaystyle
                      |\delta_j|<1/2\qquad(1\le j<d).}                \tag{3}
$$

To see why this suffices, write $P_n=\sum_{j=1}^d p_j c^j$, with $p_d=1$. Suppose the leading $k$ coefficients and $\delta_0,\ldots,\delta_{k-1}$ are known. Form
$$
   x_k=[c^{d-k}]\left(
           Q_\ell(c)-
            \left(\sum_{j=d-k+1}^d p_j c^j\right)
            \left(\sum_{r=0}^{k-1}\delta_r(c-b)^{-r}\right)\right).
$$
Exactly two missing terms can reach this degree. They give $x_k=p_{d-k}+\delta_k$. Since $p_{d-k}$ is an integer, round $x_k$ to the nearest integer to get it, then subtract to obtain $\delta_k$. Continue through $k=d-1$. The constant of $P_n$ is zero. For $d=1$ nothing is needed. In this procedure the $\delta_k$ need no auxiliary evaluation of $H$, and even the shift label can be discarded after forming $S_\ell$.

## 3. The bound for shifts at least two

Use the main cardioid
$$
                 c_1(\lambda)=\lambda/2-\lambda^2/4,\qquad
                 U=c_1(\mathbb D)\subset M .
$$
For $\Re z\ge1/2$, $p(z)=c_1(1-1/z)$ lies in $\overline U$, whence $|H(z)|\le2+1/2$. It follows that $|L_\ell(u)|\le5$ on $|u|\le\ell-1/2$.
On the other hand $|A_\ell|\ge 2(b-p(\ell))=1/(2\ell^2)$. Cauchy's estimate gives
$$
               |\delta_j|\le \frac{10\ell^2}{(2\ell-1)^{2j}}
                  \le\frac{40}{81}<\frac12\qquad(j\ge2,\ \ell\ge2).
$$

For $j=1$ use
$$
 \delta_1=-\frac{H''(\ell)}{4A_\ell},\qquad
 H''(\ell)=\frac{P_n''(p(\ell))}{4\ell^6}
                      -\frac{3P_n'(p(\ell))}{2\ell^4}.
$$
The nonnegative coefficients of $P_n$ are bounded by those of $\alpha(c)=(1-\sqrt{1-4c})/2$ by induction from $\alpha=\alpha^2+c$. Therefore $P_n'(p(\ell))\le\ell$ and $P_n''(p(\ell))\le2\ell^3$. The two terms in the second derivative have opposite signs. This gives $|H''(\ell)|\le 3/(2\ell^3)$ and $|\delta_1|\le 3/(4\ell)<1/2$.

## 4. The first shift

Write $Z_n(\lambda)=P_n(c_1(\lambda))=\sum_m z_m\lambda^m$ and $b_n=P_n(b)$. Now $p(1+u)=c_1(u/(1+u))$ and $A_1=-2b_n$. Expanding in $u$ gives
$$
      |\delta_j|=\frac1{4^j b_n}
            \left|\sum_{m=1}^{2j}(-1)^m\binom{2j-1}{m-1}z_m\right|. \tag{4}
$$
The multiplier circle has $|c_1|\le3/4$, so $|Z_n|\le3/2$ on it. Indeed exceeding $3/2$ forces escape at such parameters.
Insert the Fourier formula for $z_m$ in (4). The binomial kernel has modulus $|1-e^{-i\theta}|^{2j-1}$, giving
$$
   |\delta_j|\le\frac{3}{4b_n}
             \int_0^{2\pi}|\sin(\theta/2)|^{2j-1}\frac{d\theta}{2\pi}
       \le\frac{3}{4b_n\sqrt{\pi(j-1/2)}} .
$$
The last inequality follows by integrating $\cos x\le e^{-x^2/2}$ on $[0,\pi/2]$ after taking the indicated power. For $j\ge6$ the range $j<d$ requires $n\ge3$. Then $b_n\ge b_3=24305/65536$ and the last bound is below $1/2$ even using just $\pi>3$.

For $1\le j\le5$ the remaining check is finite. In fact $Z_n(\lambda)=\lambda/2+O(\lambda^{n+2})$ by the fixed point recurrence, so the first ten coefficients stabilize by $n=9$. In $\mathbb Z[x]/(x^{11})$ take $R_0=x-x^2$ and $R_{n+1}=R_n^2+x-x^2$. These are $Z_n(2x)$ modulo $x^{11}$. For $n=1,\ldots,9$ the maxima of
$$
  \left|\sum_{m=1}^{2j}(-1)^m\binom{2j-1}{m-1}
                                       2^{2j-m}[x^m]R_n\right|
$$
in order of $j=1,\ldots,5$ are
$$
                         2,\quad12,\quad208,\quad2535,\quad36092 .
$$
Each is at most $16^j/8$. This is an integer certificate, reproduced by [the exact checks](check_orbit_character.py). Dividing by $16^j b_n$ in (4) gives at most $2/5$ since $b_n\ge5/16$ for $n\ge1$.
This completes (3) at the first shift and hence the inversion.

## 5. Consequence for area

Write $\Psi(w)=w-1/2+\sum_{j\ge1} b_j^\Psi w^{-j}$ for the inverse exterior map of $M$, and $\Phi$ for its inverse. As Laurent germs at infinity,
$$
             P_n(c)=\Phi(c)^d+O(c^{1-d}) \qquad(n\ge1)
$$
by the [critical Faber calculation](ChordalHeat.md). Thus, if $\widetilde P_n$ is the decoded polynomial, the Laurent powers with leading term $c^j$ give
$$
       -\frac1j[c^{-1}]\widetilde P_n(c)^{j/d}=b_j^\Psi
                                      \qquad(1\le j\le 2d-3).
$$
Indeed the error in replacing the power by $\Phi^j$ is $O(c^{j+1-2d})$. In the latter coefficient substitute $c=\Psi(w)$ to obtain $[w^{-1}]w^j\Psi'(w)=-j b_j^\Psi$.

With $a=|M|/\pi$, the [area theorem](AtOne.md) now gives
$$
       a=\lim_{n\to\infty}\left(1-\sum_{j=1}^{2d-3}
                       \frac{([c^{-1}]\widetilde P_n^{j/d})^2}{j}\right).
$$
This is exact recovery of the classical finite sums from the same nonzero character at every depth. The strict rounding bound prevents any loss of information in passing to that mode. Conversely (2) constructs it from the original polynomial. Thus inversion alone supplies no additional equation on the limiting value.
