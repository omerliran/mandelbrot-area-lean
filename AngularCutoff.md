# How many angular frequencies retain the area?

Informal argument, 31 December 2026. Write $dm=dA/\pi$, $M=\{c: f_c^j(0)\text{ stays bounded}\}$ with $f_c(z)=z^2+c$, and $a=m(M)$. We use [exceptional nullity](swarm/exceptional/ZeroExceptional.lean) to pass from the attracting locus to the full area.

There is a sequence of **finite expressions using only arithmetic, $\pi$ and Gamma at algebraic arguments** which tends to $a$. The transition matrices use only one step of the quadratic recurrence. We give the expressions in [GammaGrid](GammaGrid.md). Here we prove the key restriction on any attempt to sum them by keeping only the first few angular frequencies. For the positive filters below, every fixed angular cutoff, even with the entire radial calculation done exactly, gives the same explicit value $1/16$. The actual area requires a cutoff growing faster than $\log n$ in the number $n$ of steps.

## 1. The angular cutoff

Let $Y_0=1$ and use the independent coefficients $v_j$ in
$$
                    Y_j=1+v_jY_{j-1}^2,\qquad 1\le j\le n.
$$
At $v_j=c$ we have $cY_j=f_c^{j+1}(0)$. Allow perturbations $v_j=c\exp(X_j+i\Theta_j)$ with real $X_j$ and angles $\Theta_j$. Use
$$
 h=\frac1{n+2},\qquad
 V_n=\int_{\mathbb C}|c|^{-4h}\,
    \mathbb E\left[\exp\left(2h\sum_{j=1}^n X_j\right)|Y_n|^{-4h}\right]dm(c).
                                                                    \tag{1}
$$
In this file take $|X_j|\le\delta_n\to0$, deterministic or random, independent of the angles. A larger class of unbounded perturbations is treated in GammaGrid. Take the $\Theta_j$ independent with the following density relative to $d\theta/(2\pi)$,
$$
  K_B(\theta)=\frac{|1+e^{i\theta}|^{2B}}{\binom{2B}{B}}
      =\sum_{k=-B}^B \frac{\binom{2B}{B+k}}{\binom{2B}{B}} e^{ik\theta}.
$$
Here $0\le B=B_n$ is an integer bounded by a fixed power of $n$. We prove
$$
 \boxed{\begin{aligned}
       V_n\longrightarrow a\quad &\Longleftrightarrow\quad
                                      B/\log n\longrightarrow\infty,\\
       B=o(\log n)\quad &\Longrightarrow\quad V_n\longrightarrow 1/16 .
 \end{aligned}}                                                      \tag{2}
$$
In fact the second implication holds for **any** nonnegative joint trigonometric polynomial density of degree at most $B$ in each coordinate, even for correlated angles. Section 7 extends this value to complex weights of bounded total variation. In the first equivalence we analyze precisely the displayed $K_B$.

## 2. Uniform integrability and large angular cutoffs

There is an absolute $C$ such that for any probability density with respect to angular measure bounded by $H\ge1$, any $z\in\mathbb C$ and $0<u\le1/2$,
$$
 \mathbb E|1+z e^{i\Theta}|^{-u}
    \le (CH)^u(1-u)^{-1}\min(1,|z|^{-u}).                            \tag{3}
$$
Indeed divide the modulus by $\max(1,|z|)$. Its probability of falling below $r\in(0,1)$ is at most $\min(1,CHr)$, by the chord length estimate on the unit circle. Integrate the tail of the negative power, or bound its decreasing quantiles by $(CH/t)^u$ at $0<t<1$.

Every nonnegative trigonometric polynomial density of degree at most $B$ is bounded by $2B+1$, by integrating against each unit character. In the joint version, conditioning one angle on any subset of the others still gives such a density almost surely, by integration and division by a scalar. Hence, conditioning on the first $n-1$ angles in (1), the last angle alone gives
$$
                      \mathbb E|Y_n|^{-8h}\le1+o(1)                 \tag{4}
$$
uniformly in the parameter and the $X_j$, since $h\log(2B+2)\to0$. Throughout, only sufficiently large $n$ are needed. Cauchy–Schwarz allows us to discard events with probability tending to zero at any given $c$. On $|c|\le16$ the integrand after expectation is bounded by $C(1+|c|^{-1})$. On $|c|>16$, for large $n$ we have $|v_j|\ge |c|/2$, giving
$$
                  |Y_j|\ge(|c|/4)^{2^j-1}.
$$
This makes the exterior contribution negligible and provides an integrable majorant. We can use dominated convergence or its upper limit version after these bounds.

For every $c\notin M$, the unperturbed recurrence reaches arbitrarily large modulus. Once $|Y_j|$ exceeds a fixed sufficiently large $R(c)$, for all later phases we have growth at least $|Y_{j+1}|\ge(|c|/4)|Y_j|^2$ and $(|c|/4)|Y_j|>2$. This applies for all large $n$ even with our radial perturbations. Reaching this threshold in the first half of the steps forces $|Y_n|^{-4h}\to0$ uniformly on that event. If $B\to\infty$, the first fixed number of angles tend to zero in probability for $K_B$, so this happens with probability tending to one. Thus the limiting density vanishes outside $M$ whenever $B\to\infty$.

If $c$ is in an attracting component and $c\ne0$, all sufficiently small perturbations keep $Y_j$ bounded independently of $j$. In fact the autonomous map $y\mapsto1+cy^2$ is conjugate by $y\mapsto cy$ to $f_c$, and its initial point goes to the attracting orbit. A sufficiently small closed disk at a point of that orbit maps strictly inside itself under the return, with all intermediate images bounded. Compactness and continuity keep these statements true for every block of coefficients sufficiently close to $c$, and for the first finite segment leading into the disk. As $K_B(\theta)$ is proportional to $\cos^{2B}(\theta/2)$, for each $\epsilon>0$ the chance of an angle outside $(-\epsilon,\epsilon)$ is $O_\epsilon((2B+1)e^{-c_\epsilon B})$, using the central binomial coefficient. When $B/\log n\to\infty$, all angles stay in the required interval with probability tending to one. The bounded orbits give a lower limit of at least one for the expectation of the negative power. Equation (4) gives the upper limit one. This proves the sufficient condition in (2).

## 3. The value obtained at low bandwidth

Let $I$ be an arc of normalized length $\ell>0$. For every trigonometric polynomial density $K$ as in the second claim we have
$$
   \int_I K\,\frac{d\theta}{2\pi}
        \ge \ell \exp\left(-\frac{2B\log 2+1}{\ell}\right).          \tag{5}
$$
To see this, multiply $K$ by $e^{iB\theta}$ to obtain an ordinary polynomial on the circle. The circle average of its log modulus is the log of the absolute leading coefficient plus the sum of $\log^+$ of the root moduli, by the elementary Jensen formula for a linear factor. Its maximum modulus is at most $2^{2B}$ times the exponential of that average, while the maximum is at least one. Hence $\int\log K\ge-2B\log 2$ with normalized measure. Now $\int\log^+ K\le1$, and Jensen on $I$ proves (5).

If $0<|c|<1/4$, then eventually every $|v_j|\le r$ with $r<1/4$. All $|Y_j|\le2$ and $|Y_j|\ge1-4r>0$. Thus the limiting density in (1) is one. For $|c|>1/4$ choose $r$ with $1/4<r<|c|$ and an angle tolerance $\epsilon>0$ so that $|v_j|\cos\epsilon>r$ for all large $n$. Given the previous state, choose the next angular interval of length $2\epsilon$ centered so $v_j Y_{j-1}^2$ is positive real at the midpoint. At zero take any such interval. A successful step gives
$$
                           |Y_j|\ge 1+r|Y_{j-1}|^2.
$$
The sequence starting at zero with this last recursion increases to infinity since there is no real fixed point. Hence $l=l(c)$ consecutive successes suffice for the threshold in §2 from any state. By (5) the conditional probability in each block is at least $\exp(-C(c)(B+1))$, independently of all past steps. Here we can condition also on all the radial perturbations. For $B=o(\log n)$, the probability of no success block among the first $\lfloor n/(2l)\rfloor$ blocks tends to zero by multiplying conditional failure bounds. With (4) this gives the second assertion of (2). In particular the normalized area missed is at least $3/8-1/16$ by the main cardioid alone.

## 4. A finite multiple of the logarithm still loses area

We give the argument for $K_B$ with $B\to\infty$ but $B\le C_0\log n$ along a subsequence. We show that the limiting density is zero on an open neighborhood of $c=-2$. This will suffice, since it tends to zero outside $M$ by §2 and has upper limit at most one everywhere except zero.

Use $x_j=cY_j$, so
$$
        x_0=c,\qquad x_j=c+e^{X_j+i\Theta_j} x_{j-1}^2.
$$
Near $-2$, reaching $|x|>10$ ensures subsequent uniform escape under all phases for large $n$, by taking $|c|<3$ and $e^{-\delta_n}>1/2$. Choose $\epsilon>0$ so small that $0<\epsilon<1$ and
$$
                    -2 C_0\log\cos(\epsilon/2)<1/4 .
$$
At $-2$ with $X_j=0$, from every $|x|\le10$ one can choose the next two angles in $(-\epsilon,\epsilon)$ to give a nonreal point. First make $-2+e^{i\theta}x^2$ nonzero, then the image as the second angle varies is a nondegenerate arc. Every nonreal point escapes the map $z\mapsto z^2-2$, since $z=w+1/w$ can be taken with $|w|>1$ and the next point uses $w^2$.

Thus after two such angles followed by finitely many zero angles the modulus exceeds ten. Continuity gives an open neighborhood of the starting point, two positive-length intervals within $(-\epsilon,\epsilon)$, and a neighborhood of zero for each later angle, giving the same escape for sufficiently close $c$ and small radial perturbations. A finite cover of $|x|\le10$ gives a common neighborhood of $-2$ and a common block length $l$ by extending shorter blocks arbitrarily after escape.

The density is at least $\cos^{2B}(\epsilon/2)$ throughout the first two intervals. Each subsequent neighborhood of zero has probability tending to one. Thus the uniform conditional probability of escape in one block is at least $c_1 n^{-1/2}$ for some $c_1>0$. The first half of the steps again suffices with probability tending to one. This proves the zero-density assertion by (4).

Every neighborhood of $-2$ contains an open subset of $M$. For example, for real $c$ close to $-2$ on the right the increasing sequence $u_0=0$, $u_{j+1}=\sqrt{u_j-c}$ tends to the positive fixed point $\beta(c)$ of $f_c$. At $-2$ we have $c^2+c=2>u_j$, while at any fixed $c$ slightly to the right we have $c^2+c<\beta(c)$ by differentiation at $-2$. By continuity $c^2+c=u_j(c)$ somewhere between, for $j$ sufficiently large. This is a superattracting return, persisting as an attracting orbit on a neighborhood. Consequently the upper limit of (1) on the indicated subsequence is strictly smaller than $a$. If $B/\log n$ fails to tend to infinity, take a bounded-ratio subsequence and then one with $B$ bounded or $B\to\infty$. Section 3 handles the former case. This proves necessity in (2).

## 5. Necessity for other positive filters

In fact the necessity of $B/\log n\to\infty$ holds for any nonnegative joint trigonometric polynomial density of degree at most $B\le n^C$ in each coordinate, concentrating at zero uniformly in the step. This means that for every $\epsilon>0$ the maximum over $j\le n$ of $\Pr\{|\Theta_j|>\epsilon\}$ tends to zero, using principal angles. Sufficiency under this general hypothesis is not asserted. The proof in §2 works for sufficiency if the **sum** of those probabilities tends to zero for every $\epsilon>0$.

For a density $K$ and a set $E$ whose complement has normalized length at most $s$, with $0<s<1/4$, we claim
$$
                 \int_E K\,\frac{d\theta}{2\pi}
                          \ge s(1-4s)^{4B}.                          \tag{6}
$$
Put $p(z)=z^BK$ on the unit circle, extended as a polynomial of degree at most $2B$, and $H=\max |p|\ge1$ there. At radius $\rho=1-4s$, choose a point with $|p|\ge\rho^{2B}H$, possible by the maximum principle applied outside that radius to $p(z)/z^{2B}$. The Poisson probability measure $\mu$ from this point has density at most $1/(2s)$, so $t=\mu(E)\ge1/2$. The Poisson bound for $\log|p|$ and Jensen on $E$ give
$$
      2B\log\rho+\log H
           \le t\log\left(t^{-1}\int_E K\,d\mu\right)+(1-t)\log H .
$$
Consequently $\int_E K\,d\mu\ge t H\rho^{2B/t}$, proving (6).

Suppose $B\le C_0\log n$ on a subsequence. Fix $s$ so small that $-8 C_0\log(1-4s)<1/2$. For $c$ sufficiently close to $-2$, the two angles of §4 can each be allowed **all but $s$** of the circle in normalized length. More precisely, take $t_0>0$ small enough that at the first step $|c+e^{X+i\theta}x^2|\ge t_0$ except on a set of length proportion at most $s$, uniformly in $|x|\le10$ and small $|X|$. This follows by the same chord estimate as in (3), since $|c|>1$. Unless we have already escaped, at the next step the coefficient of $e^{i\theta}$ has modulus at least $t_0^2/2$. Except on two short intervals around the zeros of the corresponding sine, of total length proportion at most $s$, the imaginary part of this rotating term has absolute value at least $(t_0^2/2)\sin(\pi s/2)$. Taking $|\Im c|$ less than half that gives a uniform lower bound on the absolute imaginary part of the output.

The compact set of such outputs still in the radius-ten disk escapes under $z^2-2$ in a bounded number of steps. This persists in a neighborhood and with all subsequent angles in a fixed neighborhood of zero for that many steps. Take consecutive blocks of a common fixed length in the first half of the orbit, say $N$ blocks in total. In block $j$ call this condition on the angles after the first two $G_j$. Uniform concentration gives $\Pr(G_j^c)=o(1)$ uniformly in $j$.

To allow correlations, let $A_j$ be the event of no escape through the preceding blocks. Condition on all radial variables, all preceding angles and all later angles of the current block after the first two. On $A_j\cap G_j$, use (6) first for the first angle and then for the second given the first. The conditional densities still satisfy the degree bound. Thus the conditional probability of escape in this block is at least
$$
                     s^2(1-4s)^{8B}\ge c_2 n^{-1/2}.
$$
Writing $P$ for the probability of surviving all $N$ blocks, we obtain
$$
     1\ge\sum_j\Pr(A_j\setminus A_{j+1})
       \ge c_2 n^{-1/2}\sum_j\Pr(A_j\cap G_j)
       \ge c_2 n^{-1/2}N(P-o(1)).
$$
This gives $P\to0$ as required in §4. Outside $M$ the first fixed number of steps still converge in probability to the autonomous ones. The uniform bounds of §2 also hold. This proves the stated necessity.

## 6. How much total angular degree is necessary?

For a trigonometric polynomial in $n$ variables let the total degree be the maximum $\sum |k_j|$ of the frequencies it contains. We can lower this substantially from $nB$ by allowing correlations. In the class of nonnegative joint densities concentrating uniformly in the sense of §5, the following two conditions on the coordinate and total degree budgets $B\le n^C$ and $T$ are together **necessary and sufficient for existence** of filters giving the area in (1),
$$
                    B/\log n\longrightarrow\infty,\qquad
                    T/n\longrightarrow\infty .                       \tag{7}
$$

For necessity of the second condition suppose $T\le C_1 n$ on a subsequence. There are at most $2^n\binom{T+n}n\le C_2^n$ possible frequencies by counting absolute values. Since every Fourier coefficient has modulus at most one, this also bounds the density. For a sufficiently small fixed interval about zero of normalized length $\epsilon$, the set on which at least half the angles are in that interval has uniform measure at most $2^n\epsilon^{n/2}$. Its probability under the density must tend to zero when $2C_2\sqrt\epsilon<1$. But the expected fraction of angles outside tends to zero by uniform concentration. This contradiction and §5 prove necessity.

For sufficiency take $b=\lfloor B/2\rfloor$ and choose integers $r=r_n$ with
$$
             r\to\infty,\qquad r=o(\sqrt b),\qquad nr=o(T).
$$
For instance take the integer part of the smaller of $b^{1/4}$ and $\sqrt{T/n}$ for sufficiently large $n$. On the circle convolve the triangular function $(1-|\theta|/\delta)_+$, $\delta=\pi/r$, with $K_b$. Its Fourier coefficients are
$$
            c_k=\frac{\delta}{2\pi}
                   \left(\frac{\sin(k\delta/2)}{k\delta/2}\right)^2
                             \binom{2b}{b+k}\bigg/\binom{2b}{b}
                               \quad(|k|\le b),                     \tag{8}
$$
with value by continuity at zero. Denote the convolution by $F$. Then $\sum c_k^2\asymp 1/r$ and $\sum |k|c_k^2=O(1)$. The upper bounds follow by splitting $|c_k|\le C r^{-1}\min(1,r^2/k^2)$ at $r$. For the lower bound the binomial ratio is bounded below for $|k|\le r$ by its finite product and $r=o(\sqrt b)$. The sinc there is bounded away from zero.

The probability density $|F|^2/\|F\|_2^2$ has mass at most $C_\epsilon r (2b+1)^2 e^{-c_\epsilon b}$ outside any fixed $(-\epsilon,\epsilon)$ for large $n$, by the support of the triangular function and the bound for $K_b$. Thus under its product probability all angles stay in that interval with probability tending to one. Form the product of the $n$ copies of $F/\|F\|_2$, and **before squaring** discard its Fourier terms of total degree above $\lfloor T/2\rfloor$. Its squared $L^2$ error is the probability of exceeding that cutoff in $n$ independent samples of $|k|$ with probabilities proportional to $c_k^2$. This is $O(nr/T)=o(1)$ by the moment bounds. Normalize the retained polynomial in $L^2$ and use its squared modulus as the joint density. The $L^1$ distance of the densities tends to zero by Cauchy–Schwarz. The new density meets both degree budgets. The probability that all angles stay in any fixed interval about zero still tends to one, so §2 proves the area limit.

The total degree result concerns filters in the stated class. For example averaging over a common rotation before measuring concentration would change the hypothesis. Allowing signed combinations with unbounded variation is a separate problem.

## 7. A bound for signed filters

For $B=o(\log n)$ the limit $1/16$ persists with complex trigonometric polynomials of integral one, coordinate degrees at most $B$ and **uniformly bounded $L^1$ norm**, in place of the joint angular density. Indeed take the probability proportional to its modulus. Conditional on all other angles, each angle has density proportional to the modulus of a polynomial of degree at most $2B$ on the circle, after removing a unit phase. The proof of (5) used only that modulus. The upper bound $2B+1$ also holds since the modulus of every coefficient of the polynomial is at most the integral of its modulus. By conditioning again, both probability estimates hold given only the past, since the bounds are uniform over arcs of the indicated length. Thus §§2–3 apply to this probability, giving a vanishing contribution even in absolute value outside $|c|\le1/4$ after restoring the bounded norm. Inside the disk the integrand before angular integration tends to $|c|^0=1$ uniformly in all angles for each nonzero $c$. The integrable bounds and normalization prove the claim.
