# The half-degree correction to the Gaussian trace

Informal proof, 28 December 2026. Here is a sharper version of [Sections](Sections.md) (3) with a sign and an exact remainder. For **any** complex polynomial $p$ of degree $D\ge2$ and any $s>0$, put
$$
 I_p(s)=\int_{\mathbb C}\frac{s}{s+|p(z)|^2}\,\frac{dA(z)}{\pi},
 \qquad L(t)=\operatorname{Tr}\frac{s}{s+p(Z/\sqrt t)^*p(Z/\sqrt t)}
$$
where $Z e_j=\sqrt{j+1} e_{j+1}$ on the unit oscillator space. Thus $L(t)$ is the full Gaussian trace at scale $t>0$. Then
$$
 \boxed{\displaystyle 0<t I_p(s)-L(t)<\frac D2,\qquad
            \frac{L(t)+D/2}{t}\ \downarrow\ I_p(s).}                 \tag{1}
$$
The upper error bound becomes sharp in the limit $t\to\infty$ for each fixed $p,s$. The argument below proves the inequality at every scale, including scales where a fixed-degree expansion would give no useful estimate.

For $p=P_n$, $s\to\infty$, $\log s=o(D)$, Sections already proves $I_p(s)\to |M|/\pi$. An exact summation of $L(t)$ and the positive remainder in (1) would hence give a route to the area. We exhibit both pieces and prove the estimate without finding that summation.

## 1. Operators and trace rules

Write $d=Z^*$, $[d,Z]=I$ and
$$
 M=p(Z/\sqrt t)/\sqrt s,\quad K=[d,M]=p'(Z/\sqrt t)/\sqrt{st},
 \quad B=(I+M^*M)^{-1},\quad C=(I+MM^*)^{-1},\quad
 X=C^{1/2}K B^{1/2}.
$$
In the analytic Gaussian space $M$ is polynomial multiplication. It is injective with closed range $J$ of codimension $D$. Indeed, its range consists precisely of the functions vanishing at its zeros with their multiplicities. Division gives an entire function which is square integrable since the reciprocal is bounded outside a disk. The vanishing conditions are continuous and independent by Gaussian evaluation and polynomial interpolation. By polar decomposition,
$$
                    \operatorname{Tr} C=\operatorname{Tr} B+D=L(t)+D .
$$

Here are details justifying the trace operations. Give sequences the Hilbert norms $\|x\|_a=\|W^a x\|_2$ for integer $a$, $W e_j=\sqrt{j+1}\,e_j$. A polynomial of degree $r$ in $d,Z$ costs $r$ weights, mapping the space of index $a$ continuously to index $a-r$ by its finite bands. The domains of $M,M^*$ are the space of index $D$, with equivalent graph norms. Indeed the highest shift controls this norm up to finitely many entries, with lower powers absorbed by interpolation. Conversely if the formal image of an $\ell^2$ sequence is in $\ell^2$, solve for the leading shift, gaining at least one weight at a time up to $D$ by moving the lower terms to the right. Finite sequences are dense for the weighted norm, so the formal adjoint gives the Hilbert adjoint.

Both inverses $B,C$ gain $2D$ weights at every index. Their coercive forms give the gain from $-D$ to $D$. Each operator being inverted is $\gamma W^{2D}$ plus terms costing at most $2D-1$ weights, $\gamma>0$, by its finite bands. Solving for this diagonal term repeatedly gives the assertion for input indices above $-D$, and duality handles the lower ones. The bounds are locally uniform in $s,t>0$ and the inverse identity gives norm differentiability between the indicated spaces. A gain greater than two implies trace class, and greater than one implies Hilbert-Schmidt, by the diagonal of $W$.

For any product $A_1 A_2$ of total gain $k>2$, with $A_1$ costing $r$ weights (possibly negative), the factors $A_1 W^{-r}$ and $W^r A_2 W^k$ are bounded. The diagonal double sum is absolutely convergent by Cauchy-Schwarz on each row-column pair followed by $\sum_j(j+1)^{-k/2}<\infty$. This permits cyclic rotation. All commutator identities below hold first on rapidly decreasing sequences. Traces with $B^{1/2},C^{1/2}$ can be interpreted by combining adjacent square roots or using $K B^{1/2}$ bounded and $C^{1/2}$ Hilbert-Schmidt.

## 2. Two exact moments

We claim
$$
 \begin{aligned}
        t L'-L&=\operatorname{Tr} B X^* X ,\\
        L+D-t L'&=\operatorname{Tr} (I-B) X^*X .
 \end{aligned}                                                       \tag{2}
$$
For $V=B,C$ summation of the oscillator diagonal gives
$$
       \operatorname{Tr} Z[d,V]=
       \sum_{j\ge1}j(V_{jj}-V_{j-1,j-1})=-\operatorname{Tr} V .
$$
The terminal term vanishes since $V_{jj}=O((j+1)^{-D})$. The commutators below ensure that $Z[d,V]$ itself gains $2D$ weights. Since $[d,M^*]=0$,
$$
 [d,B]=-B M^* K B,\qquad [d,C]=-C K M^* C.
$$
Also $t M'=-Z K/2$. Consequently
$$
 \begin{aligned}
 L-tL'&=\Re\operatorname{Tr}[Z,B M^*]K B,\\
 L+D-t L'&=\Re\operatorname{Tr}[Z,C]K M^* C .
 \end{aligned}
$$
Indeed differentiating each inverse gives $t L'=\Re\operatorname{Tr} B M^* Z K B=\Re\operatorname{Tr} C Z K M^* C$. Now
$$
         [Z,B M^*]=-B K^* C,\qquad [Z,C]=C M K^* C .
$$
Substitute and use $M^* C^2 M=B-B^2$ to obtain (2).

Adding the identities proves $\operatorname{Tr}X^*X=D$. Apply this equality after replacing $M$ by $\sqrt u\,M$ and differentiate in $\log u$ at $u=1$. The inverse derivatives are $B^2-B$ and $C^2-C$, and $K$ scales with $\sqrt u$. We get
$$
       \operatorname{Tr}CXX^*+\operatorname{Tr}B X^*X=D.              \tag{3}
$$
In particular, writing $\Delta=\operatorname{Tr}CXX^*-\operatorname{Tr}B X^*X$,
$$
          -\frac{d}{dt}\frac{L+D/2}{t}=\frac{\Delta}{2t^2}.          \tag{4}
$$
The ordering $C\ge B$ alone would not decide the sign of $\Delta$ because the two products involving $X$ differ.

## 3. Positivity from division

Let $M^\dagger$ denote division by $M$ on $J$, extended by zero on $J^\perp$, and set
$$
      V=K M^\dagger,\qquad T=V^*V-VV^*,\qquad Q=I-C.
$$
The operator $V$ is compact since division gains $D$ weights from index zero by graph norm equivalence and $K$ costs $D-1$. Crucially,
$$
                        T|_{J}\ \ge0                                \tag{5}
$$
as a compressed quadratic form. On $J$ the map $V$ is multiplication by the meromorphic function given by the quotient of the two symbols $K/M$. Thus for $f,g\in J$,
$$
   |\langle f,Vg\rangle|\le\|Vf\|\,\|g\|
$$
by moving the complex conjugate multiplier onto $f$ in the scalar Gaussian integral. Since $V$ vanishes on $J^\perp$, taking the supremum gives (5).

Also $T$ is trace class with trace zero. Here are details since $V$ need not be Hilbert-Schmidt. The negative spectral subspace of $T$ has dimension at most $D$ by (5). Use projections of rank $n$ onto the first $n$ eigenvectors of $VV^*$ in decreasing order of positive eigenvalues. On these projections the partial trace of $T$ is nonpositive, since $V^*V$ has the same positive eigenvalues and its trace on any rank-$n$ projection is at most their first $n$ terms. Include also any fixed $k$ orthonormal vectors of $\ker VV^*$, raising the upper bound by at most $k$ times the $(n+1)$st eigenvalue. Let $n$ and then $k$ increase to exhaust the space. Applying this to the positive and negative parts proves trace class and $\operatorname{Tr}T\le0$. Reversing the roles of $VV^*$ and $V^*V$ gives the reverse inequality. The finite rank case is immediate.

Write $M=U|M|$ and take an orthonormal eigenbasis of $Q$ with eigenvalues $0\le r_i<1$, using compactness of $C$. We have $C U=U B$, $U U^*=P_J$ and $X=C^{1/2}V Q^{1/2}U$. Hence
$$
    \Delta=\sum_{i,j}(1-r_i)r_j(r_j-r_i)|V_{ij}|^2 .
$$
Use $\phi(x)=x^2/2-x^3/3$ and the identity
$$
  (1-x)y(y-x)=\phi(y)-\phi(x)+(y-x)^2(1/2+(y-x)/3).
$$
It gives the exact nonnegative decomposition
$$
 \boxed{\displaystyle
   \Delta=\operatorname{Tr}\phi(Q)T+
       \sum_{i,j}(r_j-r_i)^2\left(\frac12+\frac{r_j-r_i}3\right)
                                                 |V_{ij}|^2 .}       \tag{6}
$$
Indeed $\phi(Q)-\phi(1)I$ is trace class since $C$ is, which gives absolute convergence of the difference terms and the stated trace using $\operatorname{Tr}T=0$. This trace is nonnegative by (5) since $\phi(Q)$ is positive and supported on $J$. The sum is at least $\|[Q,V]\|_{\rm HS}^2/6$. It is strictly positive, for otherwise $V$ would preserve $J=(\ker Q)^\perp$. But $V(M e_0)=K e_0$ is a nonzero polynomial of degree $D-1$ and cannot belong to $J$.

Combining (4) and (6) with $L(t)/t\to I_p(s)$ from Sections gives
$$
 \boxed{\displaystyle
            I_p(s)=\frac{L(t)+D/2}{t}
                       -\frac12\int_t^\infty \Delta(u)\,\frac{du}{u^2}.} \tag{7}
$$
This proves (1) with the non-strict lower bound of Sections. Strictness follows below from (2).

## 4. Fixed degree

For fixed $p,s$, $\Delta(t)=O_{p,s}(1/t)$ for $t\ge1$. To verify this put $M_j=\operatorname{ad}_d^j M$, $K_j=M_{j+1}$. Moving powers of $d$ past powers of $Z$ gives
$$
 \begin{aligned}
  CK-KB
   &= C\big(K[M^*,M]-M[M^*,K]\big)B\\
   &= C\sum_{j=1}^D (K M_j-M K_j) M_j^* B/j! .                         \tag{8}
 \end{aligned}
$$
For the first line use $KM=MK$, and for the second the finite Leibniz formula $[M^*,F]=\sum_{j\ge1}(\operatorname{ad}_d^j F)M_j^*/j!$ for a polynomial $F$ in $Z$. Each $M_j$ is $t^{-j/2}$ times a fixed polynomial of degree $D-j$ in $Z/\sqrt t$, with derivatives beyond the degree zero.

For $W_t e_k=(1+k/t)^{1/2} e_k$, both $W_t^{2D} C$ and $W_t^{2D}B$ are bounded uniformly in $t\ge1$. Indeed a word of length $r$ in $Z/\sqrt t,d/\sqrt t$ is bounded on each sequence by a constant times its $W_t^r$ norm, since each shift factor at index $k$ is at most $\sqrt{1+r}(1+k/t)^{1/2}$. The leading terms of $MM^*,M^*M$ are positive multiples of the diagonal entries
$$
       \frac{k(k-1)\cdots(k-D+1)}{t^D},
       \qquad \frac{(k+1)\cdots(k+D)}{t^D}
$$
respectively. Each controls $(1+k/t)^D$ up to a fixed additive and multiplicative constant. All remaining terms cost at most $2D-1$ weights and can be absorbed using $x^{2D-1}\le\epsilon x^{2D}+C_\epsilon$ for $x\ge1$. Apply the resulting estimates to $C f,B f$.

By adjoints the same bounds hold on the other side. In (8) each polynomial to the left of $M_j^*$ has degree at most $2D-j-1$ and carries a factor $t^{-(j+1)/2}$. This proves $\|CK-KB\|=O_{p,s}(t^{-3/2})$. Therefore
$$
 |\Delta|=|\operatorname{Tr}X^* C^{1/2}(CK-KB)B^{1/2}|
       \le \sqrt{D}\sqrt{\operatorname{Tr} C}\,\|CK-KB\|
       = O_{p,s}(1/t),
$$
using $\operatorname{Tr} C\le D+t I_p(s)$. Integration in (7) yields
$$
             L(t)=t I_p(s)-D/2+O_{p,s}(1/t).
$$
The constants in this last fixed-polynomial estimate can depend on all the coefficients. Formula (1) has no such dependence. The limiting value for the increasing degrees of the quadratic orbit remains open.

## 5. A bounded range of scales for the orbit

Write
$$
          b_p(x)=\left.\frac1D\operatorname{Tr} B X^*X
                                   \right|_{t=D/x},\qquad x>0 .
$$
The normalization $s$ is fixed for each polynomial. By (2),
$$
      -\frac{d}{dx}\left(\frac{L(D/x)}{D/x}\right)=b_p(x),
         \qquad 0<b_p(x)<1/2 .                                      \tag{9}
$$
The upper bound follows from (3) and (6), the strict positivity from injectivity of $B$ and $\|X\|_{\rm HS}^2=D$. Since $L(t)/t\to0$ as $t\downarrow0$, we have
$$
          I_p(s)=\int_0^\infty b_p(x)\,dx,\qquad
       \frac{L(t)}t=\int_{D/t}^\infty b_p(x)\,dx .                   \tag{10}
$$
To see the small-$t$ limit use $\|M f\|\ge c_{p,s}t^{-D/2}\|W^D f\|$. For small $t$ the leading term satisfies it and the rest are smaller by $O_{p,s}(\sqrt t)$. Thus $B\le C_{p,s}t^D W^{-2D}$, whose trace is $O_{p,s}(t^D)$.

For monic $p$, normal ordering gives
$$
     M^* M=\sum_{j=0}^D M_j M_j^*/j!\ \ge\
                             D!/(s t^D)\,I .
$$
Here $M_0=M$ and the estimate uses the term $j=D$. By the first moment $\operatorname{Tr}X^*X=D$,
$$
           b_p(x)\le\|B\|\le
            \left(1+\frac{D!}{s}(x/D)^D\right)^{-1}
                              \le s(e/x)^D .
$$
It follows that for $y>0$,
$$
             \int_y^\infty b_p(x)\,dx\le
                     \frac{s y}{D-1}(e/y)^D.                         \tag{11}
$$
Taking any fixed $y>e$, this tends to zero when $\log s=o(D)$ as $D\to\infty$. By (9) the same conclusion holds at $y=e$, by letting the fixed $y$ decrease to $e$ after taking the upper limit. For the orbit polynomials this proves
$$
 \boxed{\displaystyle
       \frac{|M|}{\pi}=\lim_{n\to\infty}\int_0^e b_{P_n}(x)\,dx
             \qquad(s\to\infty,\ \log s=o(2^n)).}                   \tag{12}
$$
Here $M$ in the area denotes the Mandelbrot set. For example $s=n+1$ gives a tail at most $e(n+1)/(2^n-1)$ outright. This bound controls the discarded scales and says nothing about the speed at which $I_{P_n}(s)$ tends to the area. The integral on the bounded interval still needs an independent evaluation.
