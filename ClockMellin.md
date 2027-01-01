# The derivative polynomial joins the two Laplace scales

Informal argument, 1 January 2027. Use $P_0(c)=c$, $P_{j+1}=P_j^2+c$, $dm=dA/\pi$ and $a=m(M)$. Write
$$
        D_n(c)=\prod_{j=0}^{n-1}2P_j(c),\qquad
        d=2^n-1,\qquad L=d/n,\qquad n\ge2.
$$
The rate in this calculation is $|D_n|^{2/n}$. It uses the derivative of the $n$th dynamical iterate at the critical **value**, with parameter held fixed. The degree of $D_n$ in $c$ is $d$. Put
$$
        I_n(q)=\int_{\mathbb C} e^{-q |D_n|^{2/n}}dm,\qquad
        J_n(s)=\int_{\mathbb C}|D_n|^{-2s/n}dm
          =\frac1{\Gamma(s)}\int_0^\infty I_n(q)q^{s-1}dq ,
$$
where $q>0$ and $1/L<\Re s<1$. Continue $J_n$ meromorphically below.

There are two different limiting series. For the inverse exterior map $\Psi(w)=w+b_0+\sum_{j\ge1}b_j w^{-j}$ set $e_j=j|b_j|^2$. For each attracting component $U$ put $p_U=\operatorname{per}(U)$ and use its inverse multiplier chart $g_U(v)=\sum_{j\ge0} u_{U,j}v^j$. Define
$$
      E_k=\sum_{p_U j=k} j|u_{U,j}|^2,\qquad
       \sum_{j\ge1}e_j=1-a,\qquad \sum_{k\ge1}E_k=a .
$$
These are the exterior series of [LaplaceStep](LaplaceStep.md) and the interior series of [CenterResidues](CenterResidues.md). We use the [joint exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean), which makes the second area identity exhaustive.

Define
$$
     H(s)=\sum_{k\ge1}\frac{k E_k}{k-s},\qquad
     B(t)=\frac{t}{t-1}-\sum_{j\ge1}\frac{t e_j}{t+j}.
$$
Both are meromorphic. In the respective integral ranges $H$ is a multiplier moment and $B$ is the full Green integral of [DirichletVariance §3](DirichletVariance.md). We will prove the simultaneous formula
$$
 \boxed{\displaystyle
       16^s J_n(s)=16^s H(s)+B(Ls)-a+\frac{2^{2/L}-1}{Ls-1}+o(1) .}                        \tag{1}
$$
For example the error tends to zero uniformly on $\Re s\ge0$, $|s|\le A$, away from fixed neighborhoods of the positive integers, **including the range where $Ls$ is small**. At $Ls=1$ the polar coefficients match and we take the difference with the poles removed. Sections 2–3 give the precise extension.

We also prove a structural obstruction for the single limiting Laplace function,
$$
        T(q)=\lim_{n\to\infty}I_n(q)
                 =\sum_{k\ge1} kE_k\int_0^1 e^{-qu}u^{k-1}du ,
                             \qquad q>0 .                            \tag{2}
$$
This function extends to an entire function with $T(0)=a$. All the derivatives of its distinct positive affine rescalings are jointly algebraically independent over $\mathbb C(q)$. The same holds for rational substitutions tending to positive infinity. This is an obstruction to closing the recurrence by a fixed algebraic relation among such functions. It places no such restriction on their values at one argument.

## 1. The derivative rate

On a component $U$ let $\rho(c)$ denote the attracting multiplier and set $r(c)=|\rho(c)|^{2/p_U}$. Then
$$
    |D_n(c)|^{2/n}\ \longrightarrow\
          \begin{cases} r(c)& c\in U,\\ +\infty& c\notin M .\end{cases}
$$
Indeed on a noncentral attracting parameter, the orbit approaches each of the nonzero points of the attracting cycle along its phase. Average the logarithms over the phases. At a center one factor is eventually zero. For an escaping parameter the orbit grows doubly exponentially after a finite number of steps.

The limit (2) follows by dominated convergence. For $|c|\ge4$ we have $|D_n|\ge4^n (|c|/2)^d$ by induction on the critical orbit, giving an integrable bound at fixed $q>0$. On the bounded part use exceptional nullity. In multiplier coordinates the area element on $U$ is $|g_U'(v)|^2 dm(v)$, so angular integration and the substitution $u=|v|^{2/p_U}$ give
$$
      \int_{\mathcal H} \varphi(r(c))\,dm(c)
             =\int_0^1 \varphi(u)\sum_{k\ge1}k E_k u^{k-1}du          \tag{3}
$$
for nonnegative measurable $\varphi$. Here $\mathcal H$ denotes the union of the components. This is the derivative of the distribution calculated in [ClockTrace (3)](ClockTrace.md). Thus (2) is entire by the finite mass on $[0,1]$, and $H(s)=\int_{\mathcal H} r^{-s}\,dm$ for $\Re s<1$.

### Both scales occur in one probability measure

Write $L_n^*=L_{2^{-n}D_n}$ for the real random variable of [RieszStep (3)](RieszStep.md) applied to the monic polynomial $2^{-n}D_n$. Use
$$
                X_n=\log4+2L L_n^* .
$$
In particular the random polynomial and two independent beta variables in that construction give a direct probabilistic model. Exactly,
$$
       \Pr(X_n\le y)
             =e^{(\log4-y)/L}\,m\{|D_n|^{2/n}\le e^y\}.               \tag{4}
$$
If $Z$ is independent with Gamma shape $1+1/L$ and rate one, integration of this distribution function gives
$$
   I_n(q)=4^{-1/L}\Gamma(1+1/L)\,q^{-1/L}
                         \Pr(Z\ge q e^{X_n}).
$$
Indeed apply the layer integral of $e^{-q u}$ with respect to the sublevel area at $u$ and put $z=qu$.

On the extended real line, with $\operatorname{Exp}(k)$ having rate $k$ and the minus sign denoting reflection, we have
$$
 \boxed{\begin{aligned}
      X_n&\ \Rightarrow\ \sum_{k\ge1} E_k\,(-\operatorname{Exp}(k))
                                                 +(1-a)\delta_{+\infty},\\
      X_n/L&\ \Rightarrow\ a\delta_0+
                             \sum_{j\ge1}e_j\,\operatorname{Exp}(j+1).
 \end{aligned}}                                                      \tag{5}
$$

For the first law, on bounded sets the pointwise limit of the rate and (3) give the distribution function at each finite $y$ as $\sum_k E_k\min(1,e^{ky})$. No level has an atom at a finite $y$. For the second, if $y>0$ the test in (4) at $Ly$ has limiting sublevel $\{2G\le y\}$ with $G$ the parameter Green function. In fact
$$
        \frac2d\log |D_n|\to 2G\quad\text{off }M ,
$$
since there $2^{-j}\log|P_j(c)|\to G(c)$ and $\sum_{j<n}2^j=d$. On $M$ we have $|D_n|\le4^n$, which suffices for $y>0$. The planar area of each positive Green level is zero and the earlier escape bound localizes the sublevels to a fixed disk for each $y$. Multiplication by $e^{-y}$ and the exterior area formula give $1-\sum_j e_j e^{-(j+1)y}$. For $y<0$ use the first limit and send a fixed lower threshold to $-\infty$.

Thus the original negative part of the distribution and the expanded positive part account for the entire limiting probability. For instance, for any $u_n\ge0$ with $u_n=o(L)$, $\Pr(X_n\le u_n)\to a$ by squeezing at zero on the first scale and at arbitrarily small positive levels on the second. There is no additional mass moving to $+\infty$ more slowly than $L$.

For $1/L<\Re s<1$ this same random variable gives
$$
              J_n(s)=4^{-1/L}\frac{s}{s-1/L}
                            \mathbb E e^{-(s-1/L)X_n}.                \tag{6}
$$
This follows from (4) by the layer integral of $u^{-s}$. The only finite singularities of the defining integral are at centers of exact period $p\le n$, with zero multiplicity $\lfloor n/p\rfloor$. Indeed each factor has simple roots by reduction modulo two, and a center is a root at exactly the orbit times divisible by its period. This proves the integrability used in (6).

## 2. The part below a single lemniscate

Use the cutoff
$$
       \Omega_n=\{|D_n|\le4^n\},\qquad
              J_n^-(s)=\int_{\Omega_n}|D_n|^{-2s/n}\,dm .
$$
The sets contain $M$ and their areas tend to $a$ by the pointwise escape and the uniform disk bound. We claim
$$
                   J_n^-(s)\longrightarrow H(s)                       \tag{7}
$$
locally uniformly on the complex plane away from the positive integers, after meromorphic continuation. At each fixed positive integer $k$, for all sufficiently large $n$ the only possible nearby poles come from components with $p\mid k$, and have positions
$$
                       s=\frac{(k/p)n}{\lfloor n/p\rfloor}.
$$
The sum of their residues tends to $-k E_k$.

The key bound is the [cubic estimate](Cubic.md), [proved in Lean](MandelbrotArea/CubicOrbit.lean). When there is no attracting cycle of period at most $n$, $|D_n|\ge(n+1)^{-3}$. On $U$ of period $p$ write $m=\lfloor n/p\rfloor$ and
$$
                D_n(g_U(v))=v^m B_{U,n}(v).
$$
The second factor is holomorphic without zeros. At a boundary point no attracting cycle exists, by openness and disjointness of the components. Thus the minimum modulus principle, and the bound on $M$ above, give
$$
                     (n+1)^{-3}\le |B_{U,n}|\le4^n.                 \tag{8}
$$
Here one may use the [analytic multiplier collar](MandelbrotArea/AnalyticCollar.lean) or take inner circles tending to the boundary and use compactness.

On $\Omega_n\setminus M$ the integrand is uniformly bounded when $s$ stays in a compact set by the same bounds on $|D_n|$. This part tends locally uniformly to zero. If $|s|\le A$ and $p>2A$, (8) bounds the absolute value of the integral on $U$ by
$$
            C_A\int_{|v|<1}|v|^{-2A/p}|g_U'(v)|^2\,dm(v)
                = C_A\sum_{j\ge1}\frac{j^2 |u_{U,j}|^2}{j-A/p}
                \le 2 C_A m(U).
$$
Hence the tail can be taken uniformly small, including after summing over periods.

Fix one of the remaining finitely many components. Let $l_n=n^{-1}\log B_{U,n}$ with imaginary part of the value at zero in $[-\pi/n,\pi/n]$. This tends to zero locally uniformly in the disk. Indeed its real part tends to zero away from zero by the convergence of the orbit rate and $m/n\to1/p$. These real parts are uniformly bounded by (8), so the holomorphic functions form a normal family on compact subdisks, by the disk estimate for a holomorphic function with bounded real part and bounded value at zero. Every subsequential limit has zero real part and zero imaginary part at zero.

For a fixed $0<r<1$ the annulus $r\le|v|<1$ now presents no difficulty by domination. In the inner disk expand
$$
        g_U'(v)e^{-s l_n(v)}=\sum_{j\ge1} b_{j,n}(s)v^{j-1},\qquad
                 b_{j,n}^*(s)=\overline{b_{j,n}(\bar s)} .
$$
Angular integration gives the meromorphic expression
$$
       \sum_{j\ge1}
              b_{j,n}(s)b_{j,n}^*(s)
              \frac{r^{2(j-sm/n)}}{j-sm/n}.
$$

Uniform Cauchy estimates on a slightly larger disk give a geometric majorant for the tail on compact $s$-sets. For fixed $j$, $b_{j,n}(s)\to j u_{U,j}$ locally uniformly. The poles are as stated, and the residue at $s=jn/m$ for $m>0$ tends to $-p j^2 |u_{U,j}|^2$. This proves (7), including the assertion about residues. In particular, if $n$ is divisible by all periods up to a chosen cutoff, the poles of interest through that cutoff need no shifting.

## 3. The exterior part and the cancellation at zero

Let $A_n=2^{-n}D_n$, monic of degree $d$, and $R_n=2^{1/L}$. The exterior of $\Omega_n$ has inverse coordinate
$$
         A_n(\Psi_n(w))=w^d,\qquad
       \Psi_n(w)=w+b_{n,0}+\sum_{j\ge1}b_{n,j} w^{-j},
                                  \qquad |w|>R_n .
$$
Indeed all roots are in the connected set $M$, where $|A_n|\le2^n$. Every component of a strict polynomial sublevel contains a root, so the sublevels for thresholds above $2^n$ are connected. All critical values therefore have modulus at most $2^n$, and the inverse is univalent on the stated exterior, as in [Heat §2](Heat.md#2-continuation-and-the-area). Use
$$
                 e_{n,j}=j |b_{n,j}|^2 R_n^{-2j}.
$$
We have $(e_{n,j})\to(e_j)$ in $\ell^1$. The total masses converge by
$$
               \sum_j e_{n,j}=R_n^2-m(\Omega_n)\to 1-a.
$$

Each fixed coefficient also converges. At infinity $A_n^{1/d}$ is the geometric mean of $P_i^{1/2^i}$ for $0\le i<n$ with weights $2^i/d$, taking all leading coefficients one. These factors converge normally near infinity after dividing out the leading power, by the usual escape-coordinate product. The same convergence holds for the mean by taking logarithms of the factors divided by that power. Inversion of germs gives coefficient convergence to $\Psi$. Nonnegativity and convergence of the sums give the $\ell^1$ claim.

Writing $t=Ls$, integration in the exterior coordinate gives the exact formula
$$
  16^s(J_n(s)-J_n^-(s))
            =\frac{R_n^2}{t-1}+\sum_{j\ge1}\frac{j e_{n,j}}{t+j}.      \tag{9}
$$
Indeed the constant radial term from $|\Psi_n'|^2$ gives $R_n^{2-2t}/(t-1)$ and the $j$th gives $j^2 |b_{n,j}|^2 R_n^{-2j-2t}/(t+j)$ before including the leading normalization $4^{-s}$. The additional factor $R_n^{-2t}$ is $4^{-s}$. The calculation holds first for $\Re t>1$ and then by meromorphic continuation.

Throughout $\Re t\ge0$ the sum in (9) differs from $\sum j e_j/(t+j)$ by at most the $\ell^1$ error above. The same conclusion holds up to a fixed factor in any closed angular sector avoiding the negative real ray, and on fixed compact sets avoiding the negative integers. Now
$$
              \frac1{t-1}+\sum_{j\ge1}\frac{j e_j}{t+j}=B(t)-a .
$$
Together with (7) and the explicit correction $(R_n^2-1)/(t-1)$ this proves (1). In particular,
$$
 \begin{aligned}
     J_n(t/L)&\to B(t) &&\text{for fixed }t\notin\{1,-1,-2,\ldots\},\\
     J_n(s)&\to H(s) &&\text{for fixed }\Re s>0,\ s\notin\mathbb N,\\
     J_n(s_n)&\to a &&\text{if }s_n\to0,\quad |Ls_n|\to\infty,\quad
                                                 \Re s_n\ge0 .
 \end{aligned}                                                       \tag{10}
$$
For the last two lines use convergence of $B(t)$ to $a$ as $|t|\to\infty$ in the right half-plane. At $s=0$ itself, (9) gives $J_n(0)=0$ at every depth. Exactly $m(\Omega_n)$ cancels. Thus analytic continuation to zero at finite depth would give the wrong area.

## 4. A clock that selects all periods

The random perturbation of [PhaseLaw](PhaseLaw.md) detects only the fixed point in its inverse-power expansion. For comparison, along the noiseless orbit take an independent chance to add 16 to the next value at each step $j=1,\ldots,n-1$, until the first intervention, with probability
$$
                 1-\exp\left(-\frac qn\min(1,|D_j(c)|^{2/j})\right)
                           \qquad (q\ge0).
$$
After a jump continue unperturbed. On $M$ any intervention forces escape beyond radius two immediately. Without a jump the terminal value stays bounded by two. On each attracting component the average of the rates converges to $r(c)$, so the probability of remaining within two tends to $e^{-q r(c)}$. For every escaping parameter, jumps within a fixed initial segment have probability tending to zero. After sufficiently many steps a perturbation of size 16 cannot prevent escape. Thus on any fixed parameter disk containing $M$ the integral of this survival probability tends to $T(q)$, including at $q=0$. This rule needs the product of the observed derivatives. It never tests which component contains the parameter.

For every $N\ge1$,
$$
              T(q)=\sum_{k=1}^N k! E_k q^{-k}
                                +O_N(q^{-N-1})\qquad(q\to+\infty).  \tag{11}
$$
Use (3), expand on $0\le u\le1/2$ and integrate each power. On the remaining interval the error is exponentially small by finite mass. The same argument with $(-u)^r$ gives all differentiated expansions. Consequently the formal expansion recovers every $E_k$ and determines $a$ by the convergent sum of these coefficients after division by $k!$. Each $E_k$ is available by finite algebraic operations and selection of the complex conjugate roots, as in [CenterResidues](CenterResidues.md). This removes the loss of entire components in the inverse-power expansion. It leaves an infinite sum.

## 5. No finite algebraic identity among translated and rescaled derivatives

Let $\phi_1,\ldots,\phi_m$ be distinct real rational functions of $q$ tending to $+\infty$ as $q\to+\infty$. Then the functions
$$
            T^{(j)}(\phi_i(q)),\qquad 1\le i\le m,\quad j\ge0           \tag{12}
$$
are algebraically independent over $\mathbb C(q)$. Any putative identity would involve just finitely many derivatives. By the chain rule and triangular inversion one can equivalently use the derivatives of the compositions themselves.

Here is the formal lemma used to prove this. Suppose $F(t)=\sum_{k\ge1} a_k t^k$ has algebraic coefficients contained in no single number field. For any distinct rational substitutions
$$
          \psi_i(t)=c_i t^{r_i}(1+O(t)),\qquad
                   r_i\in\mathbb N,\quad r_i\ge1,\quad c_i>0,
$$
the series $F(\psi_i(t))$ and all their derivatives are algebraically independent over $\mathbb C(t)$. The formal series need not converge. The same proof allows distinct power series $\psi_i$ whose coefficients collectively lie in a finitely generated extension of $\mathbb Q$ inside $\mathbb C$.

To prove the lemma use $\Theta=t\,d/dt$ for derivatives. Suppose $P$ is a nonzero polynomial relation of least total degree in the jet variables, taking coefficients in $\mathbb C[t]$ by clearing denominators. Remove unused substitutions. At the formal solution denote its partial derivatives in those variables by $A_{i,j}(t)$. Every partial corresponding to a variable that occurs is nonzero by minimality and characteristic zero. Let $r$ be the smallest $r_i$ in use.

The linearized effect of inserting the monomial $t^n$ in $F$ is
$$
             L_n(t)=\sum_{i,j} A_{i,j}(t)\Theta^j(\psi_i(t)^n)
                    =\sum_i C_i(t,n)\psi_i(t)^n ,
$$
where $C_i$ are polynomials in $n$ over $\mathbb C[[t]]$. Indeed applying $\Theta$ inside one summand acts on its prefactor by $\Theta+n\,\Theta\psi_i/\psi_i$. The leading coefficient in $n$ for the largest derivative used at $i$ is $A_{i,j}(\Theta\psi_i/\psi_i)^j$, which is nonzero.

Among the substitutions with $r_i=r$ take the sum
$$
                  W_n(t)=\sum_{r_i=r} C_i(t,n)(\psi_i(t)/t^r)^n .
$$
It cannot vanish for every integer $n\ge1$. Over $\mathbb C((t))$ this is an exponential polynomial with distinct nonzero bases. To isolate one base $\alpha$ apply the product of $(S-\beta)^{1+\deg C_\beta}$ for all others $\beta$, where $S$ shifts $n$ by one and $C_\beta$ denotes the corresponding polynomial in $n$. This kills the other terms and preserves a nonzero polynomial times $\alpha^n$.

Let $h$ be the first power of $t$ in $W_n$ whose coefficient is not identically zero as a sequence. This coefficient is an exponential polynomial in $n$ with **positive real** bases $c_i$, because each fixed coefficient in $(1+O(t))^n$ is polynomial in $n$. After grouping equal bases the largest surviving base dominates. Hence for all sufficiently large $n$,
$$
        \operatorname{ord}_t L_n=rn+h,\qquad
                           [t^{rn+h}]L_n\ne0 .                       \tag{13}
$$
Substitutions of higher order make no contribution at this degree.

Denote evaluation at the substituted jets by $P[F]$. In Taylor expansion around the full solution, replacing $F$ by $F_{<n}=\sum_{k<n}a_k t^k$ gives
$$
                 P[F_{<n}]=-\sum_{k\ge n}a_k L_k+O(t^{2rn}).
$$
All jet differences have order at least $rn$. Taking degree $rn+h$ for sufficiently large $n$, (13) yields
$$
          a_n=-\frac{[t^{rn+h}]P[F_{<n}]}{[t^{rn+h}]L_n}.
$$
The denominator uses only coefficients of $A_{i,j}$ through degree $h$ and the fixed substitutions. Adjoin these finitely many numbers, the coefficients of $P$, the generators for all substitution coefficients and a sufficiently long finite prefix of the $a_k$ to $\mathbb Q$. Induction puts *every* $a_n$ in this finitely generated field. The algebraic numbers in it have bounded degree collectively. Indeed take a finite transcendence basis. Adjoining it to any finite extension generated by algebraic elements of the field preserves the extension degree, which is therefore bounded by the degree of the field over the rational function field in the basis. This contradicts the hypothesis, proving the lemma.

Finally apply the lemma with
$$
                 a_k=k!E_k,\qquad t=1/q,\qquad
                       \psi_i(t)=1/\phi_i(1/t).
$$
By the [degree growth of the center residues](CenterResidues.md), the algebraic numbers $E_k$ cannot all belong to a single number field. The complete differentiable expansions (11) ensure that an identity of the functions in (12) would induce a formal identity. The invertible change of variable and triangular changes of the derivatives preserve a nonzero polynomial relation after clearing denominators. This proves (12).

In particular there is no nontrivial polynomial relation in a finite list of values and derivatives at distinct positive dilations and real shifts that holds *as a function of the input*. The arithmetic proof needs unboundedly many coefficients and supplies no exclusion at the single value $T(0)$.

## 6. Uniformity on the whole imaginary axis

Put $b=\log16$, and let $X_n$ be the variable from (4). In the notation $\operatorname{Exp}(\theta)$ for rate $\theta$ and with the total variation norm equal to the mass of the variation measure, we obtain
$$
 \boxed{\displaystyle
 \left\|\mathcal L(X_n)
   -\sum_{k\ge1} E_k\,\mathcal L(-\operatorname{Exp}(k))
   -\sum_{j\ge1} e_j\,\mathcal L\big(L\operatorname{Exp}(j+1)\big)
             \right\|_{\rm TV}\ \longrightarrow0 .}                 \tag{14}
$$
Both measures compared depend on $n$. This also improves (1) on the full imaginary axis to
$$
       \sup_{\tau\in\mathbb R}
        \left|J_n(i\tau)-H(i\tau)
            -16^{-i\tau}\big(B(iL\tau)-a\big)\right|\to0 .           \tag{15}
$$

For the proof let $\nu_n$ be the image of area on $\Omega_n$ by $y=(2/n)\log|D_n|$. It converges in total variation to $\nu=\sum E_k\mathcal L(-\operatorname{Exp}(k))$. Indeed the area outside $M$ in $\Omega_n$ tends to zero. Keep finitely many components up to arbitrarily small area loss, and in each chart keep a compact annulus strictly inside the punctured disk. The discarded mass is measured in the fixed chart density $|g'_U|^2$. On the retained annulus $y$ tends in $C^1$ to $(2/p)\log|v|$ by the holomorphic logarithm convergence in §2. Its radial derivative stays uniformly positive. One-dimensional change of variables at each angle gives bounded densities converging almost everywhere in the angle and the output, hence in $L^1$ since the output on the annulus is uniformly bounded. This proves the assertion upon removing the truncations.

For $x\le b$, the distribution function $F_n$ of $X_n$ obeys
$$
 dF_n(x)=4^{1/L}e^{-x/L}d\nu_n(x)-L^{-1} F_n(x)\,dx .
$$
The extra weighting of $\nu_n$ tends to one in $L^1(d\nu_n)$ and the second term has mass $O(1/L)$. Use the uniform bound on $J_n^-(1/2)$ from the component estimate to dominate the negative tail by an exponential. Above $b$ the exterior inverse formula gives **exactly**
$$
 F_n(x)=1-R_n^{-2}\sum_j e_{n,j}
                           e^{-(j+1)(x-b)/L},
$$
so the remaining law is the translated positive mixture. Remove the translation at arbitrarily small total variation cost by first taking finitely many $j$ and using $\ell^1$ convergence of the weights. This proves (14). The direct transform of $\nu_n$ converges uniformly on the imaginary axis. Using the exact exterior contribution (9) now proves (15). In particular all sequences $\tau_n\to\infty$ give $J_n(i\tau_n)\to0$, while $\tau_n\to0$ with $L|\tau_n|\to\infty$ gives $a$.

### A coincidence of poles

For a positive integer $k$ define a two-frequency integral using the meromorphic continuation above,
$$
 W_{n,k}(T)=\int_{\mathbb R} e^{-i\tau T}
 \frac{\prod_{j=1}^k(i\tau-j)}{(1+i\tau)^{k+2}}\,
           J_n(i\tau)\,J_n\big(i\tau/(kL)\big)\,\frac{d\tau}{2\pi}.
$$
Then
$$
 \boxed{\displaystyle
     \lim_{T\to+\infty} e^{kT}\lim_{n\to\infty}W_{n,k}(T)
         = \frac{k^2(k-1)!}{(k+1)^{k+2}}\,E_k .}                    \tag{16}
$$
In particular at $k=1$ this is $1/32$, independently of the area. At $k=2$ it is $1/108$, since the quadratic coefficient $-1/4$ of the inverse multiplier on the main component contributes $1/8$ and the period-two disk contributes $1/16$, giving $E_2=3/16$ and thus $4E_2/81=1/108$.

Indeed in the inner limit the two Mellin factors tend almost everywhere to $H(s)B(s/k)$ with $s=i\tau$. Both are uniformly bounded in the integral by (15) and the partial fractions on the imaginary axis. Move this limiting line to $k+1/2$. The two factors stay bounded on the vertical lines and across the strip at large height by summability of their coefficients. All the crossed simple poles below $k$ are removed by the numerator. At $s=k$, $H$ has residue $-k E_k$ and $B(s/k)$ has residue $k$. The numerator removes just one order. Closing to the right for $e^{-sT}$ gives the negative residue and an $O_k(e^{-(k+1/2)T})$ remainder. This proves (16). It extracts one algebraic coefficient $E_k$ from the two-scale product. Recovering the total by summation still requires unbounded $k$.
