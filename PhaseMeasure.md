# Every rational frequency in the fixed-target trace

1 January 2027. Informal. We use (2) of [HarmonicTrace](HarmonicTrace.md) and the [joint exceptional-area result](swarm/exceptional/ZeroExceptional.lean). Write $f_c(z)=z^2+c$, $x_i(c)=f_c^i(0)$, $P_n=x_{n+1}$, $dm=dA/\pi$ and $a=m(M)$. If $c$ has an attracting cycle of period $\ell=\ell(c)$, put
$$
         \alpha_t(c)=\lim_{N\to\infty}x_{N!+t}(c),\qquad t\in\mathbb Z.
$$
The label depends only on $t\bmod\ell$. These points are defined almost everywhere on $M$. Use them to define the periodic contributions to a trace at the target $R$,
$$
 U_t(R)=\int_M\frac{R}{R-\alpha_t(c)}\,dm(c),\qquad |R|>2.
$$

Here are the conclusions.

* For **all sufficiently large fixed real** $R$, the unweighted sum $D(P_n,R)$ of HarmonicTrace fails to converge. The same holds for $R>2$ outside a finite set, and each individual frequency coefficient has only finitely many zeros there.
* Outside a countable set of $R>2$, the sequence has **every rational frequency**, including those with arbitrarily large prime denominator. No fixed finite linear combination of time shifts with a nonzero coefficient can converge there, after collecting like shifts.
* The frequency coefficients are linearly independent with all derivatives over meromorphic germs at $R=2$. A [separate proof](PhaseIndependence.md) establishes joint algebraic independence of those derivatives. A limit of high moments at any one prescribed frequency also recovers $a$.

These statements address one orbit time at a fixed target. Using **two** times with a common asymptotic phase or letting the target grow can give convergence as proved in HarmonicTrace. Evaluating the resulting limit in finite form remains open.

## 1. An almost periodic sequence

The sum of the areas of the attracting components is finite. Truncate to periods $\ell\le L$. The integral over these components is periodic in $t$ with period dividing $\operatorname{lcm}(1,\ldots,L)$, and the tail converges uniformly to zero in $t$ and locally uniformly in $|R|>2$. Thus $U$ is a uniform limit of periodic sequences. Also
$$
        D(P_n,R)=U_{n+1}(R)+o(1)\qquad(R>2).                       \tag{1}
$$
Indeed $x_{n+1}-\alpha_{n+1}\to0$ pointwise on each attracting component by convergence on every residue class. Use dominated convergence in HarmonicTrace (2).

Write $\chi(t)=\omega^t$ for a root of unity $\omega$ of order $L_\chi$. Use the convention
$$
 \begin{aligned}
    V_\chi(g)&=\int_M\frac1{\ell L_\chi}
        \sum_{t=0}^{\ell L_\chi-1}\chi(t)g(\alpha_t(c))\,dm(c),\\
    B_\chi(R)&=V_\chi\left(\frac{R}{R-z}\right)
       =\lim_{N\to\infty}\frac1N\sum_{t=0}^{N-1}\chi(t)U_t(R).
 \end{aligned}                                                      \tag{2}
$$
The expression for the mean follows by bounded convergence. On a cycle of length $\ell$ the average vanishes unless $L_\chi\mid\ell$, in which case one can use just one period. The $B_\chi$ are holomorphic for $|R|>2$, also at infinity. Their Taylor coefficients in $1/R$ are $V_\chi(z^k)$.

## 2. The two high powers

Let $T=3\pi^2/8$, $h=4^{-N}$, and use integers $k$ with $kh\to 4s/T$ for any $s>0$. Write
$$
 \begin{gathered}
     x_{jq}=q^2 4^{-j},\quad j\in\mathbb Z,\quad q\ge1\text{ odd},
   \qquad b_r=(2\cdot4^{r-1}+1)/3\quad(r\ge2),\\
     E^-_\chi(y)=\chi(1)e^{-y},\qquad
     E^+_\chi(y)=\sum_{r=2}^\infty \chi(r)e^{-b_r y}.
 \end{gathered}
$$
Then on each fixed residue class of $N\bmod L_\chi$,

$$
 \boxed{\displaystyle
    \lim_{N\to\infty}\frac{N}{h^4}
          V_\chi\left(\left(\frac{2\pm z}{4}\right)^k\right)
        =a T^2
          \sum_{\substack{j,q\\ L_\chi\mid N+j+1}}
              \frac{x_{jq}^4}{q^4}\, E^\pm_\chi(s x_{jq}).}           \tag{3}
$$

The right side depends only on the chosen residue class. In particular the minus sign gives a strictly positive number times $\chi(1)$. There is no cancellation among the selected parameters in this limit. The extra factor $N$ records how often a cycle visits the selected end.

We give the estimates for (3). Besides justifying the limit for the whole attracting locus, they distinguish the period of a small copy from the period of a component within it.

## 3. Control over the copies at the negative tip

Every point $z$ of a bounded orbit satisfies $|z|\le \rho=(1+\sqrt{1+4|c|})/2$, by escape beyond that radius. Hence
$$
    2-|z|\ge 2-\rho=(2-|c|)/(1+\rho)\ge (2-|c|)/3 .
$$
On $M$, $2-|c|\gtrsim |c+2|$ by [tangency at the tip](Extremum.md#3-a-parabolic-envelope-for-nearby-competitors) and compactness away from the only point of modulus two. Thus either high power is bounded by $\exp(-Ck|c+2|)$ for an absolute $C>0$.

Here are the estimates used from [TipPeriods §§1–5](TipPeriods.md), with the local indices displayed. On the annulus
$$
   \mathcal A_m=\{T/2\le 4^m|c+2|<2T\},\qquad H=\lfloor m/10^4\rfloor,
$$
take the odd $q$ with $1/2<q^2 4^{-l}<2$ for some $0\le l\le H$. Each such $q$ occurs once. Except for mass $O(4^{-4m}e^{-\epsilon m})$ the attracting parameters in the annulus lie in the disjoint selected copies with
$$
       p=m+l+1,\quad c=b+\Delta w,\quad |w|<3,
       \qquad 4^m(b+2)=Tq^2 4^{-l}+O(2^{-m}).
$$
Here $b$ is a real center of period $p$. We use $J=(f_b^{p-1})'(b)$ and the estimates
$$
    |J|^{-1}\lesssim 4^{-m} 2^{-l},\qquad
    |\Delta|\lesssim 4^{-2m}4^{-l}.                                  \tag{4}
$$
The total attracting area in each selected copy is
$$
       4^{-4m} \frac{(Tq^2 4^{-l})^4}{T^2 q^4}
                      \big(a+O(e^{-\epsilon m})\big).                 \tag{5}
$$
This follows from TipPeriods (9)–(10), using the bounded $w$ range and $|\Delta|=o(|b+2|)$. The omitted area bound uses both the early exclusions and the later return estimate of that proof. In particular $m(M\cap\mathcal A_m)=O(4^{-4m})$.

The period in a selected copy is a multiple of $p$. At multiples of $p$ the marks of the critical orbit remain in $|z|\le 10/|J|$ by the return family construction. This also holds for $\alpha_t$ if $p\mid t$. For $1\le r<p$ and $t\equiv r\bmod p$, comparison with the central orbit gives
$$
    |\alpha_t(c)-x_r(b)|\le C4^r 4^{-2m}4^{-l}.                        \tag{6}
$$
Indeed the first step costs at most $100/|J|^2+3|\Delta|$. Each subsequent step amplifies the previous error by at most four and adds at most $3|\Delta|$, since both orbits are bounded by two.

For small fixed $r$, writing $u=b+2$, this gives
$$
   \alpha_t=
     \begin{cases}
       -2+u+O(4^{-2m})&r=1,\\
       2-b_r u+O_r(4^{-2m})&r\ge2.
     \end{cases}                                                     \tag{7}
$$
Use $x_2(-2+u)=2-3u+u^2$ and $b_{r+1}=4b_r-1$. The estimates hold uniformly over all the component periods in the copy.

For all $2\le r<p$ we will use
$$
              2-|\alpha_t(c)|\ge c_0\, 2^r4^{-m} .                  \tag{8}
$$
For $2\le r\le m/2$, $x_r(b)=2+O(4^r u)$ by comparison at $-2$. In the recurrence for $s_r=2-x_r(b)$ we have $s_2\ge2u$ and $s_{r+1}=(2+x_r(b))s_r-u\ge 3s_r$ in this range for large $m$. For $m/2<r<p$, compare the iterates starting from $x_r(b)$ at $b$ and the nearer of $\pm2$ at parameter $-2$. They reach zero and two respectively at time $p-r$, giving
$$
         2\le 4^{p-r}\left(2-|x_r(b)|+u/3\right).
$$
Here we used reality of $x_r(b)$. Thus $2-|x_r(b)|\gtrsim 4^{r-p}\gtrsim 2^r4^{-m}$ in this second range since $l\le H$. In both ranges (6) is negligible compared with the bound just obtained, which proves (8).

## 4. Summing the marks

For fixed $m-N$ and fixed $l,q$ put $j=m-N+l$. Then $p=N+j+1$ and $u/h\to T x_{jq}$. In (2) group the average by $r=t\bmod p$. For each fixed $r\ge1$ use (7). At $r=1$ only the minus power survives and its limit is $e^{-s x_{jq}}$. At fixed $r\ge2$ only the plus power survives and its limit is $e^{-b_r s x_{jq}}$. At $r=0$ both powers tend to zero. These limits are uniform inside the selected copy for each fixed $r$.

The average of $\chi(t)$ at residue $r$ over the $\ell L_\chi/p$ terms is exactly $\chi(r)\mathbf1_{L_\chi\mid p}$. Each residue has weight $1/p$ and $N/p\to1$. By (8) and the bounds for $r=0,1$, the sum of the absolute contributions **before** the factor $1/p$ is bounded by
$$
      C\sum_{r\ge0}\exp(-c_1 k4^{-m}2^r)
       \le C'(1+\max(m-N,0))\exp(-c_2 4^{N-m}).                     \tag{9}
$$
Indeed one can split at the last $r$ for which the exponent has modulus at most one. The constants can depend on $s$. This bound permits summation in $r$.

After division by $h^4$, (5) is bounded by $C4^{-4(m-N)}/q^4$ and converges to $aT^2 x_{jq}^4/q^4$. Since $N/p\le 1+|m-N|$, (9) supplies a summable majorant in $m-N,q$. The omitted annular mass after scaling is at most
$$
       C N 4^{-4(m-N)} e^{-\epsilon m}\exp(-c_3 4^{N-m}),
$$
which sums to $o(1)$ by splitting at $m=N/2$. The part outside the near-tip annuli is exponentially small in $k$. For each odd $q$ its unique $l$ is eventually allowed, so summing over $m-N$ covers all integer $j$ once. This proves (3).

## 5. Consequences for one fixed target

If $B_\chi$ were constant, all $V_\chi(z^k)$ for $k\ge1$ would vanish. Then $V_\chi(((2-z)/4)^k)=2^{-k}V_\chi(1)$, contradicting (3) with the minus sign on any residue class. In particular $B_\chi$ is nonzero off a discrete set, with no exceptional $R$ sufficiently close to infinity because it is analytic there. For $\chi(t)=(-1)^t$ this already proves failure of convergence as asserted, by (1)–(2). Indeed a converging sequence has zero mean after multiplication by any nontrivial character.

The union of these zero sets over all characters is countable. For $R$ outside it, a linear combination of shifts $\sum_i a_iD(P_{n+i},R)$ has frequency coefficient
$$
        \omega^{-1} B_\chi(R)\sum_i a_i\omega^{-i}
$$
with the convention (2). Convergence would force the Laurent polynomial to vanish at all nontrivial roots of unity, so all $a_i=0$.

For a single nontrivial character the zero set is discrete. We return to the stronger finiteness assertion in §8.

## 6. Scaling the derivatives

In fact **all derivatives of all the $B_\chi$ are linearly independent** over the field of meromorphic germs at $R=2$, even allowing an added meromorphic germ. A proof follows. See [PhaseIndependence](PhaseIndependence.md) for a nonlinear strengthening at the same endpoint.

For $p\ge 5$, $s>0$, take $N+1$ divisible by all the orders under consideration. Write $C_\chi(R)=B_\chi(R)/R$ and

$$
 \begin{aligned}
  G_{\chi,p}^+(s)&=\sum_{\substack{j,q\\ L_\chi\mid j}}
       \frac{x_{jq}^4}{q^4}\sum_{r\ge2}\frac{\chi(r)}{(s+b_r x_{jq})^p},\\
  G_{\chi,p}^-(s)&=\chi(1)\sum_{\substack{j,q\\ L_\chi\mid j}}
       \frac{x_{jq}^4}{q^4}\frac{1}{(s+x_{jq})^p}.
 \end{aligned}
$$

These series converge normally on the plane cut along the nonpositive ray. Indeed for each $b\ge1$ the sum with denominators $(1+b x_{jq})^p$ is $O_p(b^{-4})$, by geometric summation in $j$ on either side of $b x_{jq}=1$ and summation of $q^{-4}$. Then
$$
       N h^{p-4} V_\chi\big((2+Ths\mp z)^{-p}\big)
          \longrightarrow a T^{2-p}G^\pm_{\chi,p}(s).               \tag{10}
$$
The expressions in $V_\chi$ give derivatives of $C_\chi$ at $\pm(2+Ths)$ up to nonzero constant factors.

To see this, put $y=(2\pm z)/4$ and use the absolutely convergent expansion
$$
     (2+Ths\mp z)^{-p}
         =4^{-p}\sum_{k\ge0}\binom{k+p-1}{p-1}
                (1+Ths/4)^{-k-p} y^k .
$$
From (3) and compactness,
$$
       |V_\chi(y^k)|\lesssim \frac1{(1+k)^4\log(2+k)}.
$$
Indeed choose $N$ with $1\le kh<4$ and pass to convergent subsequences in a single residue class if the bound fails. For $k<h^{-1/2}$ the scaled sum tends to zero by $O(Nh^{(p-4)/2})$. The rest is a Riemann sum with mesh $Th/4$ in $u=T hk/4$, dominated after division by the mesh by $C u^{p-5}e^{-c_s u}$. On compact positive intervals (3) applies uniformly, again by subsequences. Its exponentials are integrated with the factor $u^{p-1}e^{-su}/(p-1)!$, which gives (10). This use of absolute summation is justified by the bound on the series defining $G$.

## 7. Reading the different frequencies on the positive side

Suppose there were a nonzero linear relation among the derivatives of $C_\chi$ at the positive endpoint, with meromorphic coefficients and an optional meromorphic summand. It suffices to treat homogeneous relations among derivatives of order at least four. To see this, let $A_\chi$ be the differential operators in the relation. Left compose with a common nonzero differential operator annihilating the meromorphic summand and all $A_\chi(R^i)$ for $0\le i\le3$. One exists by linear algebra over the meromorphic field using sufficiently many derivatives. It preserves any nonzero operator by its top coefficient. The composites annihilate every polynomial of degree at most three, so their coefficients of orders zero through three vanish successively.

In a homogeneous relation assign to the term with index $\chi,p$ the order at $2$ of its coefficient minus $p-4$, for $p-1$ differentiations. Retain the least value $v$ by multiplying by $N h^{-v}$ and applying (10). After division by the common power $s^v$, we obtain a nontrivial identity
$$
               \sum_{\chi,p} d_{\chi,p}s^{p-4}G^+_{\chi,p}(s)=0 .
$$
Each retained coefficient is nonzero by its leading Laurent term. Continue to the cut plane. Take the largest active $P$ among the indices $p$. At any $u>0$ approach $-u$ vertically and multiply by $(s+u)^P$. Only terms of order $P$ at the atom $u$ survive. This follows by dominated convergence on bounded intervals since the underlying measures have locally finite variation. The unbounded tail is uniformly controlled by the series at $s=1$.

Set $u=b_r$ for successive $r\ge2$. An equality $b_t q^2 4^{-j}=b_r$ forces $j=0$ since both $b_t q^2$ and $b_r$ are odd. Thus every character participates. We have $t\le r$ with a unique term $t=r,q=1$. Induction in $r$ therefore yields
$$
                    \sum_\chi d_{\chi,P}\chi(r)=0\qquad (r\ge2).
$$
The characters are independent on one common period, a contradiction. The change between $C_\chi$ and $B_\chi$ is invertible triangular on every finite list of derivatives, giving the stated result.

## 8. At most finitely many exceptional real targets

In fact each $B_\chi$ has only finitely many real zeros above two. For a nontrivial character take $p=5$ in (10). For every strictly decreasing $a_r\downarrow0$ with $r\ge2$ we have
$$
  \Re\left((1-\omega)\omega^{-2}\sum_{r\ge2}\omega^r a_r\right)
         =\sum_{t\ge1}(1-\Re\omega^t)(a_{t+1}-a_{t+2})>0 .
$$
Apply this to $a_r=(s+b_r x_{jq})^{-5}$ in every inner sum of $G^+_{\chi,5}(s)$. For the trivial character simply take real parts. In either case call the resulting real projection $\Lambda$. The limit holds uniformly for $1\le s\le 4^{L_\chi}$ by the same majorants (or along every converging sequence of such $s$). As the limit after projection is strictly positive on that compact interval,
$$
                 \Lambda(C_\chi^{(4)}(R))>0\qquad (2<R<2+\delta)
$$
for some $\delta>0$. Indeed $R=2+T4^{-N}s$ with $L_\chi\mid N+1$ and these $s$ covers this range for large $N$. Rolle's theorem bounds the number of distinct real zeros of the projected function $\Lambda(C_\chi)$ there by four. On the remaining compact interval on the sphere, including infinity, the nonzero analytic function $C_\chi$ has finitely many zeros. Thus, already using parity, possible convergence in §5 is confined to a **finite** set of real $R>2$.

This argument does not require a numerical upper bound on the area. It gives no candidate target known to make the single-time sequence converge.
