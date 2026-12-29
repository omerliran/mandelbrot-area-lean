# Varying the pole order at one fixed target

Informal proof, 29 December 2026. Write $dm=dA/\pi$, $a=m(M)$, $P_0(c)=c$, $P_{n+1}(c)=P_n(c)^2+c$, $P=P_n$, $d=2^n$. At the roots $P(r)=16$ use the weights
$$
        \rho_k(r)=\operatorname{Res}_{c=r}
                     \left(\frac{P(c)}{P(c)-16}\right)^k dc
                        \qquad (k=1,2,\ldots).
$$
For **any** sequence $k\to\infty$ with $\log k=o(d)$ we have
$$
        \boxed{\displaystyle a=\lim_{n\to\infty}
                         \sum_{P(r)=16}\overline r\,\rho_k(r).}      \tag{1}
$$
The order can grow arbitrarily slowly. No matching, orbit differences or exceptional nullity hypothesis is used. The finite sum is real algebraic. The conjugation is essential. We do not obtain a finite expression for the limit.

More precisely let $K_n\ge1$ with $\log K_n=o(d)$. Uniformly for $1\le k\le K_n$ and $C^1$ functions $F:\mathbb C\to\mathbb C$ of Lipschitz constant at most one,
$$
 \boxed{\displaystyle
  \sum_{P(r)=16} F(r)\rho_k(r)
        =\int_M\bar\partial F(c)
                    \left[1-\left(\frac{P(c)}{P(c)-16}\right)^k\right]dm(c)
                         +o(1).}                                    \tag{2}
$$
Here $\bar\partial=(\partial_x+i\partial_y)/2$. The omitted interior power in (1) costs at most $a/7^k$. The separate $o(1)$ in (2) uses shrinkage of an exterior band without an explicit rate.

The same main term as for $F(c)=\overline c$ occurs in the ordinary squared-radius sum. As a germ near zero on the real line put
$$
                   J_n(z)=\sum_{P(r)=16/(1-z)} |r|^2 .
$$
Then, uniformly in the same range,
$$
        \frac{k}{2}[z^k]J_n(z)
                  =a-\int_M\left(\frac{P(c)}{P(c)-16}\right)^k dm(c)
                       +o(1).                                       \tag{3}
$$
This is a Taylor coefficient at one real target. The square of a moving branch without its conjugate would have a different coefficient.

## 1. Following the inverse roots

All critical values of $P$ have modulus at most two by [UnitLogs §1](UnitLogs.md#1-geometry-of-the-two-root-lists). Indeed for each $b>2$ all components of $|P|<b$ contain zeros, all of which lie in the connected subset $M$. The sublevel has no holes and one can first take regular values of $b$. The exterior is uniformized by the $d$th root of $P/b$ with the monic normalization, giving the assertion as $b\downarrow2$.

Use
$$
          T=16e^\lambda,\qquad s=\log |T|,\qquad
                 P(r_j(\lambda))=T ,
$$
where $r_j=r_j(0)$ runs over the initial list. All inverses are analytic on the simply connected half plane $s>\log2$. We will use any $S_n\ge 4$ with $S_n=o(d)$. Write
$$
 b_n=m\{c\notin M: |P(c)|\le e^{2S_n}\}=o(1).
$$
Indeed these sets are eventually in a fixed disk by escape, and $\log|P_n(c)|/d$ tends to the positive Green function at each exterior point. The uniform bound $|P_n(\Psi(w))-w^d|\le3$ for $|w|>1$ from [OrbitSamples](OrbitSamples.md) also gives these facts.

For $\log4\le s\le S_n$ and $|\Im\lambda|\le Cs$, where $C$ is fixed, we have
$$
 \begin{aligned}
      \sum_j |r_j'(\lambda)|^2&\le C_1 b_n/s,\\
      \sum_j |r_j(\lambda)-r_j|^2&\le C_2 s b_n .
 \end{aligned}                                                       \tag{4}
$$
For the first bound apply submean on the disk of radius $s/4$. Throughout that disk the logarithmic heights lie between $3s/4>\log2$ and $5s/4$. Integrating the squared derivatives of the inverse maps counts area in the stated band with multiplicity at most $1+s/(2\pi)$, since a given point determines the logarithm modulo $2\pi i$. Divide by the disk area.

For the second bound go first along the real segment, then in the imaginary direction. On the real segment the integral of the first sum in (4) is at most $C_3 b_n$. Indeed apply submean on disks of radius $1/4$ and integrate in the center variable. The horizontal multiplicity is bounded and the whole strip has height less than $2\pi$. For the imaginary segment integrate the first estimate of (4) at constant $s$. The total path length is $O_C(s)$ so Cauchy–Schwarz gives the second estimate. The same argument works between $\lambda$ and $\overline\lambda$.

## 2. The logarithmic derivative of the sum

Subtract a constant from $F$ so that $F(0)=0$. This does not change (2) because the integrand in the residue defining $\rho_k$ is $1+O(c^{-d})$ at infinity, so the finite residues sum to zero. We take $d\ge4$. Define
$$
     G_F(\lambda)=\sum_j F(r_j)(r_j(\lambda)-r_j).
$$
Replacing the fixed mark $F(r_j)$ in $G_F'$ by $F(r_j(\lambda))$ costs $O_C(b_n)$ by (4) and Cauchy–Schwarz. The modified sum is exactly
$$
  \sum_j\frac{T F(r_j(\lambda))}{P'(r_j(\lambda))}
                  =\int_{\mathbb C} \bar\partial F(c)
                           \frac{T}{T-P(c)}\,dm(c)                  \tag{5}
$$
by the Cauchy–Green formula on large disks with the poles removed. At infinity $F=O(|c|)$, so that boundary term vanishes.

The exterior part of (5) is uniformly $o(1)$. On $|P-T|\le |T|/4$ apply (4)'s first estimate at the nearby targets $v$ with the band enlarged by a fixed factor in logarithmic height. More explicitly $\log|v|\ge\log3$, $(3/4)\log3>\log2$ and $(5/4)\log|v|\le2S_n$, so we may still use $b_n$. Inverse change of variables gives a bound by
$$
       C_4 b_n\int_{|v-T|\le |T|/4}
                        \frac{|T|}{|v-T|}\frac{dm(v)}{|T|^2}
                    =O(b_n).
$$
On the rest the kernel is bounded by four and tends uniformly in the targets to zero for each fixed $c\notin M$. For $|c|\ge8$ use $|P(c)|\ge2(|c|/2)^d$ by induction to obtain an integrable majorant for large $n$.

Use the analytic logarithm, zero at $\lambda=0$, to put
$$
  B_F(\lambda)=\int_M \bar\partial F(c)
                    \log\frac{16e^\lambda-P(c)}{16-P(c)}\,dm(c).
$$
We have proved that in the region of (4)
$$
                  (G_F-B_F)'=o(1)                                  \tag{6}
$$
uniformly, including in the choice of $F$.

For (3), take $F(c)=\overline c$ and replace $G_F$ by
$$
    G_2(\lambda)=\tfrac12\sum_j
         \left(r_j(\lambda)r_{\bar j}(\lambda)-r_j r_{\bar j}\right),
            \qquad r_{\bar j}=\overline{r_j}.
$$
Its derivative is $\sum_j r_{\bar j}(\lambda) r_j'(\lambda)$. Replacing $r_{\bar j}(\lambda)$ by $\overline{r_j(\lambda)}=r_{\bar j}(\overline\lambda)$ again costs $O_C(b_n)$ by (4), so (6) holds also in this case.

## 3. Uniformity in the coefficient order

Use $\lambda=-\log(1-z)$, with $\lambda(0)=0$. Write $E(z)$ for either difference in (6) after this substitution. It is holomorphic on $|z|\le3$ cut along $[1,3]$, with separate boundary values from the two sides of the slit. We claim
$$
              \sup_{1\le k\le K_n} k\,|[z^k]E(z)|=o(1).              \tag{7}
$$
Set $\epsilon=(d(K_n+1))^{-4}$ and $S_n=\log(16/\epsilon)=o(d)$. On $|z|=3$, we have $\log4\le s\le\log8$ and $|\Im\lambda|\le\pi$. Integrating (6) from zero in the logarithmic coordinate gives $E=o(1)$ there. For $1+\epsilon\le x\le 3$, the two banks at $x$ correspond to the ends of a vertical segment in $\lambda$ of length $2\pi$ with $s=\log(16/(x-1))$. The jump of $E$ is uniformly $o(1)$ by (6), even where the individual values are not small.

Near $z=1$ all inverse roots have modulus at most $C|1-z|^{-1/d}$ by escape. Thus for $t=|1-z|\le1$,
$$
          |E(z)|\le C(d t^{-2/d}+1+|\log t|)
                        \le C' d t^{-2/d}.
$$
This is integrable for $d\ge4$. Deform the coefficient contour to $|z|=3$ and both sides of the slit, letting the small circle about one shrink away. After multiplication by $k$ the outer contribution is $o(1)$ since $k3^{-k}$ is bounded. The jump beyond $1+\epsilon$ costs $o(1)$ because $k\int_1^3 x^{-k-1} dx\le1$. The remaining cost is at most $C k d \epsilon^{1-2/d}$, uniformly tending to zero. This proves (7).

## 4. What the coefficients measure

The logarithm inside $B_F$ becomes
$$
      -\log(1-z)+\log\left(1-z\frac{P(c)}{P(c)-16}\right).
$$
Its coefficient times $k$ is exactly the bracket in (2). For the other side use $u_j(z)=r_j(-\log(1-z))$. Integration by parts and the inverse substitution $z=1-16/P(c)$ give
$$
 k[z^k]u_j(z)=\operatorname{Res}_{z=0} z^{-k}du_j(z)
             =\operatorname{Res}_{c=r_j}
                    \left(\frac{P(c)}{P(c)-16}\right)^k dc .
$$
These prove (2). For real $z$ near zero the paired product sum is the squared-radius sum, proving (3).

This calculation identifies precisely the term left by a bounded pole order. Sending the order to infinity eliminates it since $|P|\le2$ on $M$. It does not evaluate the unbounded sequence of conjugate-weighted residues.

## 5. A single polynomial removes the correction at every order

Use Euclidean polynomial division and set
$$
      A=\operatorname{quotient}(P^2,P'),\qquad Q=A'.
$$
There is a stronger result uniform in the same range of $F,k$ as (2):
$$
 \boxed{\displaystyle
     \sum_{P(r)=16} F(r)\operatorname{Res}_{c=r}
        \frac{Q(c)P(c)^{k-1}}{(P(c)-16)^k}\,dc
                 =\int_M\bar\partial F(c)\,dm(c)+o(1).}              \tag{8}
$$
Thus even $k=1$ works with this numerator. That case for $F(c)=\overline c$ already appears in [QuotientTrace](QuotientTrace.md). Here we give a proof directly on the polynomial sublevel. For $k>1$ all derivatives of the new numerator required by the residue are included.

Again take $F(0)=0$ without loss. If $P(c)=c^d+b c^{d-1}+\cdots$, then $A(c)=c^{d+1}/d+(1+1/d)b c^d/d+\cdots$ and $Q/P=1+1/d+O(c^{-2})$. Multiplication by $(P/(P-16))^k$ does not introduce a $c^{-1}$ term. Thus the sum of the new residues also vanishes.

Let $K=\{|P|\le2\}$ with normalized exterior inverse $f(w)=\sum_{j\ge-1} b_j w^{-j}$ so $P(f(w))=2w^d$. This follows as in §1, since no exterior critical values occur. The coefficients depend on $n$ and $b_{-1}=2^{1/d}$. The vectors $(\sqrt j\,b_j)_{j\ge1}$ converge strongly in $\ell^2$ as $n\to\infty$, by [CyclicRoots (3)](CyclicRoots.md). Indeed the compact sets decrease to $M$ by escape, hence both the individual coefficients and the squared norms from the area theorem converge.

We have
$$
    \frac{P^2}{P'}(f(w))=\frac2d w^{d+1}f'(w).
$$
The division remainder divided by $P'$ contributes only negative powers. Therefore
$$
     A(f(w))=\frac2d\sum_{j=-1}^{d-1}(-j)b_j w^{d-j}
                      +C+\sum_{\ell\ge1}h_\ell w^{-\ell}.
$$
Integrate $\bar A\,dA/(2\pi i)$ along $f(|w|=r)$ and let $r\downarrow1$. Stokes and orthogonality give
$$
      \int_K|Q|^2dm+\sum_{\ell\ge1}\ell |h_\ell|^2
         =\frac4{d^2}\sum_{j=-1}^{d-1}(d-j)j^2 |b_j|^2=o(1).         \tag{9}
$$
For the limit use strong convergence and the bounded multipliers $j(d-j)/d^2$ tending to zero for each fixed $j$. Outside $K$,
$$
 \left(\frac QP\right)(f(w)) f'(w)=
    \sum_{j=-1}^{d-1}(-j)(1-j/d)b_j w^{-j-1}
         -\frac12\sum_{\ell\ge1}\ell h_\ell w^{-d-\ell-1}.
$$
Subtract $f'(w)$ and integrate in squared norm on $1<|w|<B$ for fixed $B$. The leading constant error is $O(1/d)$. The other first-sum errors together with the missing tail have squared norm at most $\sum_{j\ge1}j|b_j|^2\min(1,j/d)^2=o(1)$. The last sum has squared norm at most $\frac14\sum\ell |h_\ell|^2=o(1)$. Hence for any fixed bounded disk $U$,
$$
                      \int_{U\setminus K}|Q/P-1|^2dm=o(1),           \tag{10}
$$
using $|P(c)|\le (|c|+2)^d$ by its roots. The same Laurent calculation without subtraction bounds the integral of $|Q/P|^2$ on $1<|w|<B$ in the physical plane by $O(B^2)$ uniformly for all $B>1$.

Let $G_{F,Q}$ vanish at $\lambda=0$ with derivative
$$
      G_{F,Q}'(\lambda)=\sum_j F(r_j)
                        \frac{Q(r_j(\lambda))}{P'(r_j(\lambda))}.
$$
By (10) the integral of $|Q/P|^2$ on the thin band in (4) is $o(1)$. Submean as before, applied to the vector of $(Q/P)(r_j(\lambda))r_j'(\lambda)$, bounds its squared norm by $o(1)/s$. We may therefore replace $F(r_j)$ in this derivative by $F(r_j(\lambda))$ with cost $o(1)$.

Take $U$ to be the disk of radius six about zero, containing all these poles for large $n$. By Cauchy–Green the modified derivative equals
$$
   \frac1{2\pi i}\int_{\partial U} F(c)\frac{Q(c)}{P(c)-T}\,dc
              -\int_U\bar\partial F(c)\frac{Q(c)}{P(c)-T}\,dm(c).
$$
On $\partial U$ the quotient tends uniformly to one by (10) on a larger disk, submean for the holomorphic difference and uniform escape. Inside $K$ the integral tends to zero by (9). On $U\setminus K$ away from $|P-T|\le|T|/4$, replace $Q/P$ by one using (10) and boundedness of $P/(P-T)$. The remaining factor tends to one at every exterior point. On $|P-T|\le|T|/4$ change variables as in (5). The weighted density $\sum_j |Q/P|(p_j(v)) |p_j'(v)|^2$ with $p_j$ the inverse branches is subharmonic as a sum of moduli of holomorphic functions. On the target disk enlarged to radius $|T|/3$ its integral is $o(1)$ by (10) and shrinkage of the preimage. Its supremum on the original disk is $o(1)/|T|^2$, sufficient to absorb the simple pole.

Combining the integrals by Cauchy–Green gives
$$
                 G_{F,Q}'(\lambda)=\int_M\bar\partial F\,dm+o(1),   \tag{11}
$$
uniformly in the range of (4). We can now repeat §3 with main primitive $\lambda\int_M\bar\partial F\,dm$. To check the required tail bound, for unrestricted $s\ge\log4$ the physical band $3s/4\le\log|P|\le5s/4$ has integral of $|Q/P|^2$ bounded by $O(\exp(5s/(2d)))$ by the estimate after (10). Submean and then Cauchy–Schwarz give
$$
          |G_{F,Q}'(\lambda)|\le C\sqrt{d/s}\,\exp(5s/(4d)).
$$
Integration horizontally and vertically up to $|\Im\lambda|\le\pi$ gives a bound $O(d^{3/2}\exp(5s/(4d)))$ on the primitive. Thus the end contribution in §3 costs at most $C k d^{3/2}\epsilon^{1-5/(4d)}=o(1)$ uniformly, with the same $\epsilon$. Finally
$$
    k[z^k]G_{F,Q}(-\log(1-z))
      =\operatorname{Res}_{z=0} z^{-k}G_{F,Q}'(\lambda)\,d\lambda .
$$
Substitute $z=1-16/P(c)$ separately in each term, using $d\lambda=P'(c)dc/P(c)$. This gives (8).

## 6. An obstruction to simply ignoring the correction

In fact at least one of the uncorrected fixed orders $k=1,\ldots,6$ fails to tend to $a$. This argument does not identify which of them fails. It requires neither an empirical estimate of the area nor any summation of attracting components beyond periods one and two.

We first prove
$$
                        \Re\int_M c\,dm<-3/1000.                    \tag{12}
$$
The main cardioid is parametrized by $c=z-z^2$, $|z|<1/2$. Its first moment is $-1/16$ by integration against $|1-2z|^2$. It contains $|c|<1/4$ by Rouché. The period-two disk $|c+1|<1/4$ has first moment $-1/16$ as well. They are disjoint subsets of $M$ by their attracting cycles.

A convenient right-half-plane enclosure is
$$
       x+iy\in M,\quad x\ge0\qquad\Longrightarrow\qquad
                   2x^2+8y^2/11<1 .                                 \tag{13}
$$
Here are exact polynomial details to verify it. Put $u=y^2$, $A=1+x+2x^2+x^3$, $B=-3-2x+8x^2+8x^3+3x^4$, $C=2+4x+3x^2$. Then
$$
              |P_2(x+iy)|^2=(x^2+u)(A^2+Bu+Cu^2+u^3).
$$
For $x\ge3/5$ one has $B>0$ and increasing. At $x\ge 1/\sqrt 2$ already $xA>2$, so only $0\le x\le 1/\sqrt 2$ needs checking. Write $u_0=(11-22x^2)/8$. For $u\ge u_0$ the second factor is increasing. Indeed on $[0,1/2]$ its derivative is at least $-4+4(11/16)+3(11/16)^2>0$. On $[1/2,3/5]$ use $B\ge-13/16$, $C\ge19/4$ and $u_0\ge77/200$. Above $3/5$ use $B>0$.

At $u=u_0$, multiply the squared modulus minus $4$ by $4096$ to get the polynomial with coefficients in ascending order
$$
 (1953,38368,-27848,-92480,71960,124544,-114464,-87808,38416).
$$
For this polynomial $F$, the coefficients of $4^8(1+t)^8 F(3t/(4(1+t)))$ are
$$
 (127991808,2909798400,15758229504,38054264832,48273561600,
   34977693696,15647804928,3622029312,8245776).
$$
Positivity on $0\le x<3/4$ follows, proving (13) since $|P_2|\le2$ on $M$.

The positive first moment of the right half ellipse in (13) is $\sqrt{11/8}/(3\pi)$. Subtract the positive moment $1/(96\pi)$ of the right half disk of radius $1/4$ already counted within the cardioid. This gives
$$
 \Re\int_M c\,dm\le-1/8+\frac{\sqrt{11/8}}{3\pi}-\frac1{96\pi}
               <-3/1000 ,
$$
using $\sqrt{11/8}<47/40$ and $\pi>25/8$.

Finally put $q_n=P_n/(P_n-16)$. If all six fixed orders worked without correction, (2) would imply $\int_M q_n^j dm\to0$ for $1\le j\le6$. But
$$
          c=P_{n+1}-P_n^2=-16\sum_{j\ge1}q_{n+1}^j
                      -256\sum_{j\ge2}(j-1)q_n^j .
$$
The two tails beyond $j=6$ are absolutely bounded after integration by
$$
      \frac1{7^6}\left(\frac{16}{6}+256+\frac{256}{36}\right)
                 < 3/1000 ,
$$
since $a\le1$ by the exterior area theorem. This contradicts (12). Thus the correction in (8) can change the answer even at a fixed positive order. Neither version sums the conjugated terms across unbounded depths.
