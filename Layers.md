# Which blocks carry the area?

Informal proof for review, December 28, 2026. Fix $P_0=z$, $P_{n+1}=P_n^2+z$, and $a=|M|/\pi$. Work in the Gaussian space of [TargetJet](TargetJet.md). We now let degree and scale grow together,
$$
 D=2^n,\qquad t=D^{3/2},\qquad
  \frac{D}{\log D}\le\log|T|\le\frac{2D}{\log D},
 \qquad Q=P_n/T,\qquad W=(Q-1)^\dagger .
$$
Use physical coordinates with $t e^{-t|z|^2}dm(z)$, $dm=dA/\pi$. Thus $W$ includes the extra factor $T$ compared with TargetJet. Let $J_k$ consist of functions divisible by $(Q-1)^k$, with projections $\Pi_k$, and $E_k=\Pi_k-\Pi_{k+1}$. The $E_k$ have rank $D$ and split the space into mutually orthogonal layers. All limits below are uniform in these targets. For a shorter proof of the integer count alone and general target regimes see [ShiftZero](ShiftZero.md) §§4 to 5.

The leading term in TargetJet (5) for a fixed polynomial came from maps between adjacent layers. Here the result changes. We prove
$$
 \boxed{\displaystyle
  \frac1t\|W\|_{\rm HS}^2\longrightarrow a,\qquad
  \frac1t\sum_{i\ne j}\|E_i W E_j\|_{\rm HS}^2\longrightarrow0 .}     \tag{1}
$$
In fact the sum over adjacent decreasing steps $E_{k-1}WE_k$ divided by $t$ is $O((\log D)^C/D)$ for some absolute $C$.

For each $k\ge1$ count the eigenvalues strictly greater than $1/2$ of the Hermitian part of $-E_k W E_k$ on its $D$-dimensional space. Write this integer as $r_k$. A consequence of (1) will be
$$
                  \frac1t\sum_{1\le k\le 4t/D} r_k\longrightarrow a . \tag{2}
$$
The density of those integers still needs an independent evaluation. The powers of $P_n-T$ have been kept exact throughout.

## 1. Estimates at the level of the target

Write $h=\log|Q|$. Let $L=\log D$. All constants denoted by $C$ may increase, and $\varepsilon$ denotes an error of size $O_A(D^{-A})$ for every fixed $A>0$, also after multiplying by fixed powers of $D$. Consider $|P_n|\ge e^{D/(3L)}$. On this set
$$
 \alpha=\frac{P_n'}{D P_n},\qquad
       |\alpha|+|\alpha'|\le L^C,\qquad
       |\alpha(z)|\ge c_K/L\quad(|z|\le K) .                        \tag{3}
$$

Indeed all roots of $P_n$ lie in $M$. Within distance $6^{-j}$ of $M$, $j\le n$, the orbit through $P_j$ stays bounded by three, by comparison with the bounded orbit and multiplication of the error by at most five each step. There $\log^+|P_n|\le C D2^{-j}$ by the squaring recurrence. Choosing $j=\lceil\log_2(C' L)\rceil$ with large fixed $C'$ gives distance at least $L^{-C}$ from $M$ on the indicated set. The first bound follows by partial fractions.

For the lower bound all critical values of $P_n$ lie in the closed disk of radius two, as in [UnitLogs](UnitLogs.md) §1. For $\exp u=P_n(z)$ the inverse branch of $P_n$ along $\exp v$ starting at $z$ is holomorphic on $|v-u|<D/(6L)$. When $|z|\le K$, the image is bounded by a constant depending only on $K$, since $|P_n(z)|\le(K+2)^D$ and $|P_n(w)|\ge(|w|-2)^D$ for $|w|>2$. Cauchy's estimate gives $|P_n(z)/P'_n(z)|\le C_K L/D$, as required. Extend $\alpha$ to a bounded Lipschitz function $\alpha_0$ by multiplying by a smooth cutoff in $L\log |P_n|/D$ equal to zero up to $1/3$ and one from $1/2$ on. Its norm and Lipschitz constant are bounded by $L^C$.

Let $1\le k\le\lceil4t/D\rceil$, $m=kD$, and put
$$
  H=Q^k,\quad N=(Q-1)^k,\quad
  R=(1+H^*H)^{-1},\qquad C_0=(1+HH^*)^{-1}.
$$
We use $H,Q,N$ also for the multiplication operators. For $\|f\|^2+\|Hf\|^2\le1$ we claim
$$
     \|(N-(-1)^k-H) f\|+
     \|((Q-1)^{k-1}-(-1)^{k-1})f\|\le\varepsilon,\qquad
     \|R^{1/2}H R^{1/2}\|\le\varepsilon .                            \tag{4}
$$

On the band $|h|\le D^{1/8}$ apply the submean inequality for $\log|f|^2$ on the disk of radius $t^{-1/2}$ about $z$. The disk lies in the region of (3) for large $D$ by the derivative bound up to its first possible exit. The center has $|z|\le4$. On this disk $h$ differs from its affine linearization by at most $C D L^C/t$. Its gradient at the center has length at least $c D/L$, so the disk average of $h_+=\max(h,0)$ is at least $c' D^{1/4}/L$. Apply the arithmetic-geometric mean inequality to
$(1+e^{2kh})|f|^2e^{-t|z|^2}$, whose average on this disk is at most one. The disk average of $t|z|^2$ exceeds its value at the center by $1/2$. Consequently throughout the band
$$
       (1+|H(z)|^2)|f(z)|^2 e^{-t|z|^2}
                           \le e^{-c'' kD^{1/4}/L}.
$$
This absorbs the binomial coefficients in (4) even after integration. Off this band, for $1\le j<k$,
$$
    \binom{k}{j}\frac{|Q|^j}{(1+|Q|^{2k})^{1/2}}
            \le (k e^{-D^{1/8}})^{\min(j,k-j)} .
$$
The second binomial expansion in (4) uses smaller coefficients. For the sandwiched operator apply the same band bound to both input functions after $R^{1/2}$. Off the band use $|H|/(1+|H|^2)\le e^{-kD^{1/8}}$ and Cauchy-Schwarz. This proves (4).

## 2. A uniform bound for the intermediate singular values

The estimate needed here is
$$
             \operatorname{Tr} R(1-R)\le L^C(1+t/m) .               \tag{5}
$$
Write $d=t^{-1/2}\partial_z$, $Z=d^*=\sqrt t\,z$, and $K=[d,H]$. By [Half](Half.md),
$$
       \|C_0^{1/2} K R^{1/2}\|_{\rm HS}^2=m .
$$
We also have $\operatorname{Tr}R^{1/2}=O(t)$ uniformly in our range. Indeed, the eigenvalues $\lambda_j$ of $H^*H$ satisfy
$$
                    \lambda_j\ge |T|^{-2k}(j/t)^m
$$
by [Directional](Directional.md) §3. The tail after $4t$ in the trace of $R^{1/2}$ is exponentially small by summing this bound, since $|T|^{1/D}\to1$. Also $\operatorname{Tr}C_0=m+\operatorname{Tr}R=O(t)$.

For a Lipschitz function $u$ let $T_u$ be multiplication followed by the orthogonal Gaussian projection $P$. For bounded $u$ we have
$$
  \|[C_0^{1/2},T_u]\|_{\rm HS}\le C\operatorname{Lip}(u),
     \qquad
  \|(I-P)uP\|\le C\operatorname{Lip}(u)/\sqrt t .                    \tag{6}
$$
For the first inequality use the current of Directional §1 with $c_i=1/(1+\lambda_i)$. At a pair $\lambda_i<\lambda_j$,
$$
    (\sqrt{c_i}-\sqrt{c_j})^2
                \le(c_i-c_j)(1-\lambda_i/\lambda_j).
$$
In those coordinates $u_{ij}=(1-\lambda_i/\lambda_j)|d^g_{ij}|^2$ and $v_{ij}\ge(1-\lambda_i/\lambda_j)|d^g_{ji}|^2$. Hence $\|[d,C_0^{1/2}]\|_{\rm HS}^2\le m$.

Extend $A=C_0^{1/2}$ by zero on the ambient $L^2$ complement. The squared Hilbert-Schmidt norm of its commutator with multiplication by $z$ equals
$$
          t^{-1}\big(\|[Z,A]\|_{\rm HS}^2+\operatorname{Tr} C_0\big).
$$
Indeed the other block uses $\|(I-P)\bar z f\|^2=\|f\|^2/t$ on holomorphic functions, by $[d,Z]=I$. These products are Hilbert-Schmidt here. For example for the positive singular pairs of $H$, the moment estimates below bound $\|Zg_j\|^2$ by a constant times $t(1+\lambda_j^{1/m})+m$, summable against $c_j$ by the eigenvalue bound. In the ambient kernel the commutator with $u$ multiplies entries by $u(z)-u(w)$, bounded by $\operatorname{Lip}(u)|z-w|$. Compressing gives the first bound of (6). For the second, the projection kernel in unweighted coordinates has modulus $t e^{-t|z-w|^2/2}$ against $dm$. Apply the Schur test to its commutator with $u$ and take the off-diagonal block.

Since $K$ multiplies by $(m/\sqrt t)\alpha H$, we have
$$
 \left\|T_{\alpha_0} C_0^{1/2} H R^{1/2}\right\|_{\rm HS}
     \le \sqrt{t/m}+C L^C .                                         \tag{7}
$$
To see this, first approximate $(\sqrt t/m)K$ by $T_{\alpha_0}H$. The error is the projection of a multiplication supported where $|P_n|\le e^{D/(2L)}$. There $|\alpha H|\le \varepsilon$ by the derivative bound (3) at that outer level and the maximum modulus principle applied to $H'/m$ inside. This gives negligible error after multiplying by $R^{1/2}$ on the right. Commute $C_0^{1/2}$ past $T_{\alpha_0}$ by (6), using $\|H R^{1/2}\|\le1$.

For a positive singular pair $H f_j=\sqrt{\lambda_j} g_j$ we have
$$
 \|z f_j\|^2\le C(1+\lambda_j^{1/m}),\qquad
 \|z g_j\|^2\le\|z f_j\|^2+m/t .
$$
The first follows from $|z|\le2+|T|^{1/D}|H|^{1/m}$ and Jensen. The second is Directional (5) tested on this pair. In the sum $\operatorname{Tr} R(1-R)$ discard $j>4t$, and among the others those with $\lambda_j$ outside $[e^{-D/(2L)},2^m]$. Their combined contribution is negligible. For the retained indices at least half the mass of $g_j$ lies in a fixed disk by the second moment bound. The mass in $|P_n|\le e^{D/(2L)}$ is negligible by $g_j=Hf_j/\sqrt{\lambda_j}$. Therefore $\|\alpha_0 g_j\|\ge c/L$ by (3), and the same lower bound with a smaller constant holds for $\|T_{\alpha_0}g_j\|$ by (6). Squaring (7) and expanding on the $f_j$ now proves (5), since the weight on $\|T_{\alpha_0} g_j\|^2$ is $\lambda_j/(1+\lambda_j)^2$.

## 3. Crossing one cut

For $1\le k\le\lceil4t/D\rceil$ we have the sharper relation
$$
 \boxed{\displaystyle
     \|E_{k-1}WE_k\|_{\rm HS}^2=\operatorname{Tr}R(1-R)+O(\varepsilon).} \tag{8}
$$
Put $G=N R^{1/2}$. Its range is $J_k$ because the graph domains of $H$ and $N$ agree. By (4), $G^*G=I+O(\varepsilon)$ in operator norm. Thus $U=G(G^*G)^{-1/2}$ is an isometry onto $J_k$ within $\varepsilon$ of $G$ in norm, with $\Pi_k=UU^*$.

Moreover
$$
       W U=(-1)^{k-1}R^{1/2}+O_{\rm HS}(\varepsilon) .               \tag{9}
$$
For $G$ this follows from $W G=(Q-1)^{k-1}R^{1/2}$ and (4), provided the binomial error also tends to zero in Hilbert-Schmidt norm. On the first $4t$ input singular vectors the operator norm estimate suffices. In the tail use Hölder on the probability density of $f_j$ to obtain for $0\le l<k$
$$
      \|Q^l R^{1/2} f_j\|\le \lambda_j^{-(k-l)/(2k)}
                   \le \left(|T|(t/j)^{D/2}\right)^{k-l}.
$$
This absorbs all binomial factors after summing the squares over $j>4t$. Passing from $G$ to $U$ costs a negligible error by $\operatorname{Tr}R=O(t)$.

Now $WJ_k\subset J_{k-1}$ and $WJ_{k+1}\subset J_k$, so (9) gives
$$
 \|E_{k-1} W E_k\|_{\rm HS}^2
   =\|(1-\Pi_k) W U\|_{\rm HS}^2
   =\operatorname{Tr} R-\|R^{1/2} U\|_{\rm HS}^2+O(\varepsilon).
$$
By (4), $R^{1/2}U=(-1)^k R+O(\varepsilon)$ in operator norm. Since the trace norms of both terms are $O(t)$, their squared Hilbert-Schmidt norms differ negligibly, proving (8).

For the remaining layers $k>4t/D$, again by Hölder and the monomial comparison, now applied to $N$ directly,
$$
    \|W|_{J_k}\|\le\left(\inf_{f\ne0}\frac{\|N f\|}{\|f\|}\right)^{-1/k}
          \le |T|\left(\frac{e t}{kD}\right)^{D/2}.
$$
Indeed the infimum is at least $\sqrt{(kD)!}/(|T|^k t^{kD/2})$. Summing the squared operator bounds times $D$ gives a negligible tail. This proves the asserted bound on adjacent decreasing steps by summing (5) and (8).

## 4. The diagonal blocks

Use (9) at $k=1$. Write $R_1=(1+Q^* Q)^{-1}$. Since $W=W\Pi_1$ we have
$$
            W=R_1 Q^*-R_1+O_{\rm HS}(\varepsilon),
        \qquad \|R_1 Q^*\|_{\rm HS}^2=\operatorname{Tr} R_1(1-R_1).
$$
Indeed $W=(WU)U^*$ and replacing $U^*$ by $G^*$ costs negligible error. By (5) we conclude
$$
          \|W+R_1\|_{\rm HS}^2=O(L^C\,t/D).
$$
In particular $t^{-1}\|W\|_{\rm HS}^2\to a$ since $\operatorname{Tr}R_1/t\to a$ by [Sections](Sections.md) §3 and $\operatorname{Tr}R_1(1-R_1)/t\to0$. The only strictly upper blocks of $W$ that can be nonzero are the adjacent decreasing ones. Their squared norms sum to $O(L^C t/D)$ by §3. Since $R_1$ is self-adjoint, the strict lower blocks satisfy the same bound, proving (1).

Let $P_1$ be the spectral projection of $R_1$ above $1/2$. Then
$$
     \|R_1-P_1\|_{\rm HS}^2\le\operatorname{Tr} R_1(1-R_1)
                       \quad\text{and}\quad
     |\operatorname{Tr}R_1-\operatorname{rank}P_1|
                     \le2\operatorname{Tr}R_1(1-R_1).
$$
Let $A$ be the diagonal block part of $-(W+W^*)/2$. Then $\|A-P_1\|_{\rm HS}^2=O(L^C t/D)$. Its spectral projection $P_A$ above $1/2$ has rank $\sum_{1\le k\le4t/D}r_k$ because $W E_0=0$ and the other omitted blocks have norm below $1/2$. Rounding the eigenvalues at $1/2$ gives the nearest projection in Hilbert-Schmidt distance. Indeed in an eigenbasis of $A$ each diagonal contribution to $\|A-P\|_{\rm HS}^2$ is a convex combination of the squared distances of the eigenvalue to zero and one, for any finite-rank orthogonal projection $P$. Hence
$$
   |\operatorname{rank}P_A-\operatorname{rank}P_1|
     \le \|P_A-P_1\|_{\rm HS}^2\le4\|A-P_1\|_{\rm HS}^2 .
$$
This proves (2). It also gives an exact inertia test. For $h\in E_k$ with $k\ge1$,
$$
       2\langle h,(A-\tfrac12 I)h\rangle
                              =\|W h\|^2-\|Q W h\|^2 .
$$
This is just $h=(Q-1)W h$ expanded. So $r_k$ is the positive index of the indicated form on that layer.

## 5. How to compute each integer from the roots

The finite matrices in (2) have explicit entries. Return to the unit oscillator coordinate and write $q(x)=P_n(x/\sqrt t)/T$. Let $x_i$ be the distinct roots of $q-1$, and use jets
$$
                  h_l=\big(h^{(l)}(x_i)/l!\big)_{i=1}^D .
$$
On $E_j$ the coordinates $h_j$ give an isomorphism to $\mathbb C^D$ by interpolation. Use their Gram metric $G_j$, meaning that the norm squared is $h_j^*G_j h_j$. Define
$$
 \begin{aligned}
 X&=\operatorname{diag}(x_i),\qquad
 Y_j=G_j^{-1}X^* G_j,\qquad
 S_j=(Y_0+\cdots+Y_{j-1})/j\quad(j\ge1),\\
 V&=q'(X)^{-1},\qquad B=\tfrac12 q''(X)V^2 .
 \end{aligned}
$$
The metric $G_j$ is the last $D$ by $D$ diagonal block of the **inverse** of the Gram matrix of the jet evaluation vectors through order $j$. Indeed the minimum norm interpolation vector with data $(0,\ldots,0,h_j)$ belongs to $E_j$. Its squared norm follows by the same right inverse as in TargetJet (2). Those kernel entries in rows $(a,l)$ and columns $(b,r)$ are
$$
               \frac{\partial_x^l\partial_y^r e^{xy}}{l!r!}
                       \bigg|_{x=x_a,\,y=\bar x_b}.
$$

We obtain for $j\ge1$ the full matrix
$$
    \boxed{\displaystyle
       -E_j W E_j \ \longleftrightarrow\
                     A_j=B+S_j V-V S_{j+1} .}                      \tag{10}
$$
Thus $r_j$ is the positive inertia of the Hermitian matrix
$G_j A_j+A_j^*G_j-G_j$. The adjoint here is the ordinary conjugate transpose.

Indeed on $E_j$ the compression of multiplication by $x$ is $X$ in these coordinates. Its adjoint is $Y_j$. By differentiation, $d h$ has just the two layers $E_{j-1}$ and $E_j$ and their coordinate vectors are $j h_j$ and $Y_j h_j$, respectively. It follows inductively that
$$
                              h_{j+1}=S_{j+1} h_j .
$$
For $j=0$ this is just $h_1=Y_0 h_0$. In the induction step compare the order $j$ coefficient of $d h$ to get
$(j+1)h_{j+1}=(j S_j+Y_j) h_j$.
Now for $j\ge1$, $Wh=h/(q-1)$ has order $j-1$ coefficient $V h_j$ and order $j$ coefficient $V h_{j+1}-B h_j$. The $E_{j-1}$ part of $Wh$ contributes $S_j V h_j$ to the latter coefficient. Subtracting proves (10).

More generally, for $l\ge0$ the entire array is fixed by the ordered matrix products
$$
    h_{j+l}=\frac{j!}{(j+l)!}
     \sum_{a_0+\cdots+a_j=l}Y_0^{a_0}Y_1^{a_1}\cdots Y_j^{a_j} h_j .
$$
Apply $d^{j+l}$ to $h$ and evaluate at the roots. A term reaching layer zero must descend $j$ times in order, giving $j!$, with the remaining steps spent at the individual layers.

## 6. Cancellation in the trace

For every $l\ge1$,
$$
 \sum_{j=1}^l\operatorname{Tr} A_j
             =l\operatorname{Tr}B+\operatorname{Tr} V(S_1-S_{l+1}),
 \qquad
 \operatorname{Tr} B=\frac12\sum_{P_n'(c)=0}\frac{T}{T-P_n(c)} .    \tag{11}
$$
The first equality telescopes. For the second use $T\partial_T x_i=V_{ii}$ and
$q''(x_i)/(2q'(x_i))=\sum_{b\ne i}1/(x_i-x_b)$. Thus $\operatorname{Tr}B=T\partial_T\log\Delta(x)$. The squared Vandermonde is a nonzero constant times the product of $T-P_n(c)$ over critical points counted with multiplicity, by the resultant formula. In particular $\operatorname{Tr} B=(D-1)/2+O(D/|T|)$.

The cumulative integers satisfy, uniformly for $l\le4t/D$,
$$
       \sum_{j=1}^l r_j
             =l(D-1)/2+\Re\operatorname{Tr} V(S_1-S_{l+1})+o(t).
$$
Indeed $\|A-P_A\|_{\rm HS}=o(\sqrt t)$ by §4, and the partial trace has rank at most $4t$. The Hermitian part in the layer metric has trace $\Re\operatorname{Tr} A_j$. The half contributed by the discriminant in (11) is explicit. The remaining trace can have the same order as the full answer.

For precision about that endpoint, let $H_j$ be as in [TargetJet](TargetJet.md) after centering the roots, with target $T$. The centroid is constant under target shifts, so translation multiplies the uncentered determinant by a factor independent of $T$. Then exactly
$$
     \operatorname{Tr} V S_j-j\operatorname{Tr}B
                  =\frac{T}{j}\partial_T\log H_j
                  =-\operatorname{Tr}(W\Pi_j).                     \tag{12}
$$
For the first equality differentiate the Gram determinant of jet rows of orders $0$ through $j-1$. The operator $T\partial_T$ takes the order $l$ evaluation row to $(l+1)V$ times the order $l+1$ row. All replacements except the last have zero trace because they repeat existing rows. In the last row the matrix of the order $j$ evaluation on minimum norm interpolants with only order $j-1$ prescribed is $S_j$. Thus the derivative before the Vandermonde normalization is $j\operatorname{Tr} V S_j$. The holomorphic part of that normalization subtracts $j^2\operatorname{Tr}B$ by (11).

For the second equality, in finite polynomial sections take the derivative of the Gram determinant for multiplication by $(P_n-T)^j$ using [Sections](Sections.md) §5 and divided differences at the repeated roots. The resulting trace divided by $j$ is the trace of $-W$ on the output range, since the derivative of a column under $T\partial_T$ is $-j W$ applied to that column. Those projections tend strongly to $\Pi_j$, by the polynomial core. The derivative of the normalized determinant converges by the derivative evaluation formula. The trace converges by the trace class property proved in [ShiftZero](ShiftZero.md) §1.

In particular at $l\ge4t/D$ the far endpoint $\operatorname{Tr} V S_{l+1}$ differs from $(l+1)\operatorname{Tr}B$ by $o(t)$ by the tail bound of §3. The near endpoint in (11) therefore retains the entire original target derivative. The telescoping identity alone does not evaluate it.
