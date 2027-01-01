# A determinant and two time directions for the Laplace recurrence

Informal research, 1 January 2027. Use $dm=dA/\pi$, $a=m(M)$ and $M^+=M\cap\mathbb H$. Put $W+1/W=z$, $|W|>1$. With [the chordal coordinate](ChordalHeat.md#1-from-the-upper-half-of-the-exterior-to-a-density) set
$$
    F(z)=\Psi(W(z)),\qquad V(z)=F(z)+1/2=z-G(z),\qquad
    G(z)=\int_{-2}^2\frac{\rho(x)}{z-x}\,dx,\quad
    \phi(t)=\int e^{-itx}\rho(x)\,dx,\quad m_0=\int\rho=\frac78 .
$$
Here $\Psi$ is the inverse exterior map of the Mandelbrot set. Use [the positive pair measure](ChordalKernel.md#1-getting-the-logarithm-including-boundary-landings) $K$. In this note use a minus sign on the **first** Fourier variable
$$
      \chi(t,s)=\iint e^{-itx+isy}\,dK(x,y),\qquad
      L(t,s)=\sqrt{ts}\,\chi(t,s).
$$
We use the same symbol for an integral operator and its kernel. On $L^2(0,\infty)$ the operator $L$ is a positive contraction. The compression $L_T$ to $(0,T)$ is trace class with norm strictly less than one. We obtain
$$
 \boxed{\displaystyle
     \det(I-L_T)=\exp(-m_0T^2/2),\qquad
     \lim_{s\downarrow0}\frac{(L-L^2)(s,s)}s=\frac a2 .}              \tag{1}
$$
The determinant fixes a sum of all the traces. In the second identity the square alone is essential. Below, an exact comparison on the two sides of one triangular operator shows how these two formulas differ.

## 1. A single function of time and frequency

For $r\ge0$ use ordinary one-sided convolution and write
$$
     \phi_\tau(r)=\sum_{k\ge0}\frac{(-\tau r)^k}{(k+1)!}
                                      \phi^{*(k+1)}(r).
$$
This is entire in both variables using straight segments for complex $r$. For real $\tau\ge0$ it is exactly the Fourier transform of [the density in the semicircle flow](ChordalHeat.md#2-the-evolving-density). For $\tau<0$ the definition is by the series.

In fact $\phi_\tau$ corresponds to the germ at infinity
$$
   G_\tau(z)=G(z-\tau G_\tau(z))
            =-i\int_0^\infty e^{izr}\phi_\tau(r)\,dr                  \tag{2}
$$
on a sufficiently high horizontal half-plane. For real $r\ge0$ the simplex bound is $|\phi^{*(k+1)}(r)|\le m_0^{k+1} r^k/k!$. This gives exponential order in $r$, locally uniformly in $\tau$. Lagrange inversion gives
$$
       G_\tau=\sum_{k\ge0}\frac{(-\tau)^k}{(k+1)!}
                                      \partial_z^k(G^{k+1}).
$$
One can expand the solution of $w=z-\tau G(w)$ at $\tau=0$ by residues on a circle around $z$ of radius $|z|/2$. This also proves convergence near infinity for each bounded set of times. The integral in (2) now follows term by term, since $(ir)^k(-i)^{k+1}=-i r^k$. Fourier uniqueness at positive height gives the claim at nonnegative times.

In particular for $s\ge0$
$$
 \begin{aligned}
 e^{isV(z)}
    &=e^{isz}\left(1+\int_0^\infty e^{izr}H_s(r)\,dr\right),\\
 H_s(r)&=\sum_{k\ge1}\frac{(-s)^k}{k!}\phi^{*k}(r)
                      =-s\phi_{s/r}(r).
 \end{aligned}                                                        \tag{3}
$$
Use continuous values at $r=0$ here and in similar expressions below. This follows by expanding $e^{-isG}$, with absolute convergence at every positive height. The same formula works for complex $s$. The additive identity $H_{s+u}=H_s+H_u+H_s*H_u$ follows from multiplication.

The genuine quadratic equations act on these functions. With $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $d=2^n$, $L_d=W^d+W^{-d}$ and $B_n=L_d-P_n(F)$ for $n\ge1$, we have
$$
      (L_d(z)-P_n(z-\tfrac12-i\partial_s))e^{-isG(z)}
                                  = B_n(z)e^{-isG(z)} .
$$
Thus for $\phi_1^{\rm orb}$ the Fourier transform of $\Im P_1(F(x+i0))/\pi$,
$$
      (\partial_s^2-2\partial_r\partial_s-2m_0)H_s(r)=
              -i(\phi_1^{\rm orb}+\phi_1^{\rm orb}*H_s)(r).            \tag{4}
$$
Indeed $i\partial_s$ inserts $G$ and $B_1=2zG-G^2-2m_0$. Integrating by parts in $r$ uses $\partial_s H_s(0)=-m_0$, canceling the constant. The data are $H_0=0$, $\partial_sH_s|_{s=0}=-\phi$. See [the full convolution recurrence](ChordalHeat.md#5-one-sided-convolution-with-no-unknown-angular-labels) and [the backward form](BackwardFlow.md).

## 2. Two positive operators

For $t>s>0$ define a lower triangular kernel
$$
     A(t,s)=\sqrt{t/s}\,H_s(t-s)
            =-\sqrt{ts}\,\phi_{s/(t-s)}(t-s).
$$
Set $A(t,s)=0$ at $t<s$. Use $C=I+A$. Define also
$$
      B(t,s)=\sqrt{ts}\int_{M^+}
        e^{is(c+1/2)-it(\bar c+1/2)}\,dm(c).
$$
Then
$$
       \boxed{\displaystyle
          I-C^*C=B,\qquad I-CC^*=L,\qquad L-L^2=CBC^*.}              \tag{5}
$$

For the first identity start with $h$ smooth and compactly supported in $(0,\infty)$. The holomorphic function
$$
            D_h(z)=\int_0^\infty e^{isz}h(s)\frac{ds}{\sqrt s}
$$
has $\int_{\mathbb H}|D_h'|^2dm=\|h\|_2^2$ by Plancherel. Equation (3) gives $D_h\circ V=D_{Ch}$ at every positive height. On the output side one may first use the simplex bound to integrate with exponential damping. Plancherel and Tonelli then give the norm identity even before knowing that $Ch$ is square integrable. Since $V$ takes $\mathbb H$ univalently onto $\mathbb H\setminus(M^++1/2)$,
$$
           \|Ch\|^2=\|h\|^2-\int_{M^++1/2}|D_h'|^2\,dm .
$$
This establishes the first identity and gives a contraction by extension. The triangular description holds on each finite interval by boundedness of its integral kernel there.

For the second take $k_z(t)=\sqrt t\,e^{-it\bar z}$ for $z\in\mathbb H$. The inner product is linear in the second slot. Then $D_h'(z)=i\langle k_z,h\rangle$ and $C^*k_z=\overline{V'(z)}\,k_{V(z)}$. Consequently
$$
 \begin{aligned}
    \langle k_z,(I-CC^*)k_w\rangle
       &=\frac{V'(z)\overline{V'(w)}}{(V(z)-\overline{V(w)})^2}
                                             -\frac1{(z-\bar w)^2}\\
       &=\partial_z\partial_{\bar w}\log\frac{V(z)-\overline{V(w)}}{z-\bar w}\\
       &=\iint\frac{dK(x,y)}{(z-x)^2(\bar w-y)^2}.
 \end{aligned}
$$
The last line is [the double Cauchy identity](ChordalKernel.md#1-getting-the-logarithm-including-boundary-landings). It equals the pairing of $k_z,k_w$ with the stated kernel $L$. To see uniqueness directly, $I-CC^*=-A-A^*-AA^*$ has a locally bounded kernel with at most polynomial growth by (3) and $|\phi_\tau|\le m_0$ for $\tau\ge0$. Fourier uniqueness in two variables at fixed positive heights suffices. The last identity of (5) follows by multiplication.

Thus we have the pointwise formula for $t>s>0$
$$
 \chi(t,s)=\phi_{s/(t-s)}(t-s)
         -\int_0^s u\,\phi_{u/(t-u)}(t-u)
                        \overline{\phi_{u/(s-u)}(s-u)}\,du .           \tag{6}
$$
The column formula, with $\mathcal B(s)=\int_{M^+}e^{-2s\Im c}\,dm(c)$, and the row formula on the diagonal are
$$
 \boxed{\begin{aligned}
        m_0-\mathcal B(s)&=\int_0^\infty (s+r)|\phi_{s/r}(r)|^2\,dr,\\
        m_0-\chi(t,t)&=\int_0^t(t-r)|\phi_{(t-r)/r}(r)|^2\,dr .
 \end{aligned}}                                                       \tag{7}
$$
These follow by approaching the diagonal in the operator identities from $t>s$. The triangular kernel there tends to $-s m_0$. For the infinite integral, $H_s$ depends continuously on $s$ in $L^2((1+r)dr)$, and $H_s/s\to-\phi$ in this space as $s\downarrow0$. Indeed $e^{-isG}-1$ and its derivatives with respect to $s$ have this property on the transform side, by the ordinary and derivative Plancherel identities. For clarity, $G$ is bounded in $\mathbb H$, has square integrable boundary values and finite Dirichlet integral. On any bounded $s$ interval each difference after division by $s$ has a removable value at zero, with magnitude bounded by a constant times $|G|$ and derivative in $z$ bounded by a constant times $|G'|$. Apply dominated convergence and Plancherel on horizontal lines, letting their height decrease to zero. Translation continuity now justifies the diagonal limit.

In (5), $CBC^*$ has a continuous kernel after division by $\sqrt{ts}$ up to zero on each bounded square. In that quotient every term except $B$ vanishes at $(0,0)$, because a factor $A$ brings an integral up to one of the small endpoints. This proves (1)'s second identity using the continuous kernel representative. Equivalently the first row of (7) at $s=0$ is
$$
                  m_0-a/2=\int_0^\infty r|\phi(r)|^2\,dr .
$$

## 3. The truncated determinant

Let $C_T=I+A_T$ be the compression of $C$ to $(0,T)$. Triangularity gives
$$
               I-L_T=C_T C_T^* .
$$
Each $C_T$ is invertible, since the $n$th iterate of the bounded triangular kernel has norm at most $(T\|A_T\|_\infty)^n/n!$ by ordered integration. Thus $0\le L_T$ and $\|L_T\|<1$. The kernel $L_T$ is continuous positive semidefinite with finite diagonal integral, hence trace class with trace equal to that integral. This last fact follows also by projecting onto step functions on nested partitions and taking the limit of their traces.

Here is a proof of the determinant including the diagonal normalization. Divide $(0,T)$ into $N$ cells of length $h=T/N$ with midpoints $t_i$. Replace $A$ by a kernel $\widetilde A_N$ constant on each cell pair, using the midpoint value for $i>j$, zero for $i<j$ and **half** the lower limit $-t_i m_0/2$ on each diagonal cell. Then
$$
          \det((I+\widetilde A_N)(I+\widetilde A_N)^*)
           =\prod_{i=1}^N(1-h t_i m_0/2)^2
            \longrightarrow e^{-m_0 T^2/2}.
$$
Indeed on the normalized step basis this is a triangular determinant squared, and the complement contributes one. To justify the limit on the operator side, $\widetilde A_N\to A_T$ in Hilbert–Schmidt norm. Put $\widetilde L_N=I-(I+\widetilde A_N)(I+\widetilde A_N)^*$. Then $\widetilde L_N\to L_T$ in Hilbert–Schmidt norm too, and
$$
       \operatorname{Tr} \widetilde L_N=\sum_i h t_i m_0-\|\widetilde A_N\|_{\rm HS}^2
                      \longrightarrow\operatorname{Tr} L_T
$$
by the diagonal of (6).
All traces of powers of order at least two converge by Hilbert–Schmidt convergence. The trace-log series converges uniformly for large $N$ since $\|\widetilde L_N\|$ stays below a fixed number less than one and $\|\widetilde L_N\|_{\rm HS}$ stays bounded. This proves the determinant identity. In particular
$$
                \sum_{k\ge1}\frac{\operatorname{Tr}L_T^k}k
                                     =m_0T^2/2
$$
at every $T$.

The opposite truncation gives
$$
           I-B_T=C_T^* C_T + X_T^* X_T,\qquad
           X_T=\mathbf1_{(T,\infty)} C\mathbf1_{(0,T)} .
$$
The term $X_T^* X_T$ is positive trace class, with trace
$$
            \operatorname{Tr}(L_T-B_T)
               =\int_0^T\int_T^\infty
                          ts |\phi_{s/(t-s)}(t-s)|^2\,dt\,ds .          \tag{8}
$$
Here $B_T$ is trace class by its continuous positive kernel and $C_T^*C_T$ is unitarily equivalent to $C_TC_T^*$ by invertibility. The first discrepancy gives
$$
       \lim_{T\downarrow0}\frac{2}{T^2}\operatorname{Tr} B_T
            =\frac a2,\qquad
       \lim_{T\downarrow0}\frac2{T^2}\|X_T\|_{\rm HS}^2=m_0-\frac a2 .
$$
Thus interchanging the two finite products in the determinant cannot isolate the area without accounting for the integral in (8).

## 4. Inverting on the finite interval

With $U_T=C_T^{-1}$ the lower triangular inverse is explicit
$$
        U_T=I+N_T,\qquad
        N_T(t,s)=\sqrt{ts}\,\phi_{-t/(t-s)}(t-s),\quad 0<s<t<T.       \tag{9}
$$
Indeed $V^{-1}(z)=z+G_{-1}(z)$ near infinity. Composing (2) at times $-1$ and $\tau$ gives $(G_{-1})_\tau=G_{\tau-1}$ as germs, directly by substitution. Thus the same expansion as (3) applied to $e^{is V^{-1}(z)}$ gives (9), using $-s/(t-s)-1=-t/(t-s)$. The kernel divided by $\sqrt{ts}$ is continuous on the closed triangle using the defining series with factors $t^k$ in place of $(-\tau r)^k$.

For a direct justification of matrix multiplication, apply the expansions successively at sufficiently large positive imaginary part, using $V^{-1}(V(z))=z$. For fixed $s$ the inner expansion has exponential order in the output variable by the simplex bound in (2) with $t^k$. For the outer expansion the forward triangular kernel is bounded by $m_0\sqrt{ts}$. These bounds give absolute convergence with sufficient damping. Uniqueness of the transform gives the inverse identity, which restricts to every finite triangular section.

Let $R_T=(I-L_T)^{-1}-I$. Since $I+R_T=U_T^*U_T$, its continuous kernel satisfies
$$
    \boxed{\begin{aligned}
         R_T(T,T)&=T m_0,\\
         \lim_{s\downarrow0}\frac{R_T(T,s)}{\sqrt{Ts}}&=\phi_{-1}(T),\\
         \lim_{s\downarrow0}\frac{R_T(s,s)}s
                         &=m_0+\int_0^T t|\phi_{-1}(t)|^2dt .
    \end{aligned}}                                                     \tag{10}
$$
In fact $N_T+N_T^*$ extends continuously across the diagonal with value $s m_0$, and the product $N_T^*N_T$ integrates from the larger argument to $T$. Equation (10) contrasts the time $-1$ sample with time zero in the final integral of §2. The change in sign of the time matters even for exponential growth. See [the quadratic backward equation and its growth](BackwardFlow.md).

## 5. A test with two cutoffs and a coupling

For $0\le x<T$ and $|\lambda|\le1$ let
$$
          D_T(\lambda,x)=\det(I-\lambda L|_{(x,T)})
$$
using compression to the indicated interval. Consider
$$
     b_T(\lambda)=\lim_{x\downarrow0}\frac2{x^2}
                       \left(\frac{D_T(\lambda,x)}{D_T(\lambda,0)}-1\right).
$$
This is holomorphic on $|\lambda|<1/\|L_T\|$. With $v_T(t)=\sqrt t\,\phi(t)$ on $(0,T)$ we have
$$
 \boxed{\begin{aligned}
     b_T(\lambda)
        &=\lambda m_0+
               \lambda^2\langle v_T,(I-\lambda L_T)^{-1} v_T\rangle,\\
     b_T(1)&=m_0+\int_0^T t|\phi_{-1}(t)|^2\,dt,\\
     [\lambda^2]b_T&=\int_0^T t|\phi(t)|^2\,dt\longrightarrow m_0-a/2 .
 \end{aligned}}                                                        \tag{11}
$$
To check this, use the trace-log expansion at the lower endpoint. Differentiating $\operatorname{Tr}((L|_{(x,T)})^k)$ with respect to $x$ gives $-k(L|_{(x,T)})^k(x,x)$ by the cyclic integral. For $k=1$ the diagonal is $x\chi(x,x)$. For $k\ge2$ the diagonal divided by $x$ is
$$
     \langle v_x,(L|_{(x,T)})^{k-2}v_x\rangle,\qquad
     v_x(t)=\sqrt t\,\chi(t,x)\quad(x<t<T).
$$
After extension by zero $v_x\to v_T$ in norm by the marginal identity, and the compressions converge in norm. The power bounds from $\|L_T\|<1$ allow passage to the limit locally uniformly in the stated disk. Integrating the logarithmic derivative gives the same leading coefficient for the ratio. This proves the first line. At $\lambda=1$ the diagonal limit of (10) gives the second line. At order two the expression is $\|v_T\|^2$, as claimed.

For $|\lambda|<1$ one may take $T\to\infty$ by strong convergence of the compressions and the uniform geometric bound, since $v(t)=\sqrt t\,\phi(t)$ belongs to $L^2(0,\infty)$. Denote this limit by $b(\lambda)$. In the next section we give a positive spectral representation on the closed unit interval. The end value at one need not be finite.

## 6. A common measure

Let $\mathcal A:L^2(0,\infty)\to L^2(M^+,dm)$ be
$$
     (\mathcal A h)(c)=\int_0^\infty\sqrt s\,
                            e^{is(c+1/2)} h(s)\,ds .
$$
This is the derivative restriction from §2 up to a unit factor. In particular $\mathcal A^*\mathcal A=B$. Write $P=\mathcal A\mathcal A^*$, and let $\nu_0,\nu_1$ be the scalar spectral measures of $L$ at $v$ and of $P$ at the constant function $1$, respectively. Then
$$
   \boxed{\begin{gathered}
        \omega=\nu_0+\nu_1,\qquad \omega([0,1])=m_0,\\
        d\nu_0(x)=x\,d\omega(x),\qquad d\nu_1(x)=(1-x)d\omega(x),\\
        b(\lambda)=\lambda\int_{[0,1]}\frac{d\omega(x)}{1-\lambda x},
        \qquad a/2=\int_{[0,1]}(1-x)\,d\omega(x).
   \end{gathered}}                                                      \tag{12}
$$
The total mass is immediate from §2. For the other assertions use
$$
                      C^*v=\mathcal A^*1 .
$$
Indeed in $I-C^*C=B$ take the column with second variable $s$, divide by $\sqrt s$ and send $s\downarrow0$. The negative column $-A(\cdot,s)/\sqrt s$ converges in $L^2$ to $v$ by (3), translation continuity and §2. That of $A^*$ is supported below $s$ and tends to zero in norm after division by $\sqrt s$. The column of $B$ divided by $\sqrt s$ is $\mathcal A^* e^{is(c+1/2)}$ and converges in norm as well. These column calculations can first be taken at almost every $s$ by Fubini on finite intervals.

Since $C^*L=BC^*$ and $\mathcal A^*P=B\mathcal A^*$, taking the spectral measure of the common vector at $B$ gives
$$
                        (1-x)d\nu_0=x\,d\nu_1 .
$$
This proves (12) by (11). In particular, the second coefficient at zero in (11) is a first moment, whereas the value toward one tests the opposite extreme of the measure.

One can also see why (10) at finite cutoff is delicate. For each fixed power $k$,
$$
      \langle v_T,L_T^k v_T\rangle\to \int x^{k+1}\,d\omega(x)\le m_0 .
$$
Yet [the backward growth law](BackwardFlow.md) gives exponential growth along a subsequence for the sum over all $k$ in (11) at one. More precisely, replacing the infinite sum by any number $N(T)$ of terms with $\log(1+N(T))=o(T)$ gives at most $m_0 N(T)$ and loses that exponential growth. The exact determinant, the growth rate and all finite initial data tested in [HeightControl](HeightControl.md) can coexist with different first moments. We do not have an independent evaluation of (12) for the full quadratic recurrence.
