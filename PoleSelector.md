# Selecting exactly the center poles by the quadratic recurrence

Informal proof for review, December 30, 2026. The product in [CenterJets §6](CenterJets.md#6-one-orbit-product-for-every-inverse-coefficient) has extra poles. There is a polynomial factor removing all of them without changing any of the wanted principal parts. The construction uses the orbit directly and needs no list of centers. We give a local proof independent of the linearization formulas and a positive integral test for what is left to evaluate.

## 1. A finite numerator

Put $x_0=0$, $x_{j+1}=x_j^2+c$, $f_c(z)=z^2+c$, and
$$
       H_{s,t}=\prod_{i=0}^{t-1}(x_{s+i}+x_i),\qquad
       U_n=\prod_{j=n}^{2n-1}(2x_j)^{-1}.
$$
Difference of squares gives $x_{s+t}-x_t=x_s H_{s,t}$, so
$$
             x_s(1-H_{s,t})=x_t(1-H_{t,s}).
$$
Consequently
$$
  F_n=\frac{\prod_{j=n+1}^{2n-1}(1-H_{j,n})}{(2x_n)^n}
       = U_n\prod_{j=n+1}^{2n-1}(1-H_{n,j}).                       \tag{1}
$$
Empty products are one. Let $P_n$ be the proper rational part of $F_n$ at infinity. To compute it one may perform the orbit operations in the numerator of the first expression modulo $x_n^n$, use the remainder of degree $<n2^{n-1}$, and divide by $(2x_n)^n$.

The first expression has poles only where $x_n=0$. For such a zero $b$, write $n=kd$ with $d$ its exact period. The zeros of each $x_j$, $j>0$, are simple by monicity and reduction modulo two, where the derivative is one. Thus $U_n$ has pole order $k$ at $b$. Each $H_{n,j}$ in the second expression vanishes to order at least $k$, using just $i=0,d,\ldots,(k-1)d$. It follows that the full principal part at $b$ is unchanged by (1).

Let $\alpha(c)$ be the local continuation of the period-$d$ point with $\alpha(b)=0$. The implicit function theorem applies to $f_c^d(z)-z$ since the spatial derivative is $-1$ there. Write $q_c=f_c^d$ and $\lambda=q_c'(\alpha(c))$. Since $q_c(z)=x_d(c)+O(z^2)$, $\alpha'(b)=x_d'(b)\ne0$. The multiplier $\lambda$ also has a simple zero, because among the cycle points only $\alpha$ vanishes at $b$.

Write $t=c-b$. For $u,v=O(t)$ the even polynomial $q_c$ has $q_c(u)-q_c(v)=O(t)(u-v)$, uniformly near $b$. Starting at $0,\alpha$ and iterating $k$ times gives $x_n-\alpha=O(t^{k+1})$. Propagate the difference for the next $n-1$ steps. In the product for $U_n^{-1}$, relative to the cycle starting at $\alpha$, all nonzero limiting factors have relative errors $O(t^{k+1})$, the others $O(t^k)$. The product along the cycle is $\lambda^k$. Hence
$$
          P_n(c)=U_n(c)+O(1)=\lambda^{-k}+O(1)
                  \quad(c\to b).                                  \tag{2}
$$
The proof uses only finite iteration near a superattracting cycle.

## 2. An unweighted cycle sum

For generic $c$, write $\mathcal C$ for a finite dynamical cycle, $d_\mathcal C$ for its period and $\lambda_\mathcal C$ for its multiplier. Then
$$
 P_n(c)=\sum_{\mathcal C:\ d_\mathcal C\mid n}
                   \lambda_\mathcal C^{-n/d_\mathcal C}.             \tag{3}
$$
Indeed the right side belongs to $\mathbb Q(c)$ by Galois invariance, counting each cycle once. On a bounded set of parameters all periodic points remain bounded. For fixed $n$ the only possible poles arise from a cycle through zero, including at collision parameters since a multiplier can only tend to zero if one orbit point tends to zero. At a center of period $d\mid n$ the continuation of the critical cycle gives the entire principal part by (2), since the points of that cycle are simple zeros of $f_c^n(z)-z$ at the center. As $|c|\to\infty$ all points of bounded orbit have modulus comparable to $\sqrt{|c|}$ by the escape test applied also to their images. Thus both sides vanish at infinity.

Equivalently, letting $S^{[h]}$ be the transfer determinants of [OrbitOrders (1)](OrbitOrders.md), $S^{[1]}=1$ and $\varphi$ Euler's totient function, we have
$$
 P_n(c)=\sum_{h\mid n}\frac{\varphi(h)}{h}
     [y^{n/h}]\log\frac{S^{[h+1]}(y,c)}{S^{[h]}(y,c)} .
$$
For a cycle of period $d$ with $kd=n$, the coefficient difference uses its reciprocal multiplier to power $k$ and the total weight is $\sum_{h\mid k}\varphi(h)/k=1$.

## 3. The positive formula

Write $dm=dA/\pi$, $a=m(M)$ and $g_b(\lambda)=b+\sum_{k\ge1}u_{b,k}\lambda^k$ for the inverse multiplier on the component centered at $b$. Change variables in the residue of (2) to get $\operatorname{Res}_b P_n=k u_{b,k}$. Hence
$$
 \boxed{\displaystyle
   a=\sum_{n\ge1} E_n,\qquad
   E_n=\sum_{b\text{ a finite pole of }P_n}
          \frac{|\operatorname{Res}_b P_n|^2}
               {\operatorname{ord}^{\rm pole}_b P_n}.}               \tag{4}
$$
This uses the analytic disk area formula on each component and the [joint exceptional-area theorem](swarm/exceptional/ZeroExceptional.lean). Every term is $k|u_{b,k}|^2$ as in [CenterResidues (2)](CenterResidues.md). The gain is the ability to sum over **all** finite poles of the one rational function.

## 4. A positive test using rational functions

Let $W_n$ be the simple-pole part of $P_n$, so $P_n-W_n$ is the derivative of a proper rational function. It can be computed over $\mathbb Q$ without root isolation. Starting with a denominator $x_n^j$, $j\ge2$, subtract the derivative of $B/x_n^{j-1}$ with $B$ chosen modulo $x_n$ to cancel the top numerator. Concretely solve $-(j-1)x_n'B\equiv\text{numerator}\pmod{x_n}$ by the Euclidean algorithm. Repeat to $j=1$. Every pole of $W_n$ is simple and its residue equals the corresponding residue of $P_n$, with removable zeros allowed.

Write $dm=dA/\pi$. The $n$-th summand of (4) is
$$
 \boxed{\displaystyle
 E_n=\lim_{T\to+\infty}\int_{|c|<3}
       |W_n(c)|^2\frac{T^2 |P_n(c)|^2}
                         {(T^2+|P_n(c)|^2)^2}\,dm(c).}             \tag{5}
$$
Indeed off small disks of poles the integrand tends uniformly to zero. At a pole of order $k$ take a local coordinate $u$ in which $P_n=u^{-k}$. Then $W_n\,dc=(r/u+O(1))du$, $r=\operatorname{Res}_bP_n$. The error in the squared differential is $O(1/|u|+1)$, integrable, and the damping factor is bounded by $1/4$. The main integral in a disk $|u|<\delta$ equals
$$
 2|r|^2\int_0^\delta \frac{T^2 t^{2k}}{(1+T^2 t^{2k})^2}\frac{dt}{t}
                \longrightarrow |r|^2/k .
$$
This proves (5) at each fixed $n$. Equivalently, using the same coordinate at large regular values $w$,
$$
 E_n=\lim_{|w|\to\infty}\sum_{P_n(c)=w}
                     \left|\frac{w W_n(c)}{P_n'(c)}\right|^2.
$$
Each of the $k$ sheets at the pole has limit $-r/k$ before squaring. The limits are fixed-$n$ and no uniform interchange with the infinite sum is needed for (4).

At this point the analogous holomorphic trace would use $r^2$ instead of $|r|^2$. It already has the wrong sign on the actual third level. The period-one chart has $u_{0,3}=0$. On the roots $b$ of $C_3=c^3+2c^2+c+1$,
$$
 \operatorname{Res}_b P_3=u_{b,1}
     =\frac{1}{8b x_2(b)x_3'(b)}
     =-\frac{11b^2+26b+10}{184}.
$$
Indeed $8c x_2 x_3'\equiv8(5c^2+3c+3)\pmod{C_3}$ and the displayed polynomial is its modular inverse. The first four power sums of $C_3$ are $-2,2,-5,10$. They give
$$
             \sum_{b:C_3(b)=0}u_{b,1}^2=-13/736<0,\qquad E_3>0.
$$
Thus residue calculus without the conjugated factor, or holomorphic trace subtraction of the large target fibers, would discard an essential part even after all unwanted poles have been canceled.

[Exact tests](check_selector.py) compare the modular numerator with the periodic points of the actual map and check the third-level sign. An independent evaluation of the positive sum in (4) remains open.
