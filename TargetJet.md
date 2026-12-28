# The target derivative on every layer

Informal proof for review, December 28, 2026. Let $p$ be monic and centered of degree $D\ge2$. Use [AllPowers](AllPowers.md) with the polynomial $p-T$ in place of $p$, where $T$ is complex. In particular $H_k(t,T)$ uses the roots of $p-T$ repeated $k$ times and $H_0=1$. We compute the target Laplacian of $\log H_k$, beginning with the multiplication operator
$$
        M=p(Z/\sqrt t)-T,\qquad W=M^\dagger .
$$
Here $W$ divides by $M$ after orthogonal projection onto $J_1=\operatorname{ran} M$. It is bounded and Hilbert-Schmidt by [Directional](Directional.md) §3. For $k\ge1$ use maps between the successive $D$-dimensional layers
$$
     L_k=E_k M E_{k-1},\qquad V_k=E_{k-1} W E_k .
$$
Then $V_k=L_k^{-1}$. Indeed $M J_k\subset J_{k+1}$ on the domain and $W J_{k+1}\subset J_k$. Inserting the projections in $WM=I$ gives $V_k L_k=I$ on $E_{k-1}$. Write $C_k=k^2V_k^*V_k$ on $E_k$. Then
$$
 \boxed{\displaystyle
    \partial_T\partial_{\bar T}\log H_k(t,T)=\operatorname{Tr} C_k,\qquad
    \det C_k=c_k\,\frac{H_{k+1}H_{k-1}}{H_k^2},}                    \tag{1}
$$
where $\partial_T\partial_{\bar T}$ is a quarter of the real Laplacian and
$$
       c_k=k^{2D}t^{D^2}
            \prod_{l=0}^{D-1}\frac{((k-1)D+l)!}{(kD+l)!}.
$$
No assumption about simplicity or separation of roots is needed.

## 1. Multiplication and the monic remainder

Put $q=t^{D/2}M$, viewed as a monic polynomial in the unit oscillator variable $z$. Set $N=kD$. Take the degree $<N$ remainder modulo $q^k$ of an entire function $f$. Explicitly the remainder is
$$
   \oint_{|w|=R}
       \frac{q(w)^k-q(z)^k}{w-z}\frac{f(w)}{q(w)^k}\,\frac{dw}{2\pi i}
$$
for $R$ larger than all root moduli. This follows by Cauchy's formula inside the circle and gives a polynomial in $z$ for every input. Its coefficients are bounded linear functionals on the Gaussian space, holomorphic in $T$ locally in operator norm by evaluation on the fixed circle. Write their representing vectors as columns of $V$ and put $\Gamma=V^*V$. Thus $V^* f$ is the vector of coefficients, $V^* z^i=e_i$ for $0\le i<N$, and $P=V\Gamma^{-1}V^*$ projects onto $J_k^\perp$.

Let $b_N=\prod_{0\le l<N}l!$. Then
$$
          H_k=b_N\det\Gamma,\qquad
   \det\operatorname{Gram}(P1,Pz,\ldots,Pz^{N-1})=b_N/H_k .         \tag{2}
$$
Indeed, for simple roots of a general monic polynomial of degree $N$, multiply the remainder map by the Vandermonde matrix of the nodes. This gives the evaluation map with Gram entries $e^{z_i\bar z_j}$. With the nodes scaled by $\sqrt t$, the denominator $|\Delta(z)|^2$ includes exactly the powers of $t$ in AllPowers. Continuity via the contour formula proves the identity for $q^k$ as well. The second identity follows since the Gram matrix of the projected monomials is $\Gamma^{-1}$.

Replacing $z^{jD+l}$ by $q^j z^l$ for $0\le j<k$ and $0\le l<D$ preserves (2) by monicity. Project these polynomials onto $E_j$ instead. In increasing order of the layers the original matrix is block triangular, since $q^j z^l$ belongs to $J_j$. Thus with
$$
         G_j=\det\operatorname{Gram}(E_j q^j z^l:0\le l<D)
$$
we have $\prod_{j<k}G_j=b_{kD}/H_k$ for every $k$. Multiplication by $q$ followed by projection to the next layer takes the basis defining $G_{k-1}$ to the one defining $G_k$. Consequently
$$
  \det (L_k^* L_k)=t^{-D^2}G_k/G_{k-1}.
$$
Inverting and taking ratios proves the determinant in (1).

## 2. How the remainder space changes

Since $V$ is antiholomorphic in the target, differentiating the Gram determinant in (2) gives
$$
 \partial_T\partial_{\bar T}\log H_k
      =\operatorname{Tr}\!\left(\Gamma^{-1}(\partial_T V^*)
                           (I-P)(\partial_{\bar T} V)\right)
      =\|V\Gamma^{-1}(\partial_T V^*)(I-P)\|_{\rm HS}^2.
$$
Test the map on $h=M^k f\in J_k$, differentiating $V^* M^k f=0$ at fixed $f$. This is valid because $M^k f$ is polynomial in the target with values in the Gaussian space, using all the lower powers on its domain. The answer is
$$
           V\Gamma^{-1}(\partial_T V^*)h=k P M^{k-1} f=k V_k h.
$$
The last equality uses $Wh\in J_{k-1}$ and $WJ_{k+1}\subset J_k$. Both sides vanish on $J_k^\perp$ after inserting $I-P$. This proves (1).

## 3. Two products and a positive trace estimate

Set $d_k=\log(\det C_k/c_k)$. Then
$$
 \boxed{\displaystyle
       \sum_{k\ge1} d_k=-\log H_1,\qquad
       \sum_{k\ge1} k\,d_k=-\tfrac12 t^2|m_2|^2 .}                  \tag{3}
$$
Indeed these are ordinary second differences of $h_k=\log H_k$. Summation through $l$ gives $h_{l+1}-h_l-h_1$ and $l(h_{l+1}-h_l)-h_l$, respectively. Now use [AllPowers](AllPowers.md) §4. In particular both series are absolutely convergent by the expansion through order three. The first sum is also minus the sum of all logarithmic excesses in [Directional](Directional.md) (7).

There is an exact nonnegative remainder for the trace instead of the determinant. The layers span the space since divisibility by all powers implies vanishing identically. We have $W E_0=0$ and $W E_k$ maps into $J_{k-1}$ for $k\ge1$. Therefore
$$
 \begin{aligned}
 \sum_{k\ge1}\frac{D}{k^2}(\det C_k)^{1/D}
    &\le\sum_{k\ge1}\frac{\partial_T\partial_{\bar T}\log H_k}{k^2}\\
    &=\sum_{j\ge1}\frac1{\lambda_j}
           -\sum_{k\ge1}\|P_{J_k} W E_k\|_{\rm HS}^2
    \le \frac{t^D}{(D-1)(D-1)!}.                                  \tag{4}
 \end{aligned}
$$
Here $\lambda_j$ are the eigenvalues of $M^*M$. Use the arithmetic-geometric mean inequality, orthogonal decomposition of the Hilbert-Schmidt norm and the monomial bound from Directional followed by a telescoping factorial sum. For $p=z^D,T=0$ the final upper bound on the sum of traces is attained.

## 4. Leading order of the sum of traces

For fixed $p$ put
$$
  b_p(T)=\sum_{p(\rho)=T}|p'(\rho)|^{-2}
$$
at regular values. Then the following two functions converge both pointwise at every regular value and in local $L^1(dm(T))$, where $dm=dA/\pi$,
$$
 \boxed{\displaystyle
   \frac1{t\log t}\sum_{k\ge1}\frac{\operatorname{Tr} C_k}{k^2}
      \ \longrightarrow\ b_p(T),\qquad
   \frac{\|W\|_{\rm HS}^2}{t\log t}
      \ \longrightarrow\ b_p(T).}                                  \tag{5}
$$
Thus the nonnegative remainder in (4) contributes zero at this order. We give the pointwise estimate with remainder $O_{p,T}(1/\log t)$.

Fix a regular value. For $1\le k\le c t$ with $c>0$ sufficiently small, the translated orthonormal monomials at the different roots have exponentially small mutual overlaps through level $k+D$ by the disjoint disk estimate of [AllPowers](AllPowers.md) §5. In each group write the monomials as $u_{i,l}$ beginning at $l=0$. The vectors through $l<j$ span $J_j^\perp$. To obtain orthonormal frames for each $E_j$, first project the vectors at $l=j$ off the earlier vectors. Then correct their Gram matrix by its inverse square root. This changes the vectors by linear combinations of levels up to $j$ with exponentially small coefficient norm, since the full Gram matrix differs from the identity by an exponentially small error in operator norm.

On the translated vectors at $\sqrt t\,\rho_i$, multiplication by $M$ uses the finite expansion in $(z-\sqrt t\,\rho_i)/\sqrt t$. It raises the level by one to $D$ with uniformly bounded coefficients in this range. Its entry from level $k-1$ to level $k$ is $\sqrt{k/t}\,p'(\rho_i)$. Consequently in the corrected frames we have for some $\eta>0$, decreasing it as needed,
$$
   L_k=\sqrt{k/t}\operatorname{diag}(p'(\rho_i))+O(e^{-\eta t}),\qquad
   \operatorname{Tr} C_k/k^2=\frac{t}{k} b_p(T)+O(e^{-\eta t}).
$$
The inverse estimate uses only a polynomial factor in $t$. Summation through $\lfloor ct\rfloor$ gives the lower bound $t\log(t)b_p(T)+O_{p,T}(t)$.

For the upper bound, use the physical variable $z$ and the normalized Gaussian weight $t e^{-t|z|^2}dm(z)$. Let $b(z)$ denote the diagonal of the $J_1^\perp$ projection in normalized coherent vectors. Taking an orthonormal basis of $J_1$ and dividing by $p-T$ gives
$$
   \frac1t\|W\|_{\rm HS}^2=\int_{\mathbb C}\frac{1-b(z)}{|p(z)-T|^2}\,dm(z),
   \qquad 0\le1-b(z)\le1-e^{-t|z-\rho_i|^2}\quad\text{for every }i .   \tag{6}
$$
Indeed each coherent vector at a root lies in $J_1^\perp$. On disjoint fixed small disks about the roots use
$|p(z)-T|^{-2}=|p'(\rho_i)|^{-2}|z-\rho_i|^{-2}+O(|z-\rho_i|^{-1})$.
The radial integral of $(1-e^{-t r^2})/r^2$ is $\log t+O(1)$ on each disk with this measure. On the complement $|p-T|^{-2}$ is integrable. This proves the upper bound in (5).

For $T$ in any compact set and $t\ge2$, split (6) at a large fixed radius containing all roots in its interior and bound the outside integrand uniformly by $O(|z|^{-2D})$. Inside, partial fractions give
$$
 \frac{1-b(z)}{|p(z)-T|^2}
  \le D\sum_i |p'(\rho_i)|^{-2}
                 \frac{1-e^{-t|z-\rho_i|^2}}{|z-\rho_i|^2}.
$$
After integration and division by $\log t$ this gives a bound $C(1+b_p(T))$ away from the finitely many critical values. The function $b_p$ is locally integrable by change of variables through $p$. Dominated convergence proves (5).

For example, for $p=P_n$ after centering, integrate (5) over $|T|\le R$ at each fixed $n$, with any fixed $R>2$. The limit as $t\to\infty$ is $m\{|P_n|\le R\}$. Its limit as $n\to\infty$ is $m(M)$ by boundedness on $M$, escape off $M$ and a common bounded disk. This gives a sum with a finite leading coefficient at every degree. Evaluating the coefficients together in the growing-degree limit remains open.
