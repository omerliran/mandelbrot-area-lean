# Exact product relations on the last quadratic step

1 January 2027. Informal proof. The [single unit phase](UnitPhase.md) gives a way of encoding the area. We test whether exact cancellations of these units already determine it. In the variable target problem we can classify **all** products with rational-function values. Then two control examples with the same identities give different limiting phases.

Use $P_0(c)=c,\ P_{n+1}=P_n^2+c$ and
$$
            P=P_n,\quad Q=P_{n+1},\quad N=2^{n+1}=2d,\quad n\ge2.
$$
Take the $N$ inverse labels $x_i$ of $Q$ at a variable target $t$, ordered at infinity as in [PolarRoots](PolarRoots.md). Let $b_i=P(x_i)$, $u_{ij}=b_i+b_j$ for $i\ne j$. They satisfy
$$
            b_i^2=t-x_i,\qquad
            u_{ij}^{-1}=-P[x_i,x_j],
$$
with $P[x,y]=(P(x)-P(y))/(x-y)$ the polynomial divided difference. Thus the $u_{ij}$ and their inverses are integral over $\mathbb C[t]$.

## 1. Classifying rational monomials

For any integer exponents,
$$
 \boxed{\displaystyle
   \prod_{i<j}u_{ij}^{c_{ij}}\in\mathbb C(t)
       \quad\Longleftrightarrow\quad
           c_{ij}=a_i+a_j\quad\text{for some }a_i\in\mathbb Q.}       \tag{1}
$$
In every such case the product is one. This statement concerns algebraic germs over the variable $t$. It imposes no assumption on the Galois group at a particular integer target.

First, the monic polynomial $L(B)=P(t-B^2)-B$ with roots $b_i$ satisfies $L(-b_i)=2b_i$. Hence
$$
      \prod_{j\ne i}u_{ij}=1,\qquad \prod_{i<j}u_{ij}=1.             \tag{2}
$$
The second product has square one by the first. To determine the sign take $w=t^{1/N}$ large positive and $\omega_k=e^{2\pi i k/N}$. Then $x_i\sim \omega_i w$, $b_i\sim (-1)^i w^d$. Equal-parity pairs are asymptotic to $\pm 2w^d$. For even $i$ and odd $j$ we have $u_{ij}\sim(\omega_j-\omega_i)w^{1-d}/2$ by subtracting squares. For every even $i$ the product of $\omega_j-\omega_i$ over odd $j$ is two. Consequently the sign is $(-1)^{d(d-1)/2}=1$. The reverse implication of (1) follows, because the $a_i$ are either all integers or all half-integers with fractional part $1/2$.

Conversely suppose the product is rational. It is a unit integral over $\mathbb C[t]$ with integral inverse by the divided difference, so if rational it is constant. Apply every permutation by [full symmetric monodromy](Spirals.md#1-the-branch-permutations-and-one-distinguished-branch) and take the leading exponent in $w$ at infinity. Since the two possible exponents are $d$ and $1-d$, the sum of the $c_{ij}$ across a balanced cut must be the same for every balanced cut. Fix vertices $i,j$ on opposite sides and exchange them. It follows that for every $(d-1)$-subset of the remaining $N-2$ vertices, the sum of the $c_{ik}-c_{jk}$ on that subset equals its sum on the complement. Exchanging any two remaining vertices shows $c_{ik}-c_{jk}$ is independent of $k\notin\{i,j\}$. These four-point equalities imply $c_{ij}=a_i+a_j$, for example by taking $a_i=(c_{ij}+c_{ik}-c_{jk})/2$ with any two other vertices. This proves (1).

## 2. The degree of the phase

For odd $\ell$ let $U_\ell$ be the unordered matching product of $u_{j,2\ell-j}$ on even labels modulo $N$. Write $V_\ell=U_{-\ell}/U_\ell$, which equals $\overline{U_\ell}/U_\ell$ at the given positive target. The degrees of the two algebraic germs $U_\ell,V_\ell$ over $\mathbb C(t)$ are
$$
 \boxed{\quad
  \deg(U_\ell)=\frac{N!}{d!\,2^{d/2}(d/2)!},\qquad
  \deg(V_\ell)=\frac{N!}{d!\,d}.\quad}                              \tag{3}
$$
For the first, the difference between two equal products of $d/2$ disjoint edges would have exponent differences $a_i+a_j$ by (1). The total number of edges cancels, so $\sum a_i=0$. Each row sum is in $\{-1,0,1\}$ and equals $(N-2)a_i$. Hence $|a_i+a_j|\le2/(N-2)<1$, so the integral array vanishes. The stabilizer is exactly all permutations of the unused $d$ vertices and the usual symmetries of the matching. For the ratio, all row sums vanish, so equality requires preserving the signed edges exactly. The two matchings on $i\bmod d$ are the reflections $i\mapsto\pm\ell-i$. They give a single alternating cycle. Their composition is translation by $2\ell$, transitive within each parity as $\ell$ is odd, and either reflection exchanges parities. The symmetries preserving both edge colors have order $d$, since the rotations by two and half the reflections qualify. The unused vertices are again unrestricted. This gives (3) by orbit size.

Let $\tau$ be continuation around infinity by two positive target circuits, taking $x_j$ to $x_{j+2}$. Then $\tau U_\ell=U_{\ell+2}$, and $V_\ell=(\tau^{-\ell} U_\ell)/U_\ell$. Its cyclic norm is identically one by telescoping. In the product over all odd $\ell\bmod d$, all the $U_\ell$ together give the resultant between the two classes of even $b$ labels modulo four with the second class negated. The pairs of reflection products with opposite indices are conjugate at the real target. That resultant is positive real and the total argument cancels, consistent with (1).


## 3. Two controls with the same unit relations and monodromy

Take $h=0,1$ and replace $P,Q$ by
$$
             P_h(c)=(c^2-h)^{d/2},\qquad
             Q_h(c)=(c^2-h)^d+c .
$$
These have the same last quadratic step, degree, integrality, pair units, row identities, [matrix involution](MarkReflection.md) and full geometric monodromy. Indeed a block of size $e\ge2$ as in [Spirals §1](Spirals.md#1-the-branch-permutations-and-one-distinguished-branch) forces its monic right factor up to a constant to be $(c^2-h)^{e/2}$ by comparing the high terms. This would leave $c$ as a polynomial in a factor of degree at least two, impossible. When $h=0$ the finite critical points are simple with distinct values by $Q_h=c^N+c$. When $h=1$ there is a simple real critical point $c<-1$ by strict monotonicity of $N |c|(c^2-1)^{d-1}$ there. The critical value at any critical point $c$ is $(1-1/N)c+1/(Nc)$. A distinct critical point with the same value must therefore be $1/((N-1)c)$, in $(-1,0)$ for this chosen point. But $Q_1'$ is positive there. This proves the requisite transposition.

For completeness the proof of [UnitPhase (1)](UnitPhase.md) carries over with the limiting set $K_h=\{|c^2-h|\le1\}$. All roots of $Q_h=0$ have $|c|\le2$ by growth outside that disk. Each can be joined to $K_h$ in the fixed sublevel $|Q_h|\le 4$ by shrinking $c^2-h$ radially to zero and continuously lifting the square root. On the path $|c^2-h|^d$ is at most two and $|c|\le2$. The set $K_h$ is connected and $|Q_h|\le 1+\sqrt2$ there. Consequently all exterior critical values are bounded by four by the connected-sublevel proof of PolarRoots. For every fixed $R_0>4$, the sublevel area tends to that of $K_h$ by pointwise convergence of indicators. The exterior inverses converge locally on $|z|>1$ to the normalized $\sqrt{z^2+h}$ by their defining equation and the leading term. In detail their growth is uniformly bounded by $2|z|$ by the escape comparison for $|c|>2$. On each compact annulus the relation $(X_N^2-h)^d=z^N-X_N$ then gives $|X_N^2-h|\to |z|^2$, and the possible limiting phase is one by normalization at infinity. The two Green mass identities in PolarRoots therefore again give tightness and the same sampling estimate. The positive target signs of the roots also persist for sufficiently large $r$ by the growth estimate. Thus at $t=r\to\infty$ with $r^2=o(N)$ and $\ell=8r^2+1$ for integer $r$, the same unit construction gives
$$
          V_\ell\to e^{i|K_h|}
          =\begin{cases}-1&h=0,\\ e^{2i}&h=1.\end{cases}
$$
The second area is two because the radial inequality is $r_c^2\le 2\cos(2\theta)$ on the positive sectors of the cosine.

These controls distinguish the limiting scalar from the algebra and symmetry of the final quadratic step. A further ingredient sensitive to the earlier critical iterates is needed.
