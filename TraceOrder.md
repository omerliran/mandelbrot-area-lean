# How much of the recursion does the reflected trace retain?

1 January 2027. Informal proof. Let $P=P_n$, $Q=P_{n+1}=P^2+c$, $N=2^{n+1}=2d$ and $n\ge1$. Use the two involutions $T,J$ in [MarkReflection](MarkReflection.md). There we obtained the normalized area from $-4r^2\operatorname{Tr}(TJ)$ with $\log r=o(N)$ and $r\to\infty$.

Here we construct the rational linear differential equation for that trace over a variable target. Its least homogeneous order is **exactly** $\binom{N}{2}$. A second calculation identifies the analytic limit of the trace after passing to the sheet at infinity. This tests what an attempt to evaluate the area by following the trace would have to recover.

## 1. The quadratic recurrence on the fiber

Write $Q(x_i)=r$, $b_i=P(x_i)$, $v_i=1/Q'(x_i)$, and $x_{i^*}=\bar x_i$. The notation $P[x,y]$ denotes the polynomial divided difference. In the algebra $\mathbb C[c]/(Q-r)$ the basis
$$
       1,c,\ldots,c^{d-1},\quad P,Pc,\ldots,Pc^{d-1}
$$
splits $T$ as $+I,-I$. Indeed $c=r-b^2$ at a mark, so all the representing polynomials in $b$ have degree below $N$ and have the prescribed parity. Equivalently on the degree below $N$ representatives,
$$
                 T f=f-2P\,\operatorname{quo}_P(f),
$$
where $\operatorname{quo}$ is ordinary polynomial division. This formula is independent of the target. Iterating division gives the basis
$$
            e_k(c)=\prod_{j=0}^n P_j(c)^{\epsilon_j(k)},
            \quad 0\le k<N,
$$
where $\epsilon_j$ are the binary digits. Its leading degrees are precisely $k$. Let $T_j$ change the sign on the $j$th bit, so $T=T_n$. The commuting projections can be tested simultaneously using a diagonal operator $D(\lambda)$ in this basis with entries $\prod_j\lambda_j^{\epsilon_j(k)}$. The exact trace is
$$
 \operatorname{Tr}(D(\lambda)J)=
 \sum_i v_i\sum_{m=0}^{n+1}
              \prod_{j=m}^n(P_j(x_i)+\lambda_j P_j(x_{i^*})).         \tag{1}
$$
The proof uses the telescoping identity for divided differences
$$
 Q[x,y]=\sum_{m=0}^{n+1}\prod_{j=m}^n(P_j(x)+P_j(y)).
$$
The Lagrange cardinal polynomial for $x_i$ is $v_i Q[x,x_i]$. Acting by $D(\lambda)$ and evaluating it at $x_{i^*}$ gives the indicated summand. At all $\lambda_j=1$ this is two. Changing just the last bit to $-1$ gives the original trace. In particular the lower-bit operators are available, and their traces require additional mixed evaluations. In §3 we quantify the dimension needed to transport just the original one.

## 2. Exact edge formula and monodromy

Now vary the target $t$ analytically from a real point $r>2$, keeping the permutation $J$ fixed on the continued labels. Denote the trace germ by $F_J$. It is important here that continuation of $x_{i^*}$ is a holomorphic branch, with conjugation true on the original real ray only. Let $E(J)$ be the $d-1$ transpositions of $J$, leaving two fixed vertices, and write $v_i=x_i'(t)$. Set
$$
 W_{ij}=\frac{b_j-b_i}{b_i+b_j}(v_i-v_j)
       =(x_i-x_j)P[x_i,x_j]^2(v_i-v_j),\qquad i\ne j.
$$
The second equality uses the true quadratic step twice. Subtract the diagonal contribution $v_i$ at each vertex in the trace. Its total vanishes. Grouping by transposition then gives
$$
                          F_J=\sum_{\{i,j\}\in E(J)}W_{ij}.           \tag{2}
$$
Summing over a row and then over vertices gives
$$
                \sum_{j\ne i}W_{ij}=2+(N-2)v_i,\qquad
                \sum_{i<j} W_{ij}=N.                               \tag{3}
$$
Indeed $2b_i\sum_j (b_i+b_j)^{-1}=2-Q'(x_i)$ by $-L'(-b_i)/L(-b_i)$, and $2b_i\sum_j v_j/(b_i+b_j)=1$ by $T\mathbf1=\mathbf1$. Use $\sum v_j=0$ and expand (2)'s summands as $(1-2b_i/(b_i+b_j))(v_i-v_j)$, including the zero diagonal.

**Rigidity of linear identities.** Over the rational function field $\mathbb C(t)$ all $\binom N2$ functions $W_{ij}$ are linearly independent. More precisely
$$
        \sum_{i<j}c_{ij}(t)W_{ij}\in\mathbb C(t)
           \quad\Longleftrightarrow\quad c_{ij}(t)
                   \text{ is the same for every edge}.             \tag{4}
$$
Here the $c_{ij}$ are rational functions. We use full geometric monodromy $S_N$ for the actual $Q$, proved in [Spirals §1](Spirals.md#1-the-branch-permutations-and-one-distinguished-branch). First at least one four-point difference of $W$ does not vanish. Otherwise $W_{ij}=h_i+h_j$ by the elementary four-point criterion, and (3) forces
$$
                     W_{ij}=v_i+v_j+2/(N-1).
$$
But expanding its definition gives $W_{ij}=v_i+v_j-2(b_i v_i+b_j v_j)/(b_i+b_j)$. Thus $b_i(v_i+1/(N-1))+b_j(v_j+1/(N-1))=0$ for all distinct vertices. This forces each individual term to be zero, contradicting $\sum_i v_i=0$.

Apply an arbitrary permutation to the relation in (4) and take its mixed difference under two disjoint transpositions. The right side disappears and the left side becomes
$$
       (c_{ik}+c_{jl}-c_{il}-c_{jk})
       (W_{\sigma i,\sigma k}+W_{\sigma j,\sigma l}
               -W_{\sigma i,\sigma l}-W_{\sigma j,\sigma k}).
$$
The second factor can be chosen nonzero, so the array $c$ has all four-point differences zero. Such an array has $c_{ij}=a_i+a_j$, as one sees by taking $a_i=(c_{ij}+c_{ik}-c_{jk})/2$ with any two other indices. The rational expression would then be $\sum_i a_i(2+(N-2)v_i)$ by (3). Invariance under exchanging any two indices shows that all $a_i$ agree, since $v_i\ne v_j$ as germs by the distinct leading coefficients at infinity. This proves (4). For a homogeneous zero relation the common coefficient must vanish by (3).

In particular the degree of the distinguished trace over $\mathbb C(t)$ and its mean over all algebraic branches are
$$
        [\mathbb C(t,F_J):\mathbb C(t)]
            =\frac{N!}{2!\,2^{d-1}(d-1)!},\qquad
                   \operatorname{mean}(F_J)=\frac{N-2}{N-1}.         \tag{5}
$$
Each partial matching of this type occurs and distinct ones give distinct branches by (4). Each edge occurs with probability $(d-1)/\binom N2$, giving the mean. The mean stays near one while the particular real-ray trace tends to zero.

## 3. Minimal linear differential order and a finite recursion

The homogeneous scalar linear differential equation of least order over $\mathbb C(t)$ for $F_J$ has order exactly $\binom N2$. Indeed the functions in its orbit span all the $W_{ij}$ over the constants. To see this, exchange an endpoint of a matched edge with a fixed vertex of a matching. The difference of the two matchings is a difference of any two desired edges sharing a vertex. Such differences span the zero-total subspace by connectivity of the edge graph. A single matching gives the remaining dimension. By (4) the corresponding functions are linearly independent. Hence continuation of a rational linear differential equation for $F_J$ forces its solution space to have dimension at least $\binom N2$.

For the upper bound and an explicit way to compute the system, work over $\mathbb Q(t)$ in
$$
 \mathcal A=\mathbb Q(t)[x,y]/(Q(x)-t,Q(y)-t).
$$
Start with
$$
 W=(x-y)P[x,y]^2\left(Q'(x)^{-1}-Q'(y)^{-1}\right)
$$
and iterate
$$
           \nabla=\partial_t+Q'(x)^{-1}\partial_x+
                              Q'(y)^{-1}\partial_y .
$$
The inverses exist by separability, and the derivation respects both relations. Each iterate is symmetric and vanishes on the diagonal. This subspace has dimension $\binom N2$ by evaluation in a splitting field. The first dependence among $W,\nabla W,\ldots$ therefore gives a rational scalar equation of at most this order, valid for each $W_{ij}$ and hence for the sum. All polynomials used here can be formed from the true recursion, including the telescoping expansion of $P[x,y]$ in §1. This proves equality of orders. In particular a closed linear system of rational target functions recovering this trace through a rational linear output would need at least this many coordinates. This is a statement about the finite algebraic family, independent of the possible simplicity of one limiting coefficient.

If one permits a rational inhomogeneous term, the minimal order is $\binom N2-1$. Differences of branches solve the resulting homogeneous equation and span the full zero-total subspace by the same exchange argument. For the upper bound, quotient the symmetric diagonal-zero subspace by the line of the off-diagonal indicator, which is preserved by $\nabla$ because this element is idempotent. A dependence modulo that line gives the desired rational inhomogeneous equation after summing over the $d-1$ selected edges.

## 4. Which coefficient the coupled involutions transport

Write $\omega_j=e^{2\pi i j/N}$ and $X_N(w)=\sum_{m\ge-1}\beta_{N,m}w^{-m}$ for the exterior inverse of $Q^{1/N}$ normalized at infinity. Thus $\beta_{N,-1}=1$. Put $t=z^{-N}$, $x_j=X_N(\omega_j/z)$ and use the original conjugation pairing $j\mapsto-j$ on this sheet. Define
$$
                  Z_N(z)=-4z^{2-2N}F_J(z^{-N}).
$$
For the inverse exterior map $\Psi(w)=w+\beta_0+\sum_{m\ge1}\beta_m w^{-m}$ of $M$, one has the exact Taylor agreement
$$
       Z_N(z)=1-\sum_{1\le m\le N/2-2}
                       m\beta_m^2 z^{2m+2}+O(z^N),\qquad z\to0.       \tag{6}
$$
Moreover on compact subsets of the unit disk,
$$
              Z_N(z)\longrightarrow
                  1-\sum_{m\ge1}m\beta_m^2 z^{2m+2}.                \tag{7}
$$
This is the usual area series with real Laurent coefficients, including its normalization at $z=1$.

For (6), $b_j=(-1)^j z^{-d}\sqrt{1-z^N x_j}$ near zero, and the two paired labels have matching parity. Therefore
$$
       \frac{2b_j}{b_j+b_{-j}}
          =1+\frac{x_{-j}-x_j}{4t}+O(z^{2N-2}).
$$
Using $\sum v_j=\sum x_j v_j=0$ and $v_j=O(z^{N-1})$ at fixed $N$ gives
$$
 \begin{aligned}
 Z_N(z)&=z^2 t\sum_j v_j x_{-j}+O(z^{N-1})\\
       &=\sum_{\substack{m,l\ge-1\\m\equiv l\bmod N}}
             (-m)\beta_{N,m}\beta_{N,l}\,z^{m+l+2}+O(z^{N-1}).
 \end{aligned}                                                     \tag{8}
$$
Here $tv_j=-(z/N)\partial_z x_j$ on the lifted sheet. The first off-diagonal power has degree at least $N$. Also $Z_N$ is even, since $z\mapsto-z$ translates the labels by $N/2$ commuting with their reflection. This improves the error to $O(z^N)$. The usual exterior estimate $Q(\Psi(w))=w^N+O(1)$ at infinity implies $X_N(w)-\Psi(w)=O(w^{1-N})$ for fixed $N$, by dividing the difference of the two values of $Q$ by the divided difference with leading term $Nw^{N-1}$. Thus all coefficients needed below degree $N$ agree with those of $\Psi$.

For (7), fix any $0<\rho<1$ and use $|z|=\rho$. The exterior convergence of $X_N$ and its derivative on compact annuli gives $|x_j|\le C_\rho$, $|tv_j|\le C_\rho/N$, uniformly. The first line of (8) has error $O_\rho(\rho^N)$ there by the same expansion. The remaining term is the ordinary circular Riemann sum of the product of the derivative and the opposite-angle value. It converges uniformly on this $z$-circle by the compact exterior convergence, giving (7) by Fourier orthogonality. Equivalently one can use the uniformly bounded boundary values, the Taylor agreement and Cauchy estimates. For all sufficiently large $N$ this lift is holomorphic through the disk in question. No collisions occur for $|t|>2$ and the singularity at zero was removed in (8).

Thus the normalized trace recovers the original series of squared coefficients inside the disk. Its values for targets with $\log r=o(N)$ probe the endpoint of that series. The increasing finite differential orders put no arithmetic restriction on the endpoint.
