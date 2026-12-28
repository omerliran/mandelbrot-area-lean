# Counting identity rows after local determinant exchanges

Informal mathematics, 28 December 2026. This is a way to use [Gaussian sections](Sections.md) with **one** square submatrix. Only a local check is required. It also gives a test of possible closed forms by constructing explicit row sets and estimating their interpolation coefficients.

Use $P_0(z)=z$, $P_{n+1}=P_n^2+z$, $D=2^n$,
$t=(n+1)D$, $N=9t$, $R=2^{n^2}$, $h_i=i!/t^i$, $dm=dA/\pi$. Stack two matrices with $N$ columns
$$
 X=\begin{pmatrix} R I_N\\ A\end{pmatrix},
 \qquad A_{ij}=\sqrt{h_i/h_j}\,[z^{i-j}]P_n,
 \qquad 0\le i<N+D,\quad 0\le j<N.
$$
Choose any $N$ rows forming a nonsingular matrix $H$. Require that replacing a single selected row by any unselected row increases the absolute determinant by at most a factor $t^C$, for an arbitrary fixed $C\ge0$. That is, **each** such replacement gives an absolute determinant at most $t^C|\det H|$. There is always a choice, for instance a maximizer or a terminal selection after local improvements. Denote the selected identity indices by $S\subset\{0,\dots,N-1\}$.

For any such choices,
$$
 \boxed{\displaystyle
   \frac{\#\{j\in S:j<bt\}}{t}
          \ \longrightarrow\ m(M\cap\{z:|z|^2<b\})\qquad(0\le b\le9).
 }                                                                   \tag{1}
$$
Convergence is uniform in $b$. In particular $\#S/t\to |M|/\pi$. It suffices to take $b=4$. Here $S$ consists of indices of the **first** block of rows. There is no requirement that indices in $S$ be consecutive.

## 1. Compression of the graph projection

Order the selected rows first. Then
$$
        X H^{-1}=\begin{pmatrix}I\\U\end{pmatrix} ,\qquad |U_{ij}|\le t^C
$$
by Cramer's rule. The orthogonal projection $\Pi$ onto the columns of $X$ has selected block $(I+U^*U)^{-1}$. Its complementary projection has unselected block $(I+UU^*)^{-1}$. Each block dominates $\epsilon I$ with
$$
            \epsilon=\frac1{1+N(N+D)t^{2C}}.
$$
In the original ordering the block of $\Pi$ on the identity rows is
$$
                 B=R^2(R^2 I+A^*A)^{-1}.
$$
Thus $B[S,S]\ge\epsilon I$ and $B[S^c,S^c]\le(1-\epsilon)I$.

Consider a prefix $J=\{0,\ldots,m-1\}$, $m\le N$, and put $d_m=\#(J\cap S)$. By the dimension principle for eigenvalues,
$$
  \#\{\lambda(B[J,J])>1-\epsilon\}\le d_m\le
                         \#\{\lambda(B[J,J])\ge\epsilon\}.            \tag{2}
$$
Indeed the subspace spanned by the eigenvectors above $1-\epsilon$ intersects the unselected coordinate subspace only at zero. The selected coordinate subspace has zero intersection with the strict lower spectral subspace below $\epsilon$.

Put $A_m=A[:,J]$ with its zero rows after row $m+D-1$ deleted. The discrepancy between $B[J,J]$ and
$$
             B_m=R^2(R^2 I_m+A_m^*A_m)^{-1}
$$
has rank at most $D$. The upper right block of $A^*A$ across this cut has rank at most $D$ because columns on opposite sides can overlap only in rows $m,\dots,m+D-1$. The block inverse identity gives the same rank bound for the stated discrepancy. Consequently either counting function in (2) changes by at most $D$ on replacing the compression by $B_m$.

## 2. The prefix

In particular we have the finite test
$$
 \#\{\sigma_j(A_m)^2<R^2\epsilon/(1-\epsilon)\}-D
       \le d_m\le
 \#\{\sigma_j(A_m)^2\le R^2(1-\epsilon)/\epsilon\}+D .                  \tag{3}
$$
Both thresholds $s$ tend to infinity with $\log s=o(D)$ since $\log(1/\epsilon)=O(n)$. For $m=\lceil bt\rceil$ the argument of [Sections](Sections.md) §§1–2 now applies with $m$ in place of $N$. The ambient kernel $\rho_{m+D}/t$ tends off the circle $|z|^2=b$ to the indicator of the cutoff disk by Poisson concentration. The orbit factor tends to $\mathbf1_M$ with the same outer majorant. The trace error is at most $D/t$ after division by $t$, and the strict and weak singular-value counts have the same limit by the two regularizations there. Thus the lower and upper expressions in (3), divided by $t$, have the indicated common limit. The limit is $1$-Lipschitz as a function of $b$, by the area of a circular annulus. Monotonicity of the prefix counts and a finite mesh give the claimed uniformity.

The same proof works whenever $D=o(t)$, $N/t\to9$, $\log t=o(\log R)$, and $\log R=o(D)$, using $m=\min(N,\lceil bt\rceil)$. More generally it suffices that $\log(1/\epsilon)=o(\log R)$ in the argument, where the exchange factor entering $\epsilon$ can vary with $n$.

The local condition can be relaxed in another direction. Suppose $U$ is the sum of a matrix with entries bounded by $t^C$ and a matrix of rank $r=o(t)$, of arbitrary magnitude. In both projection blocks at most $r$ eigenvalues can fall below $\epsilon$, by restricting to the kernel of the exceptional matrix or its adjoint. Thus (2) holds with an extra $-r$ at the left and $+r$ at the right. The same conclusion (1) follows. This allows a small number of exceptional directions regardless of the exchange factors there.

One can also read (1) from the selected rows of the lower block. Let $T$ be their row indices in $A$. Since $\det A[T,S^c]\ne0$, a nonzero term of this determinant matches each $j\in S^c$ to one $i\in T$ with $1\le i-j\le D$. The number of elements of $T$ below any $m\le N$ therefore differs from $m-d_m$ by at most $D$. In particular the complementary density in the cutoff disk is recorded on these rows.

## 3. Rational local tests

The matrix $X$ is obtained from an integer one $X_0$ by multiplying each row by the square root of its $h_i$ in the corresponding block and column $j$ by $1/\sqrt{h_j}$. If $H_0$ is the selected integer submatrix, the **squared** exchange ratio for an unselected row $i$ and selected row $j$ is exactly
$$
           \frac{h_i}{h_j}\big((X_0)_i (H_0)^{-1} e_j\big)^2,          \tag{4}
$$
where $e_j$ uses the position in the selected list and $h_i,h_j$ use the row indices within the two original blocks. Thus the test with $C=1$ is rational. Starting with the identity block, repeat a single exchange with squared ratio greater than $t^2$ whenever available. This terminates after polynomially many exchanges in $N$. For example the coefficients of $P_n$ are bounded by $P_n(1)\le2^D$ from $P_{j+1}(1)\le2P_j(1)^2$. The nonzero entries of $A$ are at most $2^D 10^{D/2}$ since $N+D\le10t$. Hadamard's determinant bound therefore bounds the growth of the log absolute determinant over the initial $N\log R$ by $O(N(D+\log N))$, whereas each exchange increases it by at least $\log t$. All integer subdeterminants and weights in (4) have polynomial bit lengths by the same coefficient bound and factorial estimates.

The lower block is especially structured, with a single convolution followed by diagonal scaling. An explicit construction of admissible sets $S$ with a known limiting density would give an evaluation. The local improvement rule by itself supplies no such density.

## 4. Slow regularization with larger exchanges

For an absolute maximum of the determinant one can take **any** $R\to\infty$ with $\log R=o(D)$, keeping $t=(n+1)D$. It even suffices to check that exchanging exactly $k=\lceil N/\sqrt R\rceil$ rows cannot increase the absolute determinant. Indeed each $k$-row replacement ratio is the modulus of a $k$-by-$k$ minor of $U$ by expansion on the unchanged rows. Thus in descending order of singular values,
$$
 \sigma_k(U)^{2k}\le \|\textstyle\bigwedge^k U\|_{\rm HS}^2
       \le \binom{N}{k}\binom{N+D}{k},\qquad
 \sigma_k(U)\le\frac{e\sqrt{N(N+D)}}{k}\le C_0\sqrt R .
$$
All but at most $k-1=o(t)$ eigenvalues of each projection block are therefore at least $1/(1+C_0^2 R)$. Apply the rank allowance of §2, now with the two thresholds $R/C_0^2$ and $C_0^2 R^3$ in (3). This gives (1) for the full indicated range of $R$.
