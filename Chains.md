# Two coupled chains for the entire shifted root sum

Informal argument for review, 28 December 2026. Write $f_c(x)=x^2+c$, $z_j(c)=f_c^j(0)$, $P_m=z_{m+1}$ and $a=|M|/\pi$. Put $n=m+1\ge3$, $N=2^n$ and $D=N/2$. We construct a nearest-neighbor operator $L_s$ with two channels, purely imaginary diagonal entries in $\{0,2i,-2i\}$, and the same real hopping coefficient $\sqrt2$ at every interior edge. Only a two-by-two boundary condition depends on $s\ge0$. With
$$
 t=E^2/2,\qquad p(E)=-2+3t-t^2,
$$
the full characteristic polynomial is
$$
 \boxed{\det(E I_{2N}-L_s)=4^D\big(P_m(p(E))-2\cosh s\big).}              \tag{1}
$$
In particular taking the fixed polynomial $p$ of the operator gives four copies of each root in the [real shifted comparison](RotatedRoot.md#2-a-uniform-comparison), including multiplicities. The area is obtained from a difference of **sums of squared eigenvalue moduli**. We compute the corresponding squared Frobenius norms explicitly in a balanced basis. Their difference tends to zero. The unknown is exactly the change in the squared strictly upper triangular part of a unitary Schur decomposition. There is no closed-form evaluation of this change here.

[Exact arithmetic tests](check_chains.py) check the transfer identities, characteristic polynomials and norm expansions. The proof below works for every $n$.

## 1. A word encoding the critical orbit

Use a nonzero complex indeterminate $u$ and set
$$
 U=\operatorname{diag}(u,u^{-1}),\quad E=u+u^{-1},\quad
 d=u-u^{-1},\quad \lambda=-d^2=4-2t,\quad c=\lambda/2-\lambda^2/4=p(E).
$$
With $R$ the standard rotation, form
$$
 H_0=R(\pi/4),\qquad H_{j+1}=H_j U H_j^{-1},\qquad X=H_1.
$$
For $\#$ denoting $u\mapsto 1/u$, write
$$
 H_j=\begin{pmatrix} A_j&B_j\\-B_j^\#&A_j^\#\end{pmatrix},\qquad
 x_j=B_j B_j^\# .
$$
This form and determinant one are preserved by multiplication and inversion. Multiplying gives $A_{j+1}=u-dx_j$, $B_{j+1}=-d A_j B_j$, so
$$
 x_0=1/2,\qquad x_{j+1}=\lambda x_j(1-x_j),\qquad
 z_j(c)=\lambda(1/2-x_j).
$$
Consequently for $\epsilon=\pm1$,
$$
   \operatorname{tr}(H_n U^\epsilon)=t-\epsilon z_{n-1}(c).
$$
In particular the product of the two traces after subtracting $3/2$ from each is $1/4-z_n(c)$.

For $1\le j<N$, let $s_j$ be $1$ or $-1$ according as the odd part of $j$ is $1$ or $3$ modulo four. Set $s_N=\epsilon$ and extend the resulting string cyclically. Then
$$
       H_n U^\epsilon=X^{s_1} U^{s_2} X^{s_3} \cdots X^{s_{N-1}} U^{s_N}.
$$
Indeed $H_n=H_{n-1} U H_{n-1}^{-1}$, $s_{N/2}=1$ and $s_{N/2+j}=-s_{N/2-j}$ for $0<j<N/2$. The latter follows on removing their common power of two, where the two odd quotients have sum divisible by four.

Define two cyclic lists of signs and potentials from the two choices of $\epsilon$,
$$
 b_j=(-1)^{j+1}s_js_{j+1},\qquad v_j=b_{j-1}-b_j.
$$
We have $b_{2k-1}=b_{2k}=(-1)^{k-1}s_k$ for $1\le k<N/2$, and the final pair is $-\epsilon,-\epsilon$. Hence $\sum b_j=-2(1+\epsilon)$. Indeed the odd $k$ in the first range contribute zero, while the even $k$ contribute $-\sum_{r=1}^{N/4-1}s_r=-1$ by successively removing the odd indices.

**Use the cut** $N-1,N,1,2,\ldots,N-2$ for both lists $v$. Call the reordered lists $v_j^+$ and $v_j^-$, numbering from one again. Since $b_{N-2}=-1$, $b_1=1$, the initial triples are
$$
             (0,0,-2),\qquad (-2,0,0),
$$
respectively. All later entries coincide.

## 2. The traces of two transfers

Use
$$
 T_y=\begin{pmatrix}y&-1\\1&0\end{pmatrix},\qquad
 C_r=\begin{pmatrix}1&r\\0&1\end{pmatrix},\qquad y=E/\sqrt2.
$$
Let $M_\epsilon$ be the product of $T_{y-i v_j^\epsilon/\sqrt2}$ along the cut list, the first factor acting first. Then
$$
 \operatorname{tr}M_\epsilon=z_{n-1}-\epsilon t,\qquad
 \operatorname{tr}(M_+M_-^{-1})=2-2t.                                  \tag{2}
$$

Write each letter as $R(\theta_j) U R(-\theta_j)$. At odd positions take $\theta_j=s_j\pi/4$. At even positions use $0,\pi/2$ for the two signs $+,-$ respectively. Since $\theta_{j+1}-\theta_j\equiv-b_j\pi/4\bmod\pi$, in the cyclic trace the discrepancy in the rotation angles gives the scalar $(-1)^{\sum b_j/4}=-\epsilon$. Thus the product of $U R(-b_j\pi/4)$ has trace $z_{n-1}-\epsilon t$.

The pair $U R(-b\pi/4)$ for $b=1,-1$ each has trace $y$, with the trace of the first times the inverse of the second equal to zero. The same is true of
$$
                C_{ib/\sqrt2}\, T_y\, C_{-ib/\sqrt2}.
$$
These three traces determine the trace of every positive word in two determinant-one matrices. The product trace is determined by Cayley–Hamilton. A cyclically adjacent repetition reduces the length by the same identity. Longer words with no cyclic repetition are powers of the product. Replacing both letters by the shear conjugates and using $C_r T_y=T_{y+r}$ gives exactly the stated potentials. Reversal preserves the trace since $T_w^\mathsf{T}=\operatorname{diag}(1,-1)\,T_w\,\operatorname{diag}(1,-1)$.

For the second assertion of (2), the common tail cancels in the trace. Put $T=T_y$, $S=T_{y+i\sqrt2}$. The initial blocks are $ST^2$ and $T^2S$. Their relative trace is $2+(i\sqrt2)^2y^2=2-2t$. The cut matters for this assertion.

## 3. A constant coupling of the channels

Set
$$
 \ell=-e^s,\quad h=\frac{\ell-1+\sqrt{1+\ell^2}}2,\quad
 b=\sqrt{-\ell-h^2},\qquad Z=\begin{pmatrix}h&b\\b&-h\end{pmatrix}.
$$
Here $-1/2<h<0$, $2h(h+1)=\ell(2h+1)$ and $Z=e^{s/2}O$ for an orthogonal reflection $O$. On vectors $\psi_j\in\mathbb C^2$ put
$$
 (L_s\psi)_j=\sqrt2(\psi_{j-1}+\psi_{j+1})+
       i\operatorname{diag}(v_j^+,v_j^-)\psi_j,\qquad
 \psi_{N+1}=Z\psi_1,\qquad \psi_0=Z^{-1}\psi_N.
$$
Writing $A=M_+$, $B=M_-$, the transfer equations match these boundary conditions precisely when
$$
 \begin{aligned}
 0&=\det\begin{pmatrix}A-hI&-bI\\-bI&B+hI\end{pmatrix}\\
  &=\det\big(AB+h(A-B)+\ell I\big)\\
  &=1+\ell^2+\ell(z_{n-1}^2-t^2-2+2t)+2t[h^2+(1-\ell)h]\\
  &=\ell\big(z_n(c)+\ell+1/\ell\big).
 \end{aligned}
$$
For the middle expansion use $\det(A-B)=2t$ and $\operatorname{tr}(AB)=\operatorname{tr}(A)\operatorname{tr}(B)-\operatorname{tr}(AB^{-1})$. The last line uses $p(E)=-2+3t-t^2$.

The monic polynomial on the right of (1) has degree $4D=2N$ and simple roots except when $2\cosh s$ belongs to the finite set of critical values of $P_m\circ p$. The equivalence of zero sets proves (1) at all other $s$. Continuity of coefficients extends it to every $s\ge0$.

## 4. The area and the triangular part

Balance the boundary condition by substituting $\psi_j=e^{j\eta}\varphi_j$, $\eta=s/(2N)$. Denote the similar matrix by $\widehat L_s$. Its wrap uses $O$ in both directions and its right and left hopping coefficients are $\sqrt2 e^{\pm\eta}$. Write
$$
 B_s=p(\widehat L_s),\qquad
 \mathcal D_s=\|B_s\|_F^2-\sum_{\xi\in\operatorname{eig}(B_s)}|\xi|^2 .
$$
A unitary triangularization shows that $\mathcal D_s$ is the squared Frobenius norm of the strictly upper triangular part, independent of the order of the eigenvalues. By (1),
$$
 \sum_{\xi\in\operatorname{eig}(B_s)}|\xi|^2=4J(P_m-2\cosh s),
 \qquad J(Q)=\sum_{Q(c)=0}|c|^2
$$
with multiplicities, since each parameter root has four preimages counted with multiplicity. For $N\ge16$ we obtain
$$
 \begin{aligned}
 \frac{\|B_s\|_F^2}{2N}&=F(\eta),\\
 F(\eta)&=\tfrac32+2\cosh(2\eta)+2\cosh(4\eta)+3\cosh(6\eta)+2\cosh(8\eta).
 \end{aligned}                                                        \tag{3}
$$
Take $s_{\rm lo}=\operatorname{arcosh}(D^2/2)$ and $s_{\rm hi}=\operatorname{arcosh}(D^2)$. Since $F$ is even with $F''(0)=276$ and the shifts differ by a bounded amount,
$
 \|B_{s_{\rm hi}}\|_F^2-\|B_{s_{\rm lo}}\|_F^2
   =\frac{69}{N}(s_{\rm hi}^2-s_{\rm lo}^2)
     + O((\log N)^4/N^3)=O((\log N)/N).
$ Thus [the root limit](RotatedRoot.md#2-a-uniform-comparison) gives
$$
 \boxed{\displaystyle a=\lim_{n\to\infty}
               \frac{\mathcal D_{s_{\rm lo}}-\mathcal D_{s_{\rm hi}}}{8\log 2}.}       \tag{4}
$$
The basis choice is significant. Without balancing, individual boundary entries grow with the target.

## 5. Computing (3)

Every entry of $B_s$ is a sum of paths of length at most four. In the squared norm, two such paths with the same endpoints give a closed walk of length at most eight. It has zero winding, with lifted span at most four. In any such interval only one copy of the initial triple can carry unequal channel potentials. Conjugate the two-dimensional basis separately in each lifted cell to remove the orthogonal wrap, fixing the basis on the cell carrying the unequal potentials. All other potentials there are scalar. This leaves the trace over the two channels unchanged. Thus we can use two scalar periodic chains with no wrap rotation. For net displacement $q$ the amplitude acquires exactly $e^{q\eta}$, and at zero bias opposite displacements give equal total squared norms by transpose symmetry.

For either scalar chain, use the original cyclic indexing before the cut. Put $d_k=b_{2k-1}=b_{2k}$ and $r_k=(d_{k-1}-d_k)/2$, so $v_{2k}=0$, $v_{2k-1}=2r_k$. Denote cyclic averages over $k$ by brackets. Then
$$
 \langle d_kd_{k+1}\rangle=0,\quad \langle d_kd_{k+2}\rangle=-1/2,\quad
 \langle r_k^2\rangle=1/2,\quad
 \langle (r_k+r_{k+1})^2\rangle=3/4 .
$$
Indeed the odd subsequence of $d$ alternates, so the two neighbors of every even site cancel. The even subsequence is $-s_1,-s_2,\ldots,-s_{N/4-1},-\epsilon$ and its own odd subsequence alternates cyclically for $N\ge16$. Thus its nearest-neighbor average also vanishes. Since adjacent nonzero $r$ have opposite signs, $\langle r_k^2 r_{k+1}^2\rangle=1/8$.

For clarity, write $r=r_k$, $r'=r_{k+1}$. The squared moduli of the entries at zero bias in row $j$ and column $j+q$ are
$$
\begin{array}{c|cc|c}
q & j=2k-1 & j=2k &\text{mean}\\ \hline
0&4(1-r^2)^2&4(1-r^2-(r')^2)^2&3/2\\
1&2(r')^2&2r^2&1\\
2&1&1&1\\
3&2(r+r')^2&2(r'+r_{k+2})^2&3/2\\
4&1&1&1
\end{array}
$$
These follow by squaring the three diagonals $4-v_j^2$, $i\sqrt2(v_j+v_{j+1})$, $2$ of the symmetric matrix $L^2$ at displacements $0,1,2$ and using $p(L)=-2I+3L^2/2-L^4/4$. In particular the odd entry at displacement two before squaring its modulus is $-1+2(r^2+(r')^2+rr')$, always $\pm1$. Multiplying the means by $e^{2q\eta}$ and including negative $q$ proves (3).

The full spectral sum in (4) still involves the pairing of each root with its complex conjugate. The short paths in (3) do not evaluate that pairing.
