# What the balancing vectors recover

Informal mathematics, 27 December 2026. We use the notation and elementary ingredients of [the matrix argument](Balance.md). Let $K$ be compact, connected, full and of capacity one. Write
$$
 K_r=K\cup\{0<G_K\le\log r\},\qquad
 a_r=m(K_r),\qquad B_r=\int_{\mathbb T}|\Psi(rw)|^2\,\frac{|dw|}{2\pi}
 \qquad (r\ge1).
$$
For $r=1$ take limiting boundary values. The Toeplitz matrix $T_n$ uses the exterior coefficients of $K$, so that $\det(zI-T_n)=F_{n+1}'(z)/(n+1)$. We use the **full** balancing minimum with $B_n=e_0 e_{n-1}^*$. Write
$$
 A=GT_n G^{-1},\quad U=e^sGB_nG^{-1}=\sqrt b\,u v^*,\qquad
              [A^*,A]=b(uu^*-vv^*).                                    \tag{1}
$$
The vectors $u,v$ are orthogonal unit vectors, $b=\|U\|_F^2$. Our main regime is
$$
  s=s_n,\qquad n^\eta\le s\le Cn,\qquad
        e^{s/n}\to r\ge1,\qquad \eta>0.                                \tag{2}
$$
For instance $s=\sqrt n$ gives $K$ itself. In this regime the two ends in (1) separate even for words in $A,A^*$. The commutators at each end recover **all** polynomial area integrals. We prove this using matrix inequalities that control passage from the single commutator to its polynomial tests. A priori (1) only controls a trace difference, and commutator traces in the full finite space always vanish.

## 1. Accuracy needed to pass to powers

Put $\rho=e^{s/n}$. Uniformly in (2) we have
$$
 \mathcal E_n(s)=nB_\rho+O(\log n),\qquad
        b=a_\rho+O\left(\sqrt{(\log n)/s}\right),\qquad
              \|A\|_{\rm op}=O(\sqrt{\log n}).                          \tag{3}
$$
For the first estimate the diagonal trial of ratio $\rho$ gives the upper bound $nB_\rho$. The lower bound comes from the spectral mean $\mathcal L_n(s)$ as before. In its logarithmic-potential formula replace $nG_K$ by $\max(nG_K,s)$ and $nB$ by $nB_\rho$. Indeed the potential of the pushforward of circle measure by $\Psi(\rho w)$ is $\max(G_K,\log\rho)$, by the exterior formula and continuity. On $K_\rho$ the new integrand is nonnegative. Outside, the leading-term estimate of [§3](Balance.md#3-the-spectral-lower-estimate) applies since $\rho^n=e^s$ and gives a loss at most $O(\log n)$ throughout a fixed bounding disk. We have used only $s\ge 2\log n$, $s=O(n)$ for this argument. For at least one phase the sum of squares of the strictly upper triangular entries in the Schur form of $A+e^{i\theta}U$ is therefore $O(\log n)$. The eigenvalues are uniformly bounded by the diagonal trial in operator norm.

As a function of $s$, $n B_\rho$ has derivative $2a_\rho$. Moreover
$$
 \frac d{ds}a_\rho=\frac2n\Big(\rho^2+\sum_{k\ge1} k^2|b_k|^2\rho^{-2k}\Big)
                   =O(1/s)
$$
by $\sum k |b_k|^2\le1$. Convex secants at distances $\sqrt{s\log n}$ give the second estimate of (3). Since $\|U\|_{\rm op}=\sqrt b=O(1)$, the Schur estimate gives the last one. In particular $b\to a_r$.

## 2. Almost equality across a range of cuts

Start from the diagonal trial of ratio $\tau=e^{(s-\log n)/n}$, with
$$
 T=\tau S+\sum_{k=0}^{n-1} b_k\tau^{-k}(S^*)^k,\qquad
                    U_0=n\tau\, e_0 e_{n-1}^*.
$$
The norm of $T$ as an operator is uniformly bounded. Up to unitary conjugation we may take $A=HTH^{-1}$, $U=HU_0H^{-1}$, $H>0$. Scale $H$ so
$$
 \|He_0\|^2=\|H^{-1}e_{n-1}\|^2=\sqrt b/(n\tau).
$$
Put $X=\log H$, $P_t=1_{(t,\infty)}(X)$. The comparison in [§5](Balance.md#5-a-comparison-at-each-finite-size) applies at every $|t|\le 4$, since
$$
         \|P_t e_0\|^2+\|(1-P_t)e_{n-1}\|^2=O(1/n).
$$
In detail, with $\delta=\sqrt{(\log n)/s}$, we have
$$
 b\ \ge\ \operatorname{Tr}P_t[A,A^*]\ \ge\
       \operatorname{Tr}P_t[T,T^*]\ \ge\ a_\tau-O(1/n)
                 \ \ge\ b-O(\delta).                                  \tag{4}
$$
The last step uses (3) and $|a_\tau-a_\rho|=O((\log n)/s)$. By (1),
$$
 b\big(\|P_tu\|^2+\|(1-P_t)v\|^2\big)=O(\delta).                        \tag{5}
$$

In coordinates diagonalizing $X$, write its eigenvalues as $x_i$ and $d_i=\min(4,\max(-4,x_i))$. The integrated middle loss in (4) is
$$
 \sum_{ij}|d_i-d_j|\ \big||A_{ij}|^2-|T_{ij}|^2\big|=O(\delta).          \tag{6}
$$
There are no cancellations because $A_{ij}=e^{x_i-x_j}T_{ij}$. In what follows $\|\cdot\|_F$ denotes the Frobenius norm. For every fixed Lipschitz function $h$ constant on each of the two tails outside $[-4,4]$,
$$
 \|[h(X),A]\|_F+\|[h(X),T]\|_F=O(\sqrt\delta).
$$
Indeed $|d_i-d_j|\le C(1-e^{-2|x_i-x_j|})$. If $J=1_{[-3,3]}(X)$, we also have
$$
      \|J(A-T)\|_F+\|(A-T)J\|_F=O(\sqrt\delta).                          \tag{7}
$$
For an entry with either index in $J$ use
$$
 |A_{ij}-T_{ij}|^2
   =\tanh(|x_i-x_j|/2)\,\big||A_{ij}|^2-|T_{ij}|^2\big|,\qquad
 \tanh(|x_i-x_j|/2)\le |d_i-d_j|.
$$

## 3. Passage to a polynomial

In this section call a norm small if it is $O(\sqrt\delta\,(1+\log n)^N)$ for some fixed $N$. A small norm still tends to zero when multiplied by any fixed power of $\log n$. All fixed words in $A,A^*$ or $T,T^*$ have operator norm at most a power of $1+\log n$ times a constant. Thus by the product rule their commutators with $h(X)$ have small Frobenius norm. For $J_2=1_{[-2,2]}(X)$ and any fixed polynomial $f$, both
$$
      J_2(f(A)-f(T)),\quad (f(A)-f(T))J_2
$$
have small Frobenius norm. For example insert a Lipschitz cutoff $h=1$ on $[-2,2]$, supported in $[-3,3]$, at the left end of each telescoping term $J_2 A^j(A-T)T^k$. Commute it up to $A-T$ and use (7). The argument at the other end is identical.

Choose $Z=z(X)$ where $z$ rises linearly from zero at $-1$ to one at $1$ and is constant beyond. Write $Y=1-Z$. For any fixed polynomials $f,g$,
$$
 \operatorname{Tr}Y[f(A)^*,g(A)]
       -\operatorname{Tr}Y[f(T)^*,g(T)]\longrightarrow0.               \tag{8}
$$
Indeed each trace is the sum of
$(z(x_i)-z(x_j))\overline{f(\cdot)_{ij}}g(\cdot)_{ij}$ over $i,j$. When at least one index belongs to $J_2$, expand the difference of products and use Cauchy-Schwarz with the small localized difference and the small commutator with $Z$. When both indices lie outside, the multiplier is zero or has modulus one. On the latter entries each factor is bounded in squared sum by the squared Frobenius norm of its commutator with $Z$.

Equation (5) gives $\sqrt b\|Zu\|+\sqrt b\|Yv\|=O(\sqrt\delta)$. In particular when $a_r>0$, for every fixed word $W$ we have
$$
                   v^* W(A,A^*) u \longrightarrow 0                    \tag{9}
$$
by moving $Z$ through $W$. We can swap $u,v$ by taking adjoints. The estimates also hold for the corresponding expressions weighted by $\sqrt b$ without the restriction $a_r>0$.

## 4. Computing the surviving trace

We claim
$$
  \boxed{\quad\lim_{n\to\infty}\operatorname{Tr}Y[f(A)^*,g(A)]
          =\int_{K_r}\overline{f'(w)}g'(w)\,dm(w).\quad}                \tag{10}
$$
At the other end, using $Z$ gives the negative. In the original basis for $T$, $\|Ze_j\|\to0$ for every fixed $j$. For $j=0$ this follows from the initial bounds before (4), and for general $j$ use $Te_i=\tau e_{i+1}+\sum_{k=0}^i b_k\tau^{-k}e_{i-k}$ and move $Z$ through $T$. Likewise $\|Ye_{n-1-j}\|\to0$ by $T^*$.

Let $T_\infty$ be the Toeplitz operator on indices $j\ge0$ with symbol $\Psi(rw)$. Both $T,T^*$ extended by zero converge strongly at the left end to $T_\infty,T_\infty^*$, by column convergence on the standard basis and uniform boundedness. The defect $[T^*,T]$ is the difference of two terms supported asymptotically at the ends in trace norm, with left limit $[T_\infty^*,T_\infty]$. Here is a direct justification. Besides the two rank-one shift terms, the two contributions come from Hankel squares as in [§5](Balance.md#5-a-comparison-at-each-finite-size). Truncating the superdiagonals to $k\le m$ changes either square by at most
$2(\sum_{k>m}k|b_k|^2)^{1/2}$ in trace norm, by the Hilbert-Schmidt product inequality. For fixed $m$ these terms are supported within $m$ indices at their respective ends. Strong convergence gives the claimed left limit after letting $m\to\infty$.

Expand $[f(T)^*,g(T)]$ as a sum of products of words with a single central $[T^*,T]$. For a fixed truncation as above one can move $Y$ up to this defect inside the trace, with error tending to zero by the commutator estimate and trace norm boundedness. Thus only the left end survives. Remove the truncation by uniform operator bounds. By (8) the limit in (10) is
$$
                   \operatorname{Tr}[f(T_\infty)^*,g(T_\infty)].
$$
To finish, $f(T_\infty)$ differs from the Toeplitz operator of symbol $f\circ\Psi(rw)$ by a finite-rank operator. Indeed in each multiplication the left symbol has only finitely many positive modes bringing negative indices back to nonnegative ones. These differences do not change the trace of a commutator. For the two polynomial symbols with Fourier coefficients $c_k,d_k$, compressing the bilateral multipliers gives a trace difference $\sum_{k\in\mathbb Z}k\overline{c_k}d_k$ by counting crossings. The needed Hilbert-Schmidt estimates and value follow by integrating $\bar f\,dg/(2\pi i)$ on the positively oriented contour $\Psi(R\mathbb T)$, $R>r$. Green's identity gives the area integral on $K_R$ and the Fourier series gives the sum with extra factors $(R/r)^{2k}$. Let $R\downarrow r$, first taking $g=f$ and using monotone convergence for the negative modes, then polarizing. This proves (10).

## 5. Reading out word moments without a cutoff

Assume $a_r>0$. Let $m_u(W)=u^*W(A,A^*)u$, $m_v(W)=v^*W(A,A^*)v$. Each of these has a limit for every fixed word, determined recursively by the area integrals in (10). To see this use
$$
 [A^{*p},A^q]=\sum_{i=0}^{p-1}\sum_{j=0}^{q-1}
       A^{*i} A^j [A^*,A] A^{q-1-j} A^{*(p-1-i)}
                 \qquad(p,q\ge1).
$$
Insert (1), multiply by $Y$ on the left and take traces. As in (9), commute $Y$ to the end vector in each summand. We obtain
$$
 b\sum_{i,j}m_u(A^{q-1-j} A^{*(p-1)} A^j)
        \longrightarrow pq \int_{K_r}\bar w^{p-1}w^{q-1}\,dm(w).         \tag{11}
$$
Using $Z$ and reversing both signs gives the same formula for $m_v$. These are **ordinary word evaluations at the vectors**. The projections and the metric used in (4) are no longer needed.

Any adjacent interchange of $A,A^*$ in a word evaluation changes it by a signed sum of products of shorter evaluations, using (1). Mixed vector terms tend to zero by (9). By induction on $p+q-2$ all these changes have limits. Since (11) averages words with exactly $p-1$ stars and $q-1$ unstarred letters, and $b\to a_r>0$, each individual word with those counts has a limit. In particular the vectors $Wu,Wv$ have bounded norms for each fixed word, by applying this result to $W^*W$.

## 6. A contraction comparing different return sizes

Here the matrices are finite, and we may start with any irreducible pair of a matrix and a rank-one matrix of square zero. Take the two full balances at $s_-<s_+$, with notation $(A_\pm,b_\pm,u_\pm,v_\pm)$ as in (1). Put $\Delta=s_+-s_-$ and $c=\sqrt{b_-/b_+}\le1$. There exists a **contraction** $R$ such that
$$
 A_-R=RA_+,\qquad R u_+=c u_-,\qquad R^*v_-=e^{-\Delta}v_+,\qquad
 \|A_-^*R-RA_+^*\|_F^2\le b_+-b_-.                                  \tag{12}
$$
Use the phases of the unit vectors given by the similarities, or choose compatible phases. The first two relations imply that
$$
              b\,\|f(A)u\|^2 \quad\text{is nondecreasing in }s           \tag{13}
$$
for every holomorphic polynomial $f$. Likewise $b\,\|f(A^*)v\|^2$ is nondecreasing by applying the same argument to the adjoint pair.

For the proof, after a unitary change write
$$
 A_+=HA_-H^{-1},\qquad
 u_+=Hu_-/\sqrt\alpha,\qquad v_+=H^{-1}v_-/\sqrt\beta
$$
with $H>0$, $\alpha=\|Hu_-\|^2$, $\beta=\|H^{-1}v_-\|^2$. Then $\alpha\beta=e^{-2\Delta}/c^2$. Set $R=c\sqrt\alpha\,H^{-1}$, giving the first three equations of (12). To show $R\le I$, suppose $P=1_{(0,c\sqrt\alpha)}(H)$ is nonzero. It cannot equal $I$ by the definition of $\alpha$. Testing the commutator across this lower cut gives
$$
    \operatorname{Tr}P[A_+,A_+^*]\le \operatorname{Tr}P[A_-,A_-^*].
$$
But $b_+\|Pu_+\|^2\le b_-\|Pu_-\|^2$ and
$b_+\|Pv_+\|^2\ge b_-\|Pv_-\|^2$ by the spectral interval and $\alpha\beta=e^{-2\Delta}/c^2$. These inequalities are strict if the respective projections are nonzero. Equation (1) forces equality throughout. The crossing blocks of $A_-$ must both vanish, since each strictly changes in squared norm if nonzero. Now $P$ reduces both matrices in the pair, a contradiction.

Finally expand the squared norm and use the first equation of (12). This gives
$$
 \begin{aligned}
 \|A_-^* R-R A_+^*\|_F^2
  &=\operatorname{Tr}RR^*[A_-,A_-^*]+\operatorname{Tr}R^*R[A_+^*,A_+]\\
  &= b_-(e^{-2\Delta}-\|R^*u_-\|^2)+b_+(c^2-\|Rv_+\|^2)\\
  &\le (b_+-b_-)(c^2-e^{-2\Delta}).
 \end{aligned}
$$
Use $\|R^*u_-\|\ge c$ and $\|Rv_+\|\ge e^{-\Delta}$. This proves (12).

## 7. Transferring the result to the original matrices

Suppose $m(K)>0$, $s_-=o(n)$ and $b_-\to m(K)$. This includes $s_-=0$ and $s_-\ge(-1/2+\epsilon)\log n$ by [the matrix argument](Balance.md). Choose $s_+=\max(\sqrt n,s_-+\sqrt n)$, so (2) holds with $r=1$ and $c\to1$. We claim **(9), (11) and all the word limits in §5 hold at $s_-$**.

First all the vectors $W_- u_-,W_- v_-$ are bounded for a fixed word $W$, with the subscript indicating substitution of $A_\pm,A_\pm^*$. Indeed (13) bounds $A_-^j u_-$ and $A_-^{*j}v_-$ for each fixed $j$. For general words of length $l$ proceed by induction. Reorder $W_-^*W_-$ with all stars on the left for the $u_-$ evaluation, on the right for $v_-$. The ordered evaluations are bounded by the power bounds. Each interchange contributes only products of evaluations of length at most $2l-2$. These are bounded by Cauchy-Schwarz after splitting into two words of lengths at most $l-1$, for either choice of endpoints. This proves the induction.

For $w_-=u_-$ or $v_-$ we have
$$
       c\,w_-^* W_- u_- = w_-^* W_- R u_+
                         = w_-^* R W_+ u_+ +o(1).
$$
Move $R$ through the letters by (12), using the bounded word vectors on each side of each error. Since $\|R^*u_- - u_+\|^2\le 2-2c$ and $\|R^*v_-\|=e^{-\Delta}$, this proves the transfer for the $u$ evaluation and the mixed ones. Apply the same argument with the adjoint pair to transfer the $v$ evaluation.

For the Mandelbrot derivatives the actual condition for transfer is given in [JetTrace §7](JetTrace.md#7-sharp-transition-for-the-parameter-derivatives). In particular the mixed and pure word conclusions apply throughout $2^h e^{s_h}\to\infty$ with $s_h=o(2^h)$. The limiting recursion determines every normalized polynomial moment from balanced matrices. It still requires a limit, including for the area itself.
