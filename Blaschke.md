# A family of nonradial transfers with one exactly known mass

Informal mathematics, 27 December 2026. In the notation of [Transfer](Transfer.md) write $D_R=\{|z|<R\}$. Let $B$ be any finite Blaschke product, including a unimodular constant. For $0<r<R$, $b=R^2-r^2$, set
$$
      F(z)=\begin{cases}
          (b/r) B(z/r)& |z|<R,\\
          0&|z|>R .
        \end{cases}
$$
Omit the circle and the finitely many interior poles. Then
$$
                        \boxed{b(F)=R^2-r^2.}                         \tag{1}
$$
Thus the single value depends on the amplitude and the radii, with no dependence on the number or positions of the Blaschke zeros. The allowed amplitude and the radius of the argument of $B$ are related, so this is a particular point of each response curve. For $B(z)=z^k$ this is exactly [Transfer](Transfer.md) (6).

## 1. Proof by a finite intermediate space between two shifts

Put $\Theta(z)=zB(z)$ and $\mathcal K=H^2\ominus\Theta H^2$ for the Hardy space on the unit disk. This space is finite dimensional of dimension $1+\deg B$ by splitting products of inner functions and the evaluation kernel for one Blaschke factor. The compression $T$ of multiplication by $z$ to $\mathcal K$ has unit vectors $c=1$ and $d=B$ in $\mathcal K$ satisfying
$$
 T^* c=T d=0,\qquad T^*T=I-dd^*,\qquad T T^*=I-cc^* .
$$
Indeed $\mathcal K$ is backward-shift invariant and the component of $zf$ in $\Theta H^2$ for $f\in\mathcal K$ is $\Theta d^* f$.

With $S$ the unilateral shift and $e$ its zeroth vector put
$$
 A=\begin{pmatrix} R S&r e d^*&0\\0&r T&R c e^*\\0&0&R S^*\end{pmatrix},
 \qquad i=\sqrt b\begin{pmatrix}e\\0\\0\end{pmatrix},\qquad
        j=-\sqrt b\begin{pmatrix}0\\c\\0\end{pmatrix}.
$$
The displayed identities give $[A^*,A]=ii^*-jj^*$. The two outer diagonal blocks are respectively an isometry and coisometry times $R$. Triangularity gives zero transfer for $|z|>R$. In $|z|<R$ the operator $z-A$ has index zero, being a finite-rank perturbation of the direct sum of a forward and backward shift after scaling, plus a finite block. Put $w=z/r$. In solving $(z-A)x=i$ the first block forces
$$
                   x_{\rm out}=0,\qquad d^* x_{\rm mid}=-\sqrt b/r .
$$
This follows by evaluating in $H^2$ at $z/R$, then using injectivity. For $w-T$ invertible the middle block gives
$$
           x_{\rm mid}=(R/r)(w-T)^{-1}c\, e^*x_{\rm in},
 \qquad
       d^*(w-T)^{-1}c=\frac1{w B(w)},\quad
       c^*(w-T)^{-1}c=\frac1w .
$$
The first resolvent formula follows by expansion at infinity since $d^*T^k c$ is the conjugate of the $k$th Taylor coefficient of $B$ and $\overline{B(1/\bar w)}=1/B(w)$. Both formulas continue rationally. The last block gives the unique geometric tail with initial value $e^*x_{\rm in}$. The same calculation with zero right side proves injectivity apart from a finite set, and hence invertibility off the circle and that set. Thus $j^*x=(b/r) B(w)$ as required.

## 2. An arbitrary Schur function

Let $B$ be any nonzero holomorphic function on the unit disk with $|B|\le1$. Keep the same constants. Set
$$
 F(z)=\frac b r
 \begin{cases}
    B(z/r)& |z|<r,\\
    1/\overline{B(r/\bar z)}& r<|z|<R,\\
    0&|z|>R.
 \end{cases}
$$
Omit both circles and the outer reflected zeros. Then **(1) is still exact**.

In fact finite Blaschke products approximate $B$ locally uniformly in the disk. To see this directly, if $|\alpha|<1$ for $\alpha=B(0)$, the function $(B-\alpha)/(z(1-\bar\alpha B))$ is another Schur function. Repeat $n$ times, substitute a unimodular constant, and invert the steps. This yields a finite Blaschke product matching at least the first $n$ Taylor coefficients. If an intermediate modulus at zero is one the process terminates exactly. Normality proves convergence. The finite products give the required exterior branches by rational reflection, and these converge locally uniformly off the indicated set.

For use of compactness in [Transfer](Transfer.md), possible additional spectral points from the intermediate block must also be controlled. At $w$ a zero of $\Theta$ the matrix $w-T$ may be singular, but the augmented equations
$$
      (w-T)x=c y,\qquad d^*x=v
$$
still have a unique solution. Indeed in the Hardy variable $\zeta$ they imply $(w-\zeta)x(\zeta)=y-\Theta(\zeta)v$, hence $y=\Theta(w)v$ for $|w|<1$, and the homogeneous solution is zero. On $|w|>1$ the resolvent proof of §1 applies. Thus the realizations have spectra confined to the two circles and the relevant reflected poles. The limiting transfer satisfies (1) by compactness and uniqueness.

## 3. A single moment characterizes the formula

Let $F$ be any nonzero transfer vanishing outside $D_R$ with compact exceptional null set inside $\overline{D_R}$. Fix a balanced realization with spectrum in this set. Then
$$
              \|A i\|^2=\|A^* j\|^2\le R^2 b,\qquad b=b(F).
$$
Equality holds exactly for the family of §2 with radius $r=\sqrt{R^2-b}$.

First, every word moment at a mark is determined by the transfer. Indeed compare two realizations of $F$ by the graph argument [Transfer](Transfer.md) (4) with the third term zero and a difference of the two outputs. The masses agree, so both inequalities are equalities. Consequently the invariant subspace reduces the direct sum, and the projection takes $(i_1,0)$ to $(i_1,i_2)/2$. Hence $(i_1,-i_2)$ is orthogonal to every word applied to $(i_1,i_2)$. Similarly use the output marks and the complementary projection. The transposed realization has the same transfer, proving the equality of the two norms. The same argument applied to §2, or its finite Blaschke approximants before the limit with their actual spectra, gives equality for that family. In fact the forward marked orbit is a scaled unilateral shift throughout the approximation, with $\|A^k i\|^2=R^{2k} b$.

For the inequality use the space $E_+$ cyclic for $A$ at $i$. It is the closed span of the exterior resolvent columns for $|z|>R$. Therefore its restriction $T_+$ has spectrum in the closed disk. As $j\perp E_+$, $[T_+^*,T_+]\ge ii^*$. Hyponormality implies $\|T_+\|\le R$, directly by logarithmic convexity of $\|T_+^n x\|$ in $n$ and the spectral radius formula. This proves the inequality.

If equality holds, the log convexity argument shows that $R^2 I-T_+^*T_+$ annihilates every vector $T_+^n i$ and hence vanishes by cyclicity. The commutator is $R^2$ times the projection onto $\ker T_+^*$, so $i$ belongs to this kernel. Thus $T_+=R S$ in the basis of normalized powers, starting with $e_+=i/\sqrt b$. The adjoint argument gives the corresponding orbit $E_-$ for $A^*$ with first vector $e_-=-j/\sqrt b$ and the same scaled shift. The two spaces are orthogonal since $j^* A^n i=0$ for every $n$.

Use the decomposition $E_+\oplus(E_++E_-)^\perp\oplus E_-$. Compressing the commutator to either end shows that the incoming block on the first space and the exiting block on the last have rank at most one, with squared norm $R^2-b$. This number is positive, since otherwise the first shift would reduce $A$ and the spectrum would include the whole disk. Denote its square root by $r$. We have
$$
 A=\begin{pmatrix}
 R S&r e_+ d^*&r a e_+ e_-^*\\
 0&r T&r c e_-^*\\
 0&0&R S^*
 \end{pmatrix},\qquad
 \mathcal U=\begin{pmatrix}T&c\\d^*&a\end{pmatrix}.
$$
Then
$$
                 \mathcal U^*\mathcal U=\mathcal U\mathcal U^*
                   =\operatorname{diag}(L,1),\qquad
            L=T^*T+dd^*=TT^*+cc^* .
$$
This follows by equating the middle diagonal and the two adjacent blocks of the balance and using $\|c\|^2=\|d\|^2=1-|a|^2$. In particular $L$ commutes with $T,T^*$ and $Lc=c,Ld=d$. The complement of $\ker(L-I)$ in the middle space reduces $A$ and contains neither mark. Discard it. Now $\mathcal U$ is unitary.

At each regular $z$ in the disk let $x$ be the middle component of $(z-A)^{-1}i$ and $y$ the coefficient against $e_-$, so $F(z)=-\sqrt b\,y$. With $w=z/r$ we have
$$
                \mathcal U\binom{x}{y}=\binom{w x}{-\sqrt b/r} .
$$
For $|w|<1$, applying the adjoint gives
$$
 F(z)=(b/r) B(w),\qquad
               B(w)=\bar a+w c^*(I-wT^*)^{-1}d .
$$
This is holomorphic in the unit disk, and $|B|\le1$ follows from norm conservation. For $|w|>1$ solve the top equation first to find
$$
         -\sqrt b/r=(a+d^*(w-T)^{-1}c)y
                        =\overline{B(1/\bar w)}\,y .
$$
This gives nonvanishing of $B$ as a function and precisely the reflected branch of §2. It proves the characterization.

In particular no such equality case has an open disk in $D_R$ on which the transfer vanishes. When $F=t\mathbf1_K$ with $m(K)>0$ the equality case requires $K$ to agree with the full disk up to null sets. In the Mandelbrot case even asymptotic equality at large amplitudes is impossible, as the word limit gives
$$
 \lim_{t\to\infty} \|A_t i_t\|^2=
                 \int_M |z|^2\,dm(z)+m(M)^2/2 < 4m(M).
$$
For the moment formula use the pure positive sector at saturation, $[T^*,T]=ii^*$, whose word traces are those of [BalanceMoments §5](BalanceMoments.md). In detail $\operatorname{Tr}[T^{*2},T^2]=4\int_M |z|^2\,dm$ and expanding gives $2\|Ti\|^2+2\|T^*i\|^2=4\|Ti\|^2-2m(M)^2$. The strict bound follows by maximizing the integral among subsets of $D_2$ of given area, where equality requires the outer annulus almost everywhere. This excludes the exact angular mechanism here. It does not decide whether other balanced models evaluate the area.
