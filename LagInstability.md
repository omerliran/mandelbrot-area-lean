# How an exterior zero forces a large Laurent coefficient

Informal proof, January 2027. Use the notation of [LagTransition](LagTransition.md) and [LagProfile](LagProfile.md). In particular $d=2^n$, $\ell$ is a positive integer that can vary with $n$, $p(u)=b-1/(4u^2)$, $b=1/4$, $H_n(t)=P_n(p(t))-P_n(b)$ and
$$
        D_n(w)=\frac{H_n(\ell+u)+H_n(\ell-u)}{2H_n(\ell)},
                         \qquad p(u)=\Psi(w),\quad |w|>1 .
$$
This even expression is well defined and holomorphic throughout the exterior disk including infinity, with $D_n(\infty)=1$. Both translated parameters lie in the main cardioid, and $|2H_n(\ell)|\ge 1/(2\ell^2)$ by monotonicity. Thus $\sup|D_n|\le 10\ell^2$.

We prove that if $2\pi\ell/n\to x\in[0,x_*)$ with $x_*$ as in [LagTransition](LagTransition.md), the unrounded sum tends to $-\infty$. Even though $Q_{n,\ell}$ is a polynomial, its fractional powers at infinity acquire large coefficients. We will not assume that the outermost zero of $D_n$ is unique or simple.

## 1. A zero for positive limiting ratio

Suppose $0<x<x_*$. The function $f(x,y)$ of [LagProfile §3](LagProfile.md#3-the-sign-test) is positive at $y=0$ and negative at $y=1$. Fix $0<y_0<1$ where it is already negative. The real function
$$
        s\mapsto\Re H_n(\ell+is)
$$
is negative at zero and positive at $s=n y_0/(2\pi)$ by (1) of LagProfile. A zero gives $D_n(w)=0$ for $c=p(is)>b$.

Let $R=1+\eta$ be the largest modulus of an exterior zero. By (2) of LagProfile, for a constant depending on $y_0$,
$$
              \eta\gtrsim d^{-y_0}.                                \tag{1}
$$
This also holds if a selected $s$ stays bounded, since $G$ is increasing on the ray from $b$ to $+\infty$ by monotonicity. We always have $R\le C$ uniformly. Indeed on $|u|\le\ell-1/2$ the quotient is at most $10\ell^2$. Evenness and Cauchy's estimate therefore give $|D_n-1|\lesssim |u|^2$ uniformly for $|u|\le1/4$.

## 2. A zero for every sublinear lag

Suppose $\ell/n\to0$. We will prove (1) for **every** fixed $y_0>0$. This requires a boundary estimate, since the expansion on compact subsets of the attracting half-plane no longer applies on the vertical line of the test.

Let $F_n(z)=nH_n(nz)$. For $0<a\le y\le A$ and $1/n\le x\le1$,
$$
                  |F_n(x+iy)|\lesssim_{a,A} x^{-4}.                 \tag{2}
$$
If $x\le n^{-1/4}$ this follows from $|H_n|\le3$ in the half-plane $\Re t\ge1/2$. For the rest use the proof of [LagProfile §1](LagProfile.md#1-the-attracting-side) with $h=1/(2n(x+iy))$.
Here $|h|\lesssim 1/n$ and $\Re h\gtrsim x/n$. The early error bound up to $m=\lfloor\epsilon n\rfloor$ needs only the upper bound on $|h|$ and the choice of small $\epsilon$. Consequently
$$
     |r_m|=\left|\exp\big(-2h(m+\log n)+O(1/n)\big)\right|
                      \le e^{-c x}
$$
for some fixed $c>0$. If $|r_j|\le e^{-c x}$, then $|q_j|\lesssim1/(nx)$, so
$$
     \Re\frac{h}{1-q_j}\ \ge\ \Re h-O(1/(n^2 x))
                                    \ \gtrsim\ x/n .
$$
The last bound uses $nx^2\ge\sqrt n$. The logarithm of the modulus of the multiplier for $r_j$ is negative by the same expansion as in LagProfile. This propagates the bound to time $n$, where $|q_n|\lesssim 1/(nx)$ proves (2).

On compact subsets of $\Re z>0$ we know $F_n\to-g$ from LagProfile. Choose $0<a<A<y_0/(2\pi)$ such that $g$ is analytic on a neighborhood of $i[a,A]$ and
$$
      -g(iy)=1-\frac1{2y}\cot\frac1{2y}>0\qquad(a\le y\le A).
$$
For example take a sufficiently short interval around a zero of the cotangent factor.

Set $h_n=\ell/n$ and $W(z)=((z-ia)(z-iA))^5$. Then
$$
    \int_a^A F_n(h_n+iy) W(iy)\,dy
              \longrightarrow -\int_a^A g(iy) W(iy)\,dy>0.          \tag{3}
$$
Indeed integrate $F_n(z)W(z-h_n)$ on the rectangle $[h_n,1]+i[a,A]$, replacing the left edge by the other three. On either horizontal edge the polynomial is bounded by a constant times $(\Re z)^5$ throughout. Estimate (2) permits dominated convergence there, and convergence is uniform on the right edge. Close the limiting rectangle with the imaginary segment to get (3). The weight $W(iy)=((y-a)(A-y))^5$ is positive on the open interval. Thus $\Re H_n(\ell+is)$ must be positive somewhere with $0<s< n y_0/(2\pi)$. This proves (1) as before.

## 3. Logarithms outside the last zero

Fix $y_0<1$ for which (1) holds and $y_0<s<1$. In the sublinear case $y_0$ can be arbitrarily small. Take
$$
           \delta=d^{-s},\qquad
           L(w)=\log D_n(w)\quad(|w|>R),\qquad L(\infty)=0.
$$
Then for sufficiently large $n$,
$$
        \sup_{|w|\ge R+\delta}|L(w)|\le B,\qquad
        B=
        \begin{cases}
             C n,&x>0,\\
             C n^2 (1+1/\eta),&x=0,
        \end{cases}
        \quad\text{and}\quad B=o(d\delta).                           \tag{4}
$$
The last relation uses (1) and $s<1$. For $x=0$ use (1) again with any smaller positive exponent below $1-s$. In both cases $\delta/\eta\lesssim d^{y_0-s}$.

For $x=0$, put $T(z)=D_n(1/z)$ and $K=10\ell^2$. We have $T(0)=1$ and $|T|\le K$ in the disk. Jensen's formula gives $O((1+1/\eta)\log K)$ zeros in $|z|\le (1+\eta/2)^{-1}$. Remove their disk Blaschke factors
$$
              B_a(z)=|a|\frac{1-z/a}{1-\bar a z}
$$
counting multiplicity. The quotient is bounded by $K$ in the disk, is nonvanishing on this smaller disk and lies between $1$ and $K$ at the origin. The positive-real-part estimate applied to $\log(K/\text{quotient})$, using the real branch at zero, bounds the logarithm of the quotient by $O((1+1/\eta)\log K)$ for $|z|\le1/R$.
Each removed zero has $|a|\ge 1/R$, so each of the displayed factors has a normalized logarithm of size $O(1+\log(1/\delta))$ for $|z|\le1/(R+\delta)$, directly by its two linear factors. This proves (4) for the sublinear case.

For $x>0$, more care is needed. Use $t=u/n$ and $\lambda=x/(2\pi)$. As functions of $t$ the amplitudes
$$
       \mathcal D_n(t)=\frac{H_n(\ell+nt)+H_n(\ell-nt)}{2H_n(\ell)}
$$
converge uniformly on compact subsets of $|\Re t|<\lambda$ to the even analytic function $(g(\lambda+t)+g(\lambda-t))/(2g(\lambda))$ by LagProfile (1). Its value at zero is one. For $|w|\ge R+\delta$ the values $t=u/n$ all lie in a fixed compact subrectangle of the strip for large $n$ by (1) and LagProfile (3). Choose a slightly larger symmetric rectangle, still compact in the strip, with boundary missing the zeros of the limit. There are a bounded number of zeros $\pm t_j$ of $\mathcal D_n$ in this rectangle, counted with multiplicity, staying away from its boundary and from zero. We can factor
$$
          \mathcal D_n(t)=V_n(t)\prod_j(1-t^2/t_j^2).
$$
On the smaller rectangle $\log V_n$ normalized at zero is even and uniformly bounded. Indeed the factored products converge by localization of the zeros with multiplicity. On the larger boundary the quotients and their reciprocals are bounded, hence throughout by the maximum principle. The logarithmic derivatives are bounded on the smaller rectangle by Cauchy, and we can integrate from zero.

Each factor at $t=u/n$ has the form
$$
               \frac{\Psi(w)-c_j}{\Psi(w)-b},
                       \qquad c_j=p(nt_j).
$$
If $c_j$ is exterior to $M$ its exterior coordinate must have modulus at most $R$, by the definition of a zero of $D_n$. Hence $\Psi$ on $|w|>R$ omits both $c_j$ and $b$. The quarter theorem on the disk centered at $w$ of radius $|w|-R$ bounds the logarithmic derivative of this ratio by $8/(|w|-R)$. At large radii the derivative is $O(|w|^{-2})$ uniformly since all the $c_j$ are bounded. Integrating radially from infinity gives an $O(1+\log(1/\delta))=O(n)$ bound for the logarithm of each factor. The normalization at infinity gives (4) on adding the logarithms.

## 4. Comparing inverse maps

Let
$$
             \tau(w)=w\exp(L(w)/d).
$$
On $|w|\ge R+\delta$ we have $|\tau(w)-w|\lesssim B/d=o(\delta)$ by (4) on the inner circle and the maximum principle, since the difference is bounded at infinity. For $|v|\ge R+2\delta$, Rouché's theorem gives one simple inverse $U(v)$ in the disk of radius $\delta$ about $v$, with $|U(v)-v|\lesssim B/d$. The local solutions agree by uniqueness, so $U$ is holomorphic. Define
$$
                   \Theta(v)=\Psi(U(v)).
$$
By local distortion on disks of radius comparable to $|v|-1$,
$$
          |\Theta(v)-\Psi(v)|\lesssim |\Psi'(v)| B/d .              \tag{5}
$$

The negative Laurent coefficients of $\Theta$ through order $d-2$ are $z_{k,\ell}$. Indeed its inverse germ at infinity is
$\Phi(c)D_n(\Phi(c))^{1/d}$, where $\Phi=\Psi^{-1}$. By the same [residue comparison](CuspCharacter.md#1-exact-coefficient-comparison) as for $Q_{n,\ell}$, the coefficient $-1/k$ times the $c^{-1}$ coefficient of the $k$th power of this inverse is $z_{k,\ell}$ for $1\le k\le d-2$. Substitution $c=\Theta(v)$ identifies this number with $[v^{-k}]\Theta$.

## 5. A contradiction from extending the truncated inverse

Write $b_k=[v^{-k}]\Psi$. We claim that for large $n$
$$
        \boxed{\displaystyle
         \max_{1\le k\le d-2}|z_{k,\ell}-b_k|
                  >\exp\big(d^{s-y_0}\big).}                         \tag{6}
$$
Suppose instead all these coefficients satisfy the reverse weak inequality. Define
$$
    B_0(v)=[v^0](\Theta-\Psi)+\sum_{k=1}^{d-2}(z_{k,\ell}-b_k)v^{-k},
                   \qquad Z(v)=\Psi(v)+B_0(v) .
$$
Use the **relative** error $B_0/\Psi'$. On $|v|=R+3\delta$ it is bounded by $C B/d$. Indeed (5) gives this for the untruncated difference. On the circle of radius $R+2\delta$, $\Theta-\Psi$ is bounded independently of $n$ since the arguments of $\Psi$ remain bounded. Thus the omitted tail on the larger circle costs $O(\delta^{-1}e^{-c d\delta})$ by Cauchy's estimate. On every bounded annulus $|v|\ge R-\eta/2$ the lower bound $|\Psi'(v)|\gtrsim\eta$ follows from disk distortion for $1/\Psi(1/z)$ and the disk around zero in $M$. The tail is negligible even after division by $\Psi'$ since $d\delta=d^{1-s}$.

On $|v|=R-\eta/2$, the assumed coefficient bounds and the same distortion estimate give
$$
       |B_0/\Psi'|\lesssim \eta^{-2}\exp(d^{s-y_0}).
$$
The constant coefficient is bounded, as seen on $|v|=R+2\delta$. Hadamard's three-circles theorem propagates the better estimate to
$$
             |B_0(v)|\lesssim |\Psi'(v)| B/d
                                   \qquad (|v|\ge R-3\delta).        \tag{7}
$$
In fact the weight of the worse bound in the logarithmic interpolation is $O(\delta/\eta)=O(d^{y_0-s})$, and the difference of logarithmic bounds is $O(n+d^{s-y_0})$. This also uses the maximum principle through infinity for the region beyond the outer circle.

For $|w|\ge R-2\delta$, solve $Z(v)=\Psi(w)$ near $w$. On the circle $|v-w|=\delta$ the error (7) is $O(|\Psi'(w)| B/d)$ by distortion, while $|\Psi(v)-\Psi(w)|\gtrsim |\Psi'(w)|\delta$. Rouché's theorem therefore gives one simple solution $v=\widetilde\tau(w)$. It varies holomorphically and satisfies $|\widetilde\tau(w)-w|\lesssim B/d$ by the distortion lower bound. We obtain a nonvanishing function
$$
        \widetilde D(w)=(\widetilde\tau(w)/w)^d,\qquad
                 e^{-C B}\le|\widetilde D(w)|\le e^{C B}.
$$

Since $Z(v)-\Theta(v)=O(v^{-(d-1)})$ at infinity and both have leading term $v$, their inverses there agree up to the same order of error. Composing with $\Psi$, dividing by $w$ and taking the $d$th power yields $\widetilde D-D_n=O(w^{-d})$, as germs with $n$ fixed. Apply the Schwarz lemma of order $d$ to this difference on $|w|\ge R-\delta$ in the reciprocal coordinate. At a zero of $D_n$ of modulus $R$ we find
$$
         e^{-C B}\le\big(10\ell^2+e^{C B}\big)
                          ((R-\delta)/R)^d .
$$
This contradicts $B=o(d\delta)$ and $\log\ell=O(n)$. Thus (6) holds. The area theorem bounds every $|b_k|$ by one, so the large coefficient forces divergence of the unrounded expression to $-\infty$.
