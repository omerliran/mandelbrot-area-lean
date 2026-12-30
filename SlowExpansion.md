# Slow expansion in exterior harmonic measure

Informal proof for review, 30 December 2026. Put
$$
 x_j=f_c^j(0),\quad f_c(z)=z^2+c,\quad
 D_i(c)=\prod_{j=1}^i2x_j,\quad D_0=1,\quad d=2^n.
$$
Write $\mu$ for exterior harmonic probability of $M$ and $G$ for its Green function, extended by zero. For **every** nonnegative $h_n=o(n)$ we get
$$
 \boxed{\displaystyle
       \mu\{ |D_n|\le e^{h_n}\}\le 2^{-n+o(n)} .}                   \tag{1}
$$
Equivalently, for every $\epsilon>0$ there exists $\delta>0$ such that for all large $n$ the probability with $h_n=\delta n$ is at most $2^{-(1-\epsilon)n}$. Indeed a failure of this version supplies a violating sequence for (1) by taking $\delta\downarrow0$.

The same bound suffices for every large fixed inverse moment in the sense that
$$
      \lim_{q\to\infty}\limsup_{n\to\infty}\frac1n
                  \log_2\int |D_n|^{-q}\,d\mu\le -1.             \tag{2}
$$
Use (1) in its equivalent version and the [cubic bound](Cubic.md) on the event. The complement costs at most $e^{-q\delta n}$. A lower bound matching (2) is given in §4.

The point of the estimate is what happens when the product has once been exponentially large and is now small. A deep return has to cancel the full exponential growth. The same block can then be repeated any fixed number of times with only subexponential loss, making its harmonic probability negligible even after covering the parameter set.

## 1. The loss in a suffix

Use $c\in\partial M$, $r=\min(1,|x_1|,\ldots,|x_n|)>0$. Then
$$
       \max_{0\le i\le j\le n}|D_i/D_j|
                            \le \exp(C\log^2(2n))/r .              \tag{3}
$$
To see why the exponent of $r$ is one, use the partial fractions of [CycleBlocks (4)](CycleBlocks.md) for a block of length $j-i>0$ starting at $y=x_{i+1}$. In each inner sum at depth $0\le k<j-i$ put mass $|(f_c^k)'(z)|^{-2}$ at each solution of $f_c^k(z)=0$. These preimages have modulus at most two. The total mass is at most $Q=\exp(C\log^2(2n))$ by [FirstEntry (22)](FirstEntry.md#74-the-exact-square-exponent). The mass within $u$ of $y$ is at most $C u^2/r^2$. Indeed the inverse branches over $B(0,r/2)$ have disjoint images omitting $y$ because $|f_c^k(y)|\ge r$. Quarter disks given by Koebe, centered at the preimages within $u$, therefore fit in $B(y,2u)$.

Thus the absolute sum with one more factor $1/|z-y|$ is bounded by
$$
           \int_0^\infty \min(Q,C u^2/r^2)\frac{du}{u^2}
                                           \le C\sqrt Q/r .
$$
The surrounding coefficients in the partial fractions are bounded by $(n+1)^3$ by Cubic. Summing proves (3).

## 2. Two kinds of parameter disks

Consider any sequence $c=c_n\in\partial M$ with $|D_n|\le e^{h_n}$. By passing to a subsequence let
$$
    \frac1n\log\max_{0\le j\le n}|D_j|\longrightarrow L,
           \qquad \frac1n\log(1/r)\longrightarrow R .
$$
These quantities stay bounded by the escape radius and Cubic. We have $R\le L$ since $2|x_i|=|D_i/D_{i-1}|$ with $|D_i|\ge(n+1)^{-3}$. Also $L\le R$ by (3) with $j=n$. Hence $L=R$.

For comparison of the orbits at parameters $c$ and $c+h$, start at any $z$ in the second orbit and put $\Delta_i=f_{c+h}^i(z)-x_i$. Then
$$
     \frac{\Delta_i}{D_{i-1}}
           =z^2+\tau_i h+\sum_{j=1}^{i-1}\frac{\Delta_j^2}{D_j},
       \qquad \tau_i=\sum_{j=0}^{i-1}1/D_j .                       \tag{4}
$$
This follows by the difference recursion. In particular $|\tau_i|\le(n+1)^4$ for $i\le n+1$.

### When $L=0$

For any fixed $\eta>0$, take $|h|\le e^{-\eta n}$, $z=0$. Both the maximum of $|D_i|$ and that of $1/|D_i|$ through $n$ are at most $e^{o(n)}$. By (4), $|\Delta_i/D_{i-1}|\le e^{-\eta n/2}$ up to $n+1$ for large $n$. Indeed, under the bound at earlier steps the right hand side is at most $e^{-\eta n+o(n)}$. The orbit stays bounded through $n+1$, so on this disk $G(c+h)\le C 2^{-n}$.

### When $L>0$

There are boundedly many indices $1\le i\le n$ with $|x_i|\le e^{-Ln/2}$. The first such index and all gaps are bounded below by $\kappa_L n$ for some $\kappa_L>0$. Indeed
$$
       |x_j|\ge (j+1)^{-3}4^{-j},\qquad
       |x_{i+j}-x_j|\le4^{j-1}|x_i|^2\qquad(i,j\ge1)
$$
by Cubic and boundedness. If $i$ and $i+j$ both qualify and $j$ is sufficiently small compared to $Ln$ these inequalities contradict one another.

Pass to a further subsequence with fixed list length and convergence of all the numbers $-n^{-1}\log|x_i|$ in that list. Let $p$ be the first listed index for which the limit equals $L$. Such an index exists since $R=L$. Set $D=D_{p-1}(c)$. Then
$$
        |D|=e^{Ln+o(n)},\qquad |\gamma|=|D x_p|=e^{o(n)},\qquad
        |D|\min_{1\le j<p}|x_j|\ge e^{\eta n}
$$
for some $\eta>0$. The lower estimate on $D$ follows from Cubic at $p$, and the last inequality from the strict limiting gap to the earlier indices.

For $|D^2 h|\le1$, $|w|\le e^{o(n)}$ we now have
$$
        D f_{c+h}^p(w/D)
            =\gamma+w^2+\tau_p D^2 h + O(e^{-\eta n/2}).           \tag{5}
$$
Indeed take $z=w/D$ in (4) and multiply by $D^2$. The new variables $V_i=D^2\Delta_i/D_{i-1}$ satisfy
$$
       V_i=w^2+\tau_i D^2 h+\sum_{j<i,\ j\ge1}
                    \frac{D_{j-1}}{2x_jD^2}V_j^2 .
$$
The sum of the absolute coefficients up to $p$ is at most $e^{-\eta n+o(n)}$. Thus all $|V_i|$ are bounded by twice the maximum of one and the absolute input terms $|w^2+\tau_iD^2h|$, by induction. The final error bound follows.

A fixed number $B$ of successive applications of (5), starting at zero, gives
$$
         |D f_{c+h}^{Bp}(0)|\le e^{o(n)}.
$$
Each successive input is still subexponential, even though the iteration uses squaring. Hence $G(c+h)\le C2^{-Bp}$ for every $|h|\le |D|^{-2}$. Given any fixed $K$ we may take $B$ large in terms of $K,L$ since $p\ge\kappa_L n$. Since $|D|\le4^n$, this proves
$$
        \max_{|h|\le16^{-n}}G(c+h)\le 2^{-Kn}                        \tag{6}
$$
eventually along the subsequence.

## 3. Counting in harmonic measure

Fix $\eta>0$. It follows that uniformly for every $c\in\partial M$ with $|D_n(c)|\le e^{h_n}$ and all sufficiently large $n$, one of the following bounds holds.
$$
  \sup_{B(c,e^{-\eta n})}G\le C2^{-n},\qquad
  \sup_{B(c,16^{-n})}G\le 2^{-12n}.
$$
Otherwise take a sequence of violations and apply §2. Only an absolute bound for the Green function at a bounded orbit point is needed in the first alternative.

The log-distance potential of $\mu$ is $G$. Thus $\mu(B(c,r_0/2))\log2\le\sup_{B(c,r_0)}G$ by circular averaging. For either alternative cover the qualifying centers of disks by half-radius disks with centers among them. At most $O(r_0^{-2})$ disks suffice by packing in a bounded set. Consequently the probability in (1) is at most
$$
                   C e^{2\eta n}2^{-n}+C 2^{-4n}.
$$
Letting $\eta\downarrow0$ proves (1).

## 4. The rate is sharp at the main cusp

For a sufficiently large fixed integer $B$, take $N=n+B$ and the unique $c_N>1/4$ for which $x_N(c_N)=2$. Existence and uniqueness follow by monotonicity, and $c_N\downarrow1/4$ since every larger real parameter escapes. In particular
$$
          G(c_N)=2^{1-N} g_{c_N}(2)\asymp 2^{-n}
$$
where $g_c$ is the dynamical Green function. At this parameter put $\delta=c_N-1/4$ and $u_i=x_i-1/2$. Then
$$
 u_{i+1}=u_i+u_i^2+\delta,\qquad
   \frac{u_{i+1}^2+\delta}{u_i^2+\delta}=1+2u_i+u_i^2+\delta\ge2x_i .
$$
If $u_{n+1}\le0$ then $|u_{n+1}|\le 1/(n+1)$ by comparison with the cusp recurrence (take reciprocals of the negative errors). If it is positive, $1/u_i-1/u_{i+1}\ge1/(1+u_i)\ge2/5$ for $n+1\le i<N$. Thus
$$
         0<D_n(c_N)\le\frac{u_{n+1}^2+\delta}{u_1^2+\delta}<1/2
$$
for large fixed $B$ and then large $n$.

The holomorphic function $1/D_n(\Psi(w))$ on the exterior disk is bounded by $(n+1)^3$. At $w=\Phi(c_N)$ it has modulus greater than two. Its Poisson representation from the unit circle and a kernel upper bound $C2^n$ therefore give
$$
          \mu\{ |D_n|\le1\}\ge c_0 (n+1)^{-3}2^{-n}.               \tag{7}
$$
This proves the matching lower estimate in (1) and (2). It does not give a lower estimate on the number of exterior roots of any particular derivative.
