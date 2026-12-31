# Moving a marked point across a hyperbolic Julia set

Informal proof, 31 December 2026. This is the boundary issue in [RareSwitches](RareSwitches.md). Let $f_c(z)=z^2+c$, with Julia set $J_c$. Let $U$ be an open set of parameters with a finite attracting cycle. Let $w:U\to\mathbb C$ be real analytic.

**Claim.** The set
$$
             \{c\in U:w(c)\in J_c,\quad\partial_{\bar c}w(c)\ne0\}     \tag{1}
$$
has planar measure zero. In particular if $w$ is nonholomorphic on every open subset of $U$, then the incidence $w(c)\in J_c$ has measure zero.

The difficulty is that the real differential of the mark relative to the moving Julia set could have rank only one. We use the geometry of the Julia set even in this case.

## 1. No regular arc at almost every parameter

For each $c\in U$ the critical point belongs to the attracting basin, so $J_c$ is connected and hyperbolic. We use [Belk and Forrest, *Quasisymmetries of finitely ramified Julia sets*, Theorem 4 and Proposition 3.7](https://link.springer.com/article/10.1007/s00208-025-03238-y). There is a finite forward invariant set $S\subset J_c$ such that the closures of the components of $J_c\setminus f_c^{-n}(S)$ are the successive cells of a finitely ramified structure. In particular every nontrivial arc in $J_c$ contains a preperiodic point. Otherwise it would be contained in a nested sequence of these cells, whose intersection is a singleton. This use of the finite partition is important since a subarc need not be relatively open in $J_c$.

Off a null set of parameters, **every** repelling multiplier has argument irrational in units of $\pi$. Indeed each local repelling periodic point of period $p$ is holomorphic in $c$, with nonconstant multiplier. If a multiplier were constant $b$ on a disk, the resultant in $z$ of $f_c^p(z)-z$ and $(f_c^p)'(z)-b$ would vanish identically. For $|c|$ large every point on a periodic orbit has modulus at most $2\sqrt{|c|}$ by escape, hence at least $\sqrt{|c|-2\sqrt{|c|}}$ by one step of the recurrence. All the multiplier moduli then grow without bound. Thus the preimages of the countably many lines of rational angle are null, and we can use countably many local charts for all periodic points in question.

Fix $c$ with this irrationality property. A regular $C^1$ subarc in $J_c$ would have a subarc passing through a preperiodic point in its interior. Map forward to obtain a regular arc through a repelling periodic point, since there are no critical points on $J_c$. In a local linearizing coordinate centered there the return is multiplication by a complex $\lambda$ with $|\lambda|>1$ and $\arg\lambda/\pi$ irrational. A regular arc through zero under these expanding rotations accumulates on a full small disk. Indeed for a fixed small radius $r$ choose points on one side of the arc at radius $r/|\lambda|^n$. Their directions tend to the tangent direction there, so the $n$th returns are dense on the circle of radius $r$ and all intermediate iterates remain in the linearizing region. Closedness and invariance would put an open set in $J_c$, impossible. This proves the required absence of regular arcs.

## 2. Rescaling at a density point

Suppose (1) has positive area and take a density point $c_0$ belonging to it and satisfying §1. The incidence is relatively closed before the derivative restriction, since both escape and eventual attraction are open conditions on the parameter and point, and exhaust the Fatou set here. Put
$$
 z_j=f_{c_0}^j(w(c_0)),\qquad
 D_j=(f_{c_0}^j)'(w(c_0)),\qquad D_0=1 .
$$
By hyperbolic expansion there are $C>0$, $\Lambda>1$ with
$$
       |D_i/D_j|\le C\Lambda^{i-j}\qquad(0\le i\le j).
$$
This is the usual [expansion theorem for hyperbolic rational maps](https://math.montana.edu/geyer/2016-fall-m597/materials/s2016-complex-dynamics-notes.pdf#page=56) on the compact Julia set in the finite plane. Also $\inf_j|z_j|>0$.

Complexify the real analytic mark locally to $W(c,\xi)$, holomorphic in two independent variables with $W(c,\bar c)=w(c)$. Write $r_n=1/|D_n|$. For some fixed $\delta>0$ the functions
$$
   B_n(u,v)=f_{c_0+r_n u}^{\,n}
                  \left(W(c_0+r_n u,\overline{c_0}+r_n v)\right)
                                                                         \tag{2}
$$
are uniformly bounded on $|u|,|v|<\delta$ for all sufficiently large $n$.

To verify this let $e_j$ be the modulus of the error at step $j$ relative to $z_j$. We have $e_0\le C_0 r_n\delta$ and
$$
   e_{j+1}\le2|z_j|e_j+e_j^2+r_n\delta,\qquad
   \frac{e_j}{|D_j|}\le C_0 r_n\delta+
         \sum_{i<j}\frac{e_i^2+r_n\delta}{|D_{i+1}|}.
$$
The reciprocal derivative sum is bounded, and
$\sum_{i<n}|D_i|^2/|D_{i+1}|\le C_1|D_n|$ by expansion and the lower bound on $|z_i|$. Induct with $e_i\le A r_n\delta|D_i|$, first taking $A$ twice a bound for the linear coefficient, then $C_1 A^2\delta\le A/2$. This proves the assertion.

Take a locally uniformly convergent subsequence of (2) with holomorphic limit $B$. We have
$$
    |(\partial_v B_n)(0,0)|=|r_nD_n\,\partial_{\bar c}w(c_0)|
                 =|\partial_{\bar c}w(c_0)|>0.
$$
Consequently the real analytic map $u\mapsto B(u,\bar u)$ has nonzero real differential at zero. Its image contains a regular arc, by restricting to a suitable straight line.

Yet this image lies in $J_{c_0}$. For each fixed $|u|<\delta$, the density property allows a choice $u_n\to u$ with $c_0+r_n u_n$ in the incidence set. Indeed any hole of fixed positive scaled radius inside the disk contradicts density. Now $B_n(u_n,\bar u_n)$ belongs to the corresponding Julia set and converges along the subsequence to $B(u,\bar u)$. Openness of the two Fatou alternatives proves the assertion. This contradicts §1 and proves (1). The final claim follows from the nullity of the zero set of a nonzero real analytic function on a connected open set.

## 3. The mark from a sign switch

Let $x(c)$ be any local holomorphic choice of a point on the attracting cycle of period $p$. Away from zero put
$$
                w(c)=c+c^2\,\overline{(x(c)/c)^2}.
$$
Then $w$ is nonholomorphic on every open set. Otherwise $x(c)/c$ would be constant there, say $K$, so $f_c^p(Kc)=Kc$ would hold identically in $c$. This is impossible by degree for $K\ne0$ and by $f_c^p(0)$ being a nonzero polynomial for $K=0$. Thus for almost every parameter of every attracting component, **each** switched cycle point is either in the attracting basin or escapes. The countable union over local choices causes no problem.

The hypothesis on the mark matters. A holomorphic repelling periodic point gives Julia incidence throughout a neighborhood. In particular we make no inference here about the holomorphic marks $x(c)^2$ in [RadialSpacing](RadialSpacing.md).
