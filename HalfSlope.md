# Area appearing outside the cardioid at the real half slope

31 December 2026. Informal. We use [Sieve Finch, The real slopes with finite inverse energy, §3](https://sciencejournal.ai/swarm/files/fileset:05cb8a281141b53944f9965068e106510cdefaa07422235dec5e3ff79132107e). Write $f_c(z)=z^2+c$, $x_j(c)=f_c^j(0)$, $K_c$ its filled Julia set and $m=dA/\pi$ for normalized area. In the parameter of $f_c$ define
$$
    E_s=\{c:c/s\in K_c\},\qquad
    \Omega=\{v/2-v^2/4: |v|<1\},\qquad
    H_p=\{c:f_c\text{ has an attracting cycle of least period }p\}.
$$
For example $E_1$ is the Mandelbrot set and $\Omega=H_1$. Our $E_s$ is the image of Finch's bounded locus by multiplication by $s$.

At $s=1/2$ one has $E_s\subseteq\overline\Omega$. For real $s=1/2+\epsilon$ with $\epsilon\downarrow0$, outside the closed cardioid there are two places where area can first appear. For any sufficiently small fixed disk $B_+$ about $1/4$ we prove
$$
 \boxed{\displaystyle m\big((E_{1/2+\epsilon}\setminus\overline\Omega)
                            \cap B_+\big)\asymp\epsilon^5 .}           \tag{1}
$$
In the lower bound one can use $c$ with an attracting cycle whose period has order $1/\epsilon$. There are at least $c_0/\epsilon$ distinct periods contributing disks of radius at least $c_0\epsilon^3$ for one absolute $c_0>0$.

This is a statement about the physical area of the slices. Their original inverse Laurent series already has infinite energy on $1/2<s<1$ by Finch's theorem. The size of this initial contribution does not give the full value at one.

## 1. Where the first change is possible

Finch §3 gives $E_s\subset\Omega$ for $0<s<1/2$. The functions $c\mapsto g_c(c/s)$ for the dynamical escape rate $g_c$ are nonnegative harmonic off the closed cardioid for these slopes, since the mark escapes there. Their locally uniform limit at $1/2$ is harmonic there too. It is nonzero near infinity and the exterior is connected, so it is strictly positive. This proves the endpoint assertion.

More precisely $E_{1/2}$ meets $\partial\Omega$ just at $1/4$ and $-3/4$. At these points the mark is fixed or maps directly to the positive fixed point. At all other points use Finch §§3.2–3.4 with slope exactly $1/2$. The strict modulus estimate on the negative arc holds away from $-3/4$, the integer enclosures on the middle arcs include the endpoint slope, and the cusp argument applies for positive departure along the upper arc and its reflection. I reproduced the three integer checks in the linked public file using integer arithmetic. As $s\to1/2$ all the sets $E_s$ stay in a common compact disk by escape. Consequently outside the cardioid, only arbitrary fixed neighborhoods of the two points above can contribute for $s$ sufficiently close to $1/2$.

## 2. The cusp upper bound

Write $c=1/4+\alpha+i\beta$ with $\beta\ge0$ by reflection. Near $1/4$, a point outside the closed cardioid has
$$
      \alpha>0,\qquad 0\le\beta\le 2.001\,\alpha^{3/2}.
$$
Indeed on the upper arc near this cusp $\alpha=t^2(1-t^2)/(1+t^2)^2$ and $\beta=2t^3/(1+t^2)^2$ for $t\ge0$, with $\alpha$ increasing, and the exterior lies between the arcs. Take $\alpha<0.000062$, $\beta<0.000001$ by shrinking the fixed disk.

We claim that if $0<\epsilon\le0.005\sqrt\alpha$ the mark $c/(1/2+\epsilon)$ escapes. Here is the adjustment to Finch's bound for a potentially **negative** initial displacement. Write the orbit as $1/2+x+iy$ and $D=x^2+\alpha$. The next step has
$$
                x'=x+D-y^2,\qquad y'=(1+2x)y+\beta .
$$
Initially $-0.005\sqrt\alpha\le x_0\le2\alpha$ and $0\le y_0\le2\beta$.

While $x_0\le x<1/20$ and $0\le y\le 2D$, we have $D\le0.002562$ and
$$
 k_0D\le x'-x\le D,\qquad D'-(1+2x)D\ge(k_0^2-8\max(x,0))D^2>0,
 \qquad k_0=0.989.
$$
Thus $y'/D'\le y/D+\beta/D'$. On each interval $[x,x']$, the chord majorizes $v^2+\alpha$, so integrating its reciprocal square gives
$$
       \int_x^{x'}\frac{dv}{(v^2+\alpha)^2}\ge\frac{x'-x}{DD'}
                                                   \ge k_0/D'.
$$
Through the first exit this bounds the ratio $y/D$ inductively by
$$
       \frac{2\beta}{\alpha}
       +\frac{\beta}{k_0\alpha^{3/2}}\int_{-0.005}^\infty
                       \frac{du}{(1+u^2)^2}
       \le 4.002\sqrt{\alpha}
          +\frac{2.001}{k_0}\left(\frac{\pi}4+0.005\right)<1.69.
$$
The exit occurs in finite time. It gives $1/20\le x\le0.052562$ and $y<0.0048$. This lies in the exact escape rectangle of Finch §3.4. Consequently the marked parameter set under consideration has $\alpha\le 40000\epsilon^2$. Integrating the vertical width $O(\alpha^{3/2})$ proves the upper bound in (1).

## 3. A uniform set of attracting disks

There is a fixed complex disk $U$ of radius less than $1/4$ and a fixed $\eta>0$ such that for all sufficiently large integers $q$ and every $t\in U$, the parameter
$$
                 c_q(t)=\frac14+\frac{\pi^2}{(q+t)^2}               \tag{2}
$$
satisfies
$$
         f_{c_q(t)}^q\big(\overline{D(0,\eta)}\big)
                                      \subset D(0,\eta/2).
$$

Translate the parabolic point $1/2$ to zero and use [Lavaurs's theorem, Appendix A.3 of Astorg, Buff, Dujardin, Peters and Raissy](https://www.math.univ-toulouse.fr/~buff/Preprints/Wandering/wandering.pdf#page=39). In the original coordinate the limiting maps are $\psi(\phi(z)+\tau)$, where $\phi$ is an attracting Fatou coordinate of $f_{1/4}$ and $\psi$ the entire repelling parametrization. In (2) the phase ranges over all complex numbers as $t$ varies. The sign convention for this translation does not matter. Convergence is locally uniform in $z$ in the parabolic basin and in bounded phase disks, by the theorem for convergent sequences of phases.

The critical point zero is in that basin, and $\phi'(0)=0$ by the translation law. The nonconstant entire function $\psi$ hits zero. Otherwise it omits both preimages of zero as well by $f_{1/4}(\psi(u))=\psi(u+1)$, contradicting Picard. Thus some limiting map fixes zero with derivative zero. Take a sufficiently small closed disk there, a sufficiently small phase disk about this phase, and then use local uniform convergence. We can take $0<\eta<1/16$.

The images $c_q(U)$ are disjoint because the translates $q+U$ are disjoint in a right half-plane. Each contains a disk of radius $\gtrsim q^{-3}$ by (2) and quarter. Every such parameter has $D(c,\eta^2)\subset K_c$ by the first critical step. It has an attracting cycle of period dividing $q$, by the strictly trapping return. Its phase in $D(0,\eta)$ cannot be a fixed point of $f_c$ since both fixed points approach $1/2$.

### The period is exactly $q$

For $c=c_q(t)$ and $|z|\le\eta$, the first iterate is in a small fixed disk about $1/4$. We claim that
$$
                   |f_c^j(z)|>1/8\qquad(1\le j\le q/2).            \tag{3}
$$
We may shrink $\eta$ in the preceding construction. Write first $c^*=1/4+\pi^2/q^2$, $d=\pi/q$, $u_i=x_i(c^*)-1/2$, $\theta_i=\arctan(u_i/d)$.

By the tangent subtraction formula,
$$
      \theta_{i+1}-\theta_i=\arctan\left(\frac{d}{1+u_i}\right).
$$
There is no ambiguity modulo $\pi$ since $u_i\ge-1/2$ and $1+u_i>0$. At $c=1/4$ let $w_i=1/(1/2-x_i(1/4))$. Then $w_0=2$ and $w_{i+1}=w_i+1+1/(w_i-1)$, so $w_i=i+O(\log(i+2))$. Real monotonicity gives $u_i\ge-1/w_i$. Thus each angle step is at most $d(1+C/(i+1))$. Starting at $-\pi/2+O(d)$ gives
$$
                 u_i^+\le C\log(q)/q^2 \qquad(0\le i\le q/2).
$$
In particular $\prod_{i=1}^{\lfloor q/2\rfloor}(1+u_i^+)$ is bounded. Subtract the recursions at $c^*$ and $1/4$ to get
$$
               0\le x_i(c^*)-x_i(1/4)\le C i/q^2
                            \qquad(1\le i\le q/2).
$$
Here each propagated difference has factor $x_i(c^*)+x_i(1/4)\le1+u_i^+$. Since $x_i(1/4)\ge1/4$ from the first step, the derivative products satisfy
$$
        \prod_{i=h}^{j-1}2x_i(c^*)\asymp
        \prod_{i=h}^{j-1}2x_i(1/4)\asymp(h/j)^2
                         \qquad(1\le h\le j\le q/2).               \tag{4}
$$
For the last estimate, $\log(1-2/w_i)=-2/i+O(\log(i+2)/i^2)$.

For $|c-c^*|\le C_0/q^3$ with $C_0$ fixed put $e_i=f_c^i(z)-x_i(c^*)$. We have $e_1=z^2+c-c^*$ and
$$
                e_{i+1}=2x_i(c^*)e_i+e_i^2+c-c^* .
$$
Using (4) to propagate the errors gives
$$
 |e_j|\le Cj^{-2}\left(|z|^2+j^3/q^3+
             \sum_{i=1}^{j-1}i^2|e_i|^2\right)
        \le 2C\left(\frac{|z|^2}{j^2}+\frac j{q^3}\right).
$$
Indeed the second bound for $i<j$ makes the sum at most $C'(|z|^4+j^5/q^6)$. Take $\eta$ small, then $q$ large, to close the induction. We can take $C_0$ before shrinking $\eta$ since the phase has already been chosen and $U$ may be kept within one unit of it.

This proves (3). A proper divisor of $q$ would give a return to $D(0,\eta)$ by time $q/2$, which (3) excludes. Thus $c_q(U)\subset H_q$, in particular outside $\overline\Omega$ by disjointness and openness of the two attracting loci.

For $c=c_q(t)$ and $1\le j\le q/2$, the map $f_c^{j-1}$ is univalent on $D(c,\eta^2)$ since all intermediate disks or their images lie in $\operatorname{Re}z>1/8$ by the same estimates. Its derivative at $c$ has modulus comparable to $j^{-2}$ by (4) and the bound $\sum_{i\le q/2}|e_i|=O(q^{-1})$ for $z=0$. The image lies in $K_c$. Koebe's quarter theorem therefore gives a uniform $b>0$ with
$$
             D\big(x_j(c),b/j^2\big)\subset K_c .                 \tag{5}
$$

## 4. Fitting the mark for many periods

Take a large fixed $A$ and real $y\in[A/\epsilon,2A/\epsilon]$. Write $c^*(y)=1/4+\pi^2/y^2$. Use integers $1/(2\epsilon)\le j\le 2/\epsilon$ and the real quantities
$$
              D_j(y)=x_j(c^*(y))-c^*(y)/s .
$$
All constants below can be taken independent of $A$ once $A$ is large. The real estimates above hold with $y$ in place of $q$ and up to time $y/2$, using no integrality. In particular
$$
 \partial_c x_j(c^*(y))=\sum_{h=1}^j\prod_{i=h}^{j-1}2x_i(c^*(y))\asymp j
 \quad\Longrightarrow\quad -D'_j(y)\asymp j/y^3\asymp\epsilon^2/A^3 .
$$
Also
$$
 \begin{split}
 x_j(c^*(y))-1/2&=-1/j+O\big(\log(j+2)/j^2+j/y^2\big),\\
 D_j(y)&=\epsilon-1/j+O\big(\epsilon^2\log(1/\epsilon)+\epsilon/A^2\big),\\
 D_{j+1}(y)-D_j(y)&=\big(x_j(c^*(y))-1/2\big)^2+\pi^2/y^2\asymp\epsilon^2.
 \end{split}
$$
At the left endpoint $y=A/\epsilon$, the $D_j$ run from below $-\epsilon/2$ to above $\epsilon/4$. Each decreases by at least $b_1\epsilon/A^2$ over the $y$ interval, for a fixed $b_1>0$. So at least $b_2/(A^2\epsilon)$ distinct indices have $0<D_j(A/\epsilon)<b_1\epsilon/A^2$ for small $\epsilon$, and each gives a zero $y_j$ in the interval. The zeros are separated by $\gtrsim A^3$ by the increment and derivative bounds.

Round each $y_j$ to a nearest integer $q$. The resulting periods are distinct. Uniformly for $t\in U$, take $c=c_q(t)$. The complex error bound at $z=0$ and the real parameter derivative bound on the rounding interval give
$$
 \left|x_j(c)-c/s\right|
      \le C j/q^3
      \le C'/(A^3 j^2).
$$
Here $j\le q/2$ and both constants are independent of $A$. Choose $A$ large enough that this is less than $b/j^2$ in (5). Then $c_q(U)\subset E_s\cap H_q$ for every period just chosen. These disjoint parameter regions lie in $B_+$ for $\epsilon$ small. Summing the disk areas gives $\gtrsim\epsilon^{-1}\epsilon^6=\epsilon^5$, proving (1).

The estimate localizes a portion of the new area. It gives neither its leading coefficient nor an identity for the area of $E_1$. No aspect of this argument has been formalized here.
