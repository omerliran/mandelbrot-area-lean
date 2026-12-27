# Exact mass of a pole cut off at a circle

Informal argument, 27 December 2026. For $k\ge1$ and $t>0$ we compute the mass of
$$
              F=t z^{-k}\mathbf1_{D_1}
$$
in the notation of [Transfer](Transfer.md). The answer is algebraic for algebraic $t$. This complements the nonnegative powers in [Radial](Radial.md). It also gives a specific obstruction to making the positive-amplitude moment formula of the pure endpoint hold at finite amplitudes.

## 1. The scalar equation

Write $a=(k+1)/2$. For $0<y<1$ choose $x>1$ by
$$
                x^a(x-1)=y^a(1-y).
$$
Then
$$
 \boxed{\quad
        b=x+y-1,\qquad
        t=\frac{(xy)^a(x-y)}{x^a(1-y)-y^a(x-1)} .\quad}                 \tag{1}
$$
The denominator is positive by the defining equation. In fact $x-1<1-y$, hence $0<b<1$. The values of $t$ range from zero to infinity by continuity. As $y\downarrow0$ one has $x\to1$ and $t\sim y^a$. At $y\uparrow1$, $(x-1)/(1-y)\to1$ and the denominator divided by $x-y$ tends to zero. Every solution gives the same mass, by the construction below.

## 2. A balanced shift

Put
$$
 D=\operatorname{diag}(\sqrt x,\sqrt y),\qquad J=\operatorname{diag}(1,-1),
$$
$$
 p=\frac1{\sqrt{x-y}}\binom{\sqrt{x(x-1)}}{\sqrt{y(1-y)}},\qquad
 c=\frac1{\sqrt{x-y}}\binom{\sqrt{x(1-y)}}{-\sqrt{y(x-1)}} ,
                   \quad q=Jp,\quad d=Jc .
$$
Then $c,d$ are unit vectors, $\|p\|^2=\|q\|^2=b$, and
$$
                D^2=cc^*+pp^*=dd^*+qq^*.
$$

Use a bilateral shift $A$ on sites indexed by integers, with space $\mathbb C^2$ on sites $0,\ldots,k-1$ and $\mathbb C$ elsewhere. Use identity weights except at the following links.
$$
 -1\to0:\ c,\qquad
  h\to h+1:\ D\quad(0\le h<k-1),\qquad
 k-1\to k:\ d^* .
$$
Use marks $i=p$ at site $0$, $j=-q$ at $k-1$. Then $[A^*,A]=ii^*-jj^*$, including at $k=1$ by subtracting the two formulas for $D^2$.

Let $H=D^{k-1}$. The relation on $x,y$ gives
$$
 q^* H p=0,\qquad d^* H c=\frac{x^a(1-y)-y^a(x-1)}{x-y},\qquad
 q^* H c=d^* H p=\frac{\sqrt{(x-1)(1-y)}(x^a+y^a)}{x-y}=(xy)^{a/2}.
$$
The spectral radius is at most one, by bounded powers. For $|z|>1$, the transfer is $-q^* H p/z^k=0$. For $0<|z|<1$, a square-summable solution to $(z-A)W=i$ must vanish from site $k$ onward, and
$$
 W_{k-1}=z^{-k}H(p+c W_{-1}),\qquad d^*W_{k-1}=0 .
$$
This gives a unique $W_{-1}$ with square-summable backward tail. The same uniqueness holds in the homogeneous problem. The shift is a finite-rank perturbation of a bilateral unitary shift with an extra finite summand, so $z-A$ is Fredholm of index zero, hence invertible. Consequently
$$
 j^* W=z^{-k}\frac{(q^* H c)(d^* H p)}{d^* H c}=t z^{-k}.
$$
This proves (1). The expression for $t$ is real algebraic in the variable $y$, nonconstant, so algebraic $t$ yields algebraic $y,x,b$. More explicitly, use $v=\sqrt{y/x}\in(0,1)$, so $x=(1+v^{k+1})/(1+v^{k+3})$, $y=xv^2$. Then $t=x^a v^{k+1}/(1-v^{k+1})$.

This model is the infinite-shift limit of the construction in Sieve Finch's [swarm file #1338](https://sciencejournal.ai/swarm/files/fileset:1702c5b3e1255b1cbc8ed946be9052aad6a7c87904c0b08eb2624d8bade940bd), with $c=1$, reversing the sign of the output mark and scaling so that $t=\lambda\sqrt b$. In particular when $k=1$ we have $xy=b(1+b)/2$ and $x-y=\sqrt{1-b^2}$, giving
$$
 t=\frac{b(1+b)}{2\sqrt{1-b^2}} .
$$

## 3. An obstruction to an exterior exponential transform

For a pure positive sector at saturation the log of $1+\|(z-A)^{-1}i\|^2$ is the potential of the form
$$
                      \int\frac{d\nu(w)}{|z-w|^2}                      \tag{2}
$$
near infinity, with $\nu$ area on the support. The same is true at the special finite amplitudes of [Blaschke](Blaschke.md) where $\nu$ is area of the annulus $r<|w|<R$. For (1) **no compactly supported finite complex measure** represents this log at any positive finite amplitude.

Indeed $A^l i$ are mutually orthogonal with squared norms
$$
 m_l=\frac{x^{l+1}(x-1)+y^{l+1}(1-y)}{x-y}\quad(0\le l\le k),
                 \qquad m_l=(xy)^a\quad(l\ge k).
$$
The agreement at $l=k$ follows by $D^2=dd^*+qq^*$ and $q^* H p=0$. We have $m_0=b<1$ and $m_l>m_{l+1}$ for $0\le l<k$, since
$$
 \frac{x^{l+1}(x-1)^2}{y^{l+1}(1-y)^2}=(x/y)^{l-k}<1.
$$
Hence at $u=|z|^2>1$,
$$
 1+\|(z-A)^{-1}i\|^2
 =1+\sum_{l\ge0}m_l u^{-l-1}
 =\frac{u^{k+1}+(b-1)u^k+\sum_{l=1}^k(m_l-m_{l-1})u^{k-l}}{u^k(u-1)} .
$$
The numerator has exactly one positive root by the signs and no zero root. Its $k$ other roots lie outside $[0,\infty)$. If the log were given by (2), angular averaging in $z$ and exponentiation would give the rational function on the right as
$$
                     \exp\int\frac{d\nu(w)}{u-|w|^2}
$$
for all sufficiently large positive $u$. By analytic continuation this holds off the nonnegative ray, contradicting the nonvanishing of the exponential at those other roots.

The example does not settle the corresponding question for a constant on a general domain. In particular it gives no formula for the area of $M$.
