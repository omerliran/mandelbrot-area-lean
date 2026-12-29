# Simultaneous angular transport over the rationals

Informal proof, 29 December 2026. We turn [DyadicLabels](DyadicLabels.md) into a residue formula over an **unfactored** integer polynomial. The calculation uses no isolated roots, decisions on individual coordinates or conjugation of algebraic numbers. It reproduces the signed products themselves with summable errors. The dimension of the algebra still grows exponentially and the resulting limit has no finite evaluation here.

Let $m\ge3$, $D=2^m$, $L=D/2$, $P_0=X$, $P_{j+1}=P_j^2+X$ and
$$
 R=(P_m+P_{m-1})/X,\qquad \mathcal A=\mathbb Q(i)[X]/(R).
$$
The polynomial $R$ is monic of degree $D-1$, Eisenstein at $2$ since $P_j\equiv\sum_{k=0}^j X^{2^k}$ modulo $2$ and $R(0)=2$. It remains irreducible over $\mathbb Q(i)$ by odd degree. A field trace cannot simply pick out the $L$ desired roots. For the proof only, extend scalars to $\mathbb C$ and use the supremum norm on evaluations at the $D-1$ distinct roots. Call the desired roots $x_j=\Psi(e(j/D))$ for $j$ odd, $e(t)=\exp(2\pi i t)$.

## 1. Separating the two choices of fixed point

At each root $P_m=-P_{m-1}$ is fixed and all orbit entries have modulus at most two. Set
$$
 u=2P_m-1,\quad
 \chi=\frac{(1+u/8)^N}{(1+u/8)^N+(1-u/8)^N},\qquad N=(m+1)^9 .
$$
The reference value $\chi_*=\mathbf1_{\Re u>0}$ picks the desired roots by [DyadicGrid (1)](DyadicGrid.md). We have $u^2=1-4X$, $|u|\le5$ and $|\Re u|\ge c_0/m^2$ at every root. Indeed the proof of [DyadicGrid (6)](DyadicGrid.md#3-a-barrier-near-the-cusp) excludes its escape channel on $M$, and (7) there applies to every root. Thus comparing the squared moduli of $1\pm u/8$ gives
$$
                  \|\chi-\chi_*\|_\infty\le C\exp(-c_1 m^7).       \tag{1}
$$
All constants here are independent of $m$.

For $b=\lceil6\log_2(m+1)\rceil$ use
$$
              H_0=1,\quad H_{k+1}=(H_k+w/H_k)/2,\qquad p=H_b .
$$
For $|w-1|\le3/4$, write $v=\sqrt w$ with $\Re v\ge1/2$. The quotient $(H_k-v)/(H_k+v)$ is $((1-v)/(1+v))^{2^k}$ and $|(1-v)/(1+v)|=|1-w|/|1+v|^2\le1/3$. All divisions are valid and
$$
                        |p(w)-v|\le C\,3^{-(m+1)^6}.               \tag{2}
$$

## 2. The simultaneous calculation

The reference calculation uses $\chi_*$ and exact principal roots. The actual calculation uses only $\chi,p$. Start with
$$
 C=\chi X,\qquad Z_i=\chi P_{\min(i,m)}+1-\chi\quad(0\le i\le2m),
                \qquad B=Z_m,\quad T=64+B.
$$
Keep $C,B,T$ fixed. In the reference calculation every desired coordinate follows [DyadicLabels](DyadicLabels.md). Every other coordinate uses the regular orbit of $1$ under $z\mapsto z^2$ with $C=0$. Its label is zero.

For a list $Z_0,\ldots,Z_q$ take a step by placing $Z_q^{\rm new}$ at the next mesh point and computing successively down to $i=0$
$$
      Z_i^{\rm new}=Z_i^{\rm old}\,
                  p\left(\frac{Z_{i+1}^{\rm new}-C}{(Z_i^{\rm old})^2}\right).
                                                                     \tag{3}
$$
First, with $q=2m$, transport from $B$ to $T$ in $4096m$ equal steps. At $T$ compute
$$
        U=8p((T-C)/64),\qquad J_q=Z_{q-1}/U,\qquad
            E_q=(1+J_q)/2,\quad O_q=(1-J_q)/2.
$$
Save $E_q,O_q$. If $q=1$ stop. Otherwise discard the last entry and return the new top to $T$ through
$$
        Z_{q-1},\quad 8J_q,\quad 8E_q+8iO_q,\quad 8,\quad64,\quad T
$$
in $512$ equal steps per segment. Repeat with $q$ decreased by one.

In the reference system $J_q$ is an exact sign. All paths then agree with [the two digit paths](DyadicLabels.md#4-removing-one-digit), with a constant segment allowed. In particular $O_m,\ldots,O_1$ give the bits of the desired index $j$ starting with its least significant bit. The first mesh size is at most $1/(4m)$ divided by sixteen. On the later paths it is at most $56/512<3/16$. Thus [the Koebe bound](DyadicLabels.md#3-continuing-every-inverse-with-one-sign-rule) bounds the absolute change in each continued logarithm by $1/4$. The input of (3) has distance at most $e^{1/2}-1<2/3$ from one, and the principal root gives the desired branch. Also $|(T-C)/64-1|\le1/16$.

## 3. The phase and the error estimate

Set $\lambda_{m-1}=-1$, $\lambda_{m-2}=i$. In descending order, for $0\le r<m-2$ put
$$
       z=\lambda_{r+1},\qquad
       \lambda_r=\frac{1+z}{2p((2+z+z^{-1})/4)} .
$$
These give $e(2^r/D)$ exactly in the reference system by the positive half-angle formula with inputs in $[1/2,1]$. For $4\le K\mid L$ put
$$
          Z=\prod_{q=1}^m(E_q+\lambda_{m-q}O_q),\qquad
                  \eta=\lambda_{m-\log_2K}.
$$
Thus $Z_*(x_j)=e(j/D)$, $Z_*=1$ elsewhere, and $\eta_*=e(1/K)$.

For all sufficiently large $m$, the rational expressions are defined and
$$
 \|C-C_*\|_\infty+\|Z-Z_*\|_\infty+|\eta-\eta_*|
                    \le\delta_m:=\exp(-(m+1)^4).                     \tag{4}
$$
Here are details to control the divisions. All reference inverse entries have modulus between $\exp(-c_2(m+1))$ and $70$ for an absolute $c_2$. The upper bound follows by taking roots. On inactive coordinates the power map has positive reference entries between one and 65 throughout. On active coordinates let $\epsilon=5^{-2m}/4$. An orbit starting at $|z|\le\epsilon$ stays within $5^i\epsilon^2$ of $P_i$ after $i+1$ steps through $i=2m$, by induction. If $|P_i|\le\epsilon/2$, the iterate $f^{i+1}$ would take the disk into itself, contradicting the eventual fixed value $\beta$ of the orbit of zero. Thus the initial entries obey the lower bound. During the first segment each continuous logarithm changes by at most $1024m$ in absolute value. During digit extraction any entry of modulus at most $\epsilon$ would have a forward image within one of a bounded orbit value, contradicting the top modulus greater than five.

After the initial filter there are $O(m^2)$ arithmetic and square-root operations treating each $p$ as one operation. All reference values are bounded, and denominators are bounded below in modulus by $\exp(-O(m))$. In neighborhoods of radius $\exp(-c_3(m+1))$ for sufficiently large fixed $c_3$, the exact operations have Lipschitz bounds $\exp(O(m))$ by the elementary product and quotient estimates. Square-root inputs stay within $3/4$ of one. Thus the error at each operation is bounded by this Lipschitz factor times the largest preceding error, plus (2) at a root operation. By induction the total error is bounded by
$$
                  \exp(-c_4 m^6+O(m^3)),
$$
which stays inside the chosen neighborhoods for large $m$ and proves (4). A nonzero denominator on all roots is a unit, invertible by the extended Euclidean algorithm. For a total sequence assign zero output if a division fails at an initial depth.

## 4. One trace for the signed products

Use two copies of $\mathcal A$ in $\mathcal A\otimes_{\mathbb Q(i)}\mathcal A$ with subscripts $1,2$. Take the ordinary trace of multiplication
$$
 T_{m,K}=\operatorname{Tr}
  \left[C_1C_2\prod_{r=0}^{m-2}
                      \left(1+\left(\frac{\eta}{Z_1Z_2}\right)^{2^r}\right)\right].
                                                                    \tag{5}
$$
If $G(X,Y)$ represents the bracket in degrees $<D-1$ separately, this trace is the coefficient of $X^{-1}Y^{-1}$ at infinity in
$$
                 G(X,Y)\frac{R'(X)R'(Y)}{R(X)R(Y)} .
$$
Indeed expand each logarithmic derivative by partial fractions. Equivalently the trace in (5) equals $\sum_{r=0}^{L-1}\eta^r (\operatorname{Tr}_{\mathcal A}(C Z^{-r}))^2$ by the tensor product rule. The construction up to this trace costs $O(m^2\log(m+1))$ algebra operations counting inversion as one, by (2) and repeated squaring. The dimensions of these algebras and the sizes of their rational coefficients are separate costs.

On a pair of desired roots $x_j,x_k$ the reference product is $\sum_{p=0}^{L-1}v^p$, $v=e(1/K-(j+k)/D)$, $v^L=1$. It equals $L$ if $j+k=D/K\bmod D$, zero otherwise. The other pairs vanish by the factors $C$. By conjugation $x_{-j}=\overline{x_j}$, so
$$
              T_{m,K}^*=L\sum_{j\ \mathrm{odd}}
                                  \overline{x_j}\,x_{j+D/K}.
$$
At the perturbed inputs the product polynomial has size $O(L)$ and derivative $O(L^2)$ since $|v|\le1+O(\delta_m)$. The trace error is $O(L^4\delta_m)$ by (4) after summing over pairs. Now set
$$
             b_{m,K}=\frac{\Im T_{m,K}}{L^2\Im\eta}\in\mathbb Q.
$$
Since $\Im\eta_*\gtrsim1/K$ and $|T_{m,K}^*|=O(L^2)$, this differs by $O(L^3\delta_m)$ from the signed expression in [DyadicGrid (15)](DyadicGrid.md#6-consecutive-polygons-and-a-single-depth-sum) multiplied by $(2\pi/K)/\sin(2\pi/K)$. The error is summable uniformly in $K$. This proves
$$
     \boxed{\displaystyle
       \lim_{m\to\infty} b_{m,2^{\lfloor m/2\rfloor}}=\frac{|M|}{\pi},\qquad
       \lim_{N\to\infty}\frac1N\sum_{m=N}^{2N-1}
            \left|b_{m,L}-\frac{|M|}{\pi}\right|=0 .}
$$
Start the first sequence at $m=4$. The error estimate compares the trace with the finite signed products. It says nothing about the convergence rate of those products to the area.
