# Two linear involutions on a single polynomial fiber

1 January 2027. Informal proof. Write $P_0(c)=c$, $P_{n+1}=P_n^2+c$, $P=P_n$, $Q=P_{n+1}$ and $N=2^{n+1}$. Use $n\ge1$ and $dm=dA/\pi$. Take $r>2$ real. This calculation needs no cyclic ordering and no choice of an inverse branch at infinity.

Let $x_i$ be all the roots of $Q=r$ in any order, and $b_i=P(x_i)$. They are distinct as $x_i=r-b_i^2$ and all critical values of $Q$ have modulus at most two. On lists of values $v\in\mathbb C^N$ define two **complex linear** maps.
* $J$ permutes the entries by conjugation of the nodes $b_i$.
* $T$ takes the interpolation polynomial $h$, of degree below $N$ and with $h(b_i)=v_i$, and returns the values $h(-b_i)$.

Both are involutions. Their individual traces are $2$ and $0$, respectively. For $T$ this follows in the monomial basis. For $J$ use the two real roots over $r$ from the labels at infinity and the absence of collisions along the positive target ray. Then
$$
 \boxed{\displaystyle
   \frac{|M|}{\pi}=-\lim_n 4r^2\operatorname{Tr}(TJ)
   \qquad(r=r_n\to\infty,\ \log r=o(N)).}                            \tag{1}
$$
The product also has the same trace as its inverse because $J$ conjugates $TJ$ to $JT$.

## 1. Mark reflection

The monic polynomial of the $b_i$ is $L(B)=P(r-B^2)-B$. It has $L(-b_i)=2b_i$ and $L'(b_i)=-Q'(x_i)$. All sums $b_i+b_j$ are nonzero since equal squares of two marks force equal roots, and $b_i=0$ would give $x_i=r$ with $P(r)=0$. Lagrange interpolation gives
$$
         T_{ij}=\frac{2b_i}{(b_i+b_j)Q'(x_j)}.
$$
This also proves a matrix identity for the same [algebraic units](UnitMatch.md) as in the matching formula. With
$$
               C_{ij}=\frac1{b_i+b_j},\qquad
               D_{ii}=\frac{2b_i}{Q'(x_i)}
$$
and $D$ diagonal, $T$ is similar to $DC$ by conjugation with $\operatorname{diag}(Q'(x_i))$. Thus
$$
          (DC)^2=I,\qquad
     -\operatorname{Tr}(TJ)=
             \sum_i\frac{2b_i}{b_i+\bar b_i}\,\frac1{Q'(x_i)}.          \tag{2}
$$
For the trace, sum $T_{i,j}$ with $i$ the conjugate label of $j$. This puts $2\bar b_j$ in the numerator, so the minus sign comes from
$
        \frac{2\bar b_j}{b_j+\bar b_j}
            =2-\frac{2b_j}{b_j+\bar b_j},\qquad
              \sum_j 1/Q'(x_j)=0
$
by partial fractions at infinity. In particular $\operatorname{Tr}((DC)J)=-\operatorname{Tr}(TJ)$.

## 2. A compactly supported interpolation formula

For every smooth compactly supported $H$,
$$
             \sum_i\frac{H(x_i)}{Q'(x_i)}
                   =\int_{\mathbb C}
                         \frac{\bar\partial H(c)}{r-Q(c)}\,dm(c).      \tag{3}
$$
This is Green's formula on the complement of small disks about the simple poles, or the distributional derivative of $H/(Q-r)$. Every singularity is absolutely integrable.

On the disk of radius four and for all large $r$, set
$$
      g(c)=\sqrt{1-c/r},\qquad
      B(c)=\frac{2 g(c)}{g(c)+\overline{g(c)}} ,
$$
using the square root near one. The escape bound $|Q(c)|\ge2(|c|/2)^N$ for $|c|\ge2$ and $\log r=o(N)$ ensure all roots lie inside the disk of radius three eventually. At a root, $b_i$ is one of the two signs of $\sqrt r\,g(x_i)$, so $B(x_i)=2b_i/(b_i+\bar b_i)$. Differentiate to obtain
$$
          4r\,\bar\partial B
             =\frac{4g}{\bar g(g+\bar g)^2}\longrightarrow1
$$
uniformly on the disk. Use $H=\chi B$ in (3), with $\chi$ smooth, supported inside the disk of radius four and identically one on the disk of radius three. The derivative of $\chi$ contributes $O(r^2(2/3)^N)=o(1)$ after the scaling in (1).

It remains to pass to the limit in the integral with factor $r/(r-Q)$. In fact
$$
          \frac{r}{r-Q}\longrightarrow\mathbf1_M
                        \quad\text{in local }L^1(dm).                \tag{4}
$$
Pointwise convergence follows from the escape rate and boundedness on $M$. Away from $|Q/r-1|<1/4$ the factor is bounded. On the target disk $|u-1|<1/2$ the sum of squared inverse derivatives of $Q/r$ is subharmonic for $r>4$. Its integral tends to zero by change of variables, since the preimages are uniformly bounded and their indicators tend pointwise to zero. Hence the sum tends uniformly to zero on the smaller disk by the submean bound. Integrating there against the fixed integrable kernel $1/|1-u|$ proves (4). Combining (2)–(4) gives (1).

## 3. A finite check and the remaining entry

An exact comparison works at every degree. Let $R$ denote the diagonal matrix of the $b_i$ and let $\mathbf b$ be their column. Then
$$
           RT+TR=2\mathbf b\,(1/Q'(x_j))_j^{\mathsf T}
$$
with the second factor written as a row. Multiplying by $J$ gives
$$
           R(TJ)+(TJ)\bar R=2\mathbf b\,(1/Q'(\bar x_j))_j^{\mathsf T}.
$$
The diagonal of this last identity reproduces (2) on division by $b_i+\bar b_i$. Before multiplication by $J$ the right side has trace zero by partial fractions with numerator $P$. After multiplication, the two labels are paired by conjugation. The individual traces and the rank-one identity have left us with the same mixed sum in (2).
