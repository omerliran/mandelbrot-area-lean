# A single matching of algebraic units at target three

1 January 2027. Informal proof. Use $P_0(c)=c$, $P_{j+1}(c)=P_j(c)^2+c$, and
$$
       P=P_n,\quad Q=P_{n+1},\quad N=2^{n+1},\qquad
       dm=dA/\pi,\quad a=m(M).
$$
Use the [inverse labels](PolarRoots.md) for $Q$, so the index of the polynomial there is now $n+1$. Take any real $r>2$, and write
$$
                Q(x_j)=r,\qquad b_j=P(x_j), \qquad j\bmod N.
$$
Label the positive inverse near large positive infinity by zero and continue around the target circle in the positive direction to obtain the successive labels. Put $E_{ij}=(b_i+b_j)^4$.

**Result.** For $N\ge8$ the following uses each selected root just once. All pairs are unordered.
$$
 \boxed{\displaystyle
 |M|=\frac1{24}\lim_n\Im\sum_{l=0}^{N/8-1}
 \left(E_{8l+3,5-8l}+E_{8l+2,-1-8l}+E_{8l+1,6-8l}\right).}           \tag{1}
$$
At $r=3$ or any integer $r>2$ these are fourth powers of algebraic units. Indeed for distinct labels
$$
                 \frac1{b_i+b_j}
                     =-\frac{P(x_i)-P(x_j)}{x_i-x_j},                 \tag{2}
$$
since $Q=P^2+c$. The right side is an integer polynomial in the two algebraic integers. The list in (1) uses exactly the labels in classes $1,2,3,5,6,7$ modulo eight. A [product version](UnitPhase.md) gives a single unit of modulus one in a different limit.

## 1. The two signs

Use $g(c)=\sqrt{r-c}$ with positive real part on the disk of radius $r$. Then
$$
                        b_j=(-1)^j g(x_j).
$$
Indeed along the positive target ray at $u\ge r$ each root over $u$ has modulus less than $u$ by strict escape starting at $|c|\ge u$. Thus the square root varies continuously and its sign is fixed by the asymptotic at infinity. Conjugation of labels at $r$ is $j\mapsto -j$. Define for $e=\pm1$
$$
         L_e(c,d)=\Im\left(g(c)+e\,\overline{g(d)}\right)^4 .
$$
It vanishes on $c=d$. For an index gap $h$ the weight for the pair $(j,h-j)$ is
$$
                   \Im E_{j,h-j}=L_{(-1)^h}(x_j,x_{j-h}).
$$
Write
$$
           q(r)=\int_M\frac{r-\Re c}{|r-c|}\,dm(c).
$$
For either sign, including the one which does not represent a gap of one, we have
$$
              \lim_n\sum_j L_e(x_j,x_{j-1})
                        =12\pi\big(a+e q(r)\big).                  \tag{3}
$$
Indeed expand the fourth power at $(x_j,\bar x_{j-1})$ and subtract its value at $(x_j,\bar x_j)$ before taking imaginary parts. The latter value is real. Apply [PolarRoots (2)](PolarRoots.md) to each of the separated products, shifting the summation index by one. The resulting integrand after dividing by $2\pi$ is
$$
 12e\,\big(g(c)+e\overline{g(c)}\big)^2|g'(c)|^2
                 =6\left(1+e\,\frac{r-\Re c}{|r-c|}\right).
$$
This proves (3). The two densities are nonnegative. For $r>2$ they both have positive integrals, since $M$ contains a disk about zero.

## 2. Skipping labels

For either sign, replace the full set of labels by any cyclic subsequence whose maximum forward gap is bounded by a constant independent of $n$. The limit in (3) is unchanged when the predecessor is taken in the subsequence. To see this, fix a disk of radius strictly between $2$ and $r$ containing every $x_j$ for large $n$. On this disk the mixed second derivatives of $L_e$ are uniformly bounded. Since $L_e(z,z)=0$, integration on a rectangle gives
$$
 |L_e(z,u)-L_e(z,y)-L_e(y,u)|\le C_r |z-y|\,|u-y|.
$$
Consequently replacing a jump of bounded length by all its successive edges incurs an error bounded by a constant times the sum of their squared Euclidean lengths. This follows by splitting off one edge at a time and applying Cauchy–Schwarz. On summing it is $o(1)$ by [PolarRoots (5)](PolarRoots.md#3-more-than-one-circuit).

For the plus sign keep just the indices congruent to $3$ modulo eight. The gaps are eight, so the first pair in (1) represents exactly the required contribution. For the minus sign keep the indices congruent to $1$ or $2$ modulo eight. The predecessors of $8l+2$ and $8l+1$ are $8l+1$ and $8l-6$ respectively. Both gaps are odd, giving the other two pairs. The two terms $q(r)$ in (3) cancel. This proves (1).

## 3. The complete trace

The sum over **all** unordered pairs is exactly
$$
    \sum_{i<j} E_{ij}
       =(N-8)N(r^2+r+1/2)+3N^2(r+1/2)^2.
$$
Indeed $\sum b_i=0$ as the $b_i$ are all the roots of $P(r-z^2)-z$, up to leading coefficient. They are distinct by $x_i=r-b_i^2$. Also $\sum b_i^2=N(r+1/2)$ and $\sum b_i^4=N(r^2+r+1/2)$ by the first two Newton sums for $Q$. Expanding the fourth powers gives the assertion. Thus even though this complete trace is elementary, its imaginary part is identically zero.
