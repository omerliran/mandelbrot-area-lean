# What cancels in the orbit of a root sum

Informal argument, December 27. Use $a=|M|/\pi$, $P_0(z)=z$, $P_{j+1}=P_j^2+z$, $D=2^m$, $d=D/2$. Start at the real target $-R$ with $R>2$. Write $J_0=\sum_{P_m(x)=-R}|x|^2$. This is the same statistic as in the [shifted comparison](CollisionDeterminant.md) with negative targets. In that comparison one subtracts the values for two different radii.

Continue the algebraic germ of $J_0$ once counterclockwise around the target circle of radius $R$, continuing the conjugate labels as holomorphic roots too. Call the returned value $J_1$, and repeat to obtain $J_k$, periodic in $k$ with period dividing $d$. Put $\delta=e^{2\pi i/d}$. When $R=D^2$ put $Y_k=J_k/(D R^{2/D})$. I obtain
$$
 \boxed{\begin{aligned}
  J_1-J_0 &\longrightarrow 4\pi i\,a,\\
  \prod_{k=0}^{d-1}\frac{Y_{k+1}-Y_k}{\delta^k(\delta-1)}
        &=1+O(1/D),\\
  \mathcal D_m(\xi)=\prod_{k=0}^{d-1}
           \left(Y_0+\frac{\xi}{d}-Y_k\right)
        &\longrightarrow e^{\xi/a}-1 .
 \end{aligned}}                                                       \tag{1}
$$
The last limit is locally uniform on the entire complex plane. In particular
$$
                 \prod_{k=1}^{d-1}\frac{Y_0-Y_k}{1-\delta^k}
                    \longrightarrow \frac1a .                       \tag{2}
$$
The first and third conclusions hold even for **fixed** $R>2$, with a change of normalization in the third. The second shows an exact constant in the limit, with a loss of the desired factor by cancellation. In §5 we test a way to use two different target radii to evaluate the last line of (1). Those comparisons can be evaluated, but their effective inputs depend on $a$. An independent evaluation at just one fixed positive rational $\xi$ would give $a=\xi/\log(1+\lim\mathcal D_m(\xi))$.

## 1. Which products?

There are no real roots here. On the real interval $[-2,\infty)$ all iterates are at least $-2$, and to the left of that interval $P_m$ is positive for $m\ge1$. All roots are simple since all critical values have modulus at most two, by the [connected sublevel argument](UnitLogs.md).

One can isolate the matched contributions with a polynomial. With $x_i$ the roots at $-R$, consider
$$
              U_h(X)=\prod_{i<j}(X-(x_i+h)(x_j+h)).
$$
For real $h$ every conjugate pair contributes one positive real root. A different pair gives a real root for at most one $h$. Indeed if both the sum and the product are real, the two roots of the corresponding real quadratic must be conjugates. Thus among $h=0,\ldots,\binom D2$ one can take any for which $U_h$ has just $d$ real roots with multiplicities. If their sum is $T$ then $J_0=2T-2h\sum_i x_i-D h^2$. The coefficients of $U_h$ are symmetric in the input list.

There is still a large choice of algebraic branches. Over $\mathbb C(t)$ the germ $J_0$ for target $t$ near $-R$ has degree $(D-1)!!$. Indeed [the permutation calculation](Spirals.md#1-the-branch-permutations-and-one-distinguished-branch) gives $S_D$. Each complete matching contributes twice the sum of the products on its edges. Two different matchings as germs cannot give the same sum. Swap the labels of an edge $ij$ present only in the first. This leaves the first invariant and changes the second by $\pm 2(x_i-x_j)(x_k-x_l)$ where $k,l$ were the partners of $i,j$ in the second. The degree statement concerns functions of the target. There is no assertion on degrees at individual inputs.

## 2. The shorter orbit and its Fourier coefficients

Take $R\ge R_0>2$, $\log R=o(D)$ and $r=(R/2)^{1/D}$. Write the inverse exterior map of $\{|P_m|\le2\}$ as
$$
 f_m(w)=s\left(w+c_0+\sum_{n\ge1}c_n w^{-n}\right),\qquad
 s=2^{1/D},\qquad P_m(f_m(w))=2 w^D .
$$
These sublevels decrease to $M$. The leading coefficient tends to one and the remaining coefficients are real. Write $\Psi(w)=w+b_0+\sum_{n\ge1} b_n w^{-n}$ for the inverse map for $M$. Then
$$
                   \sum_{n\ge1}n(c_n-b_n)^2\to0,\qquad
                   \sum_{n\ge1}n b_n^2=1-a .                        \tag{3}
$$
Indeed the leading Laurent terms of the inverse of $P_m^{1/D}$ agree with those of $\Psi$ to every fixed order eventually by $P_{m+1}=P_m^2+z$. The extra rescaling by $s$ tends to one. The norms converge by the area formula and continuity from above, giving strong convergence.

Let $\omega=e^{2\pi i/D}$, $\eta=e^{\pi i/D}$. Number the roots by
$$
                     x_j=f_m(r\eta\omega^j).
$$
Conjugation changes $j$ to $-1-j$. Each circuit advances both indices by one. Hence
$$
          J_k=\sum_{j=0}^{D-1}x_{j+2k}\overline{x_j}.
$$
With $c_{-1}=1$, group terms of the Laurent series by their indices modulo $D$ and set
$$
 B_n=s\sum_{l\ge0}(-1)^l c_{n+lD}r^{-n-lD},\qquad -1\le n\le D-2 .
$$
The $B_n$ are real. In particular $B_{-1}=D^{-1}\sum_j x_j/(\eta\omega^j)$ is available from the list. Write $A=R^{1/D}$. We have
$$
  |B_{-1}/A-1|=O(1/(R\sqrt D)),\qquad
  \sum_{n=1}^{D-2}n|B_n-s c_n r^{-n}|^2
        \le \frac{C}{R^2}\sum_{n\ge D}n c_n^2 .                     \tag{4}
$$
For the first bound use $|c_j|\le 1/\sqrt j$ for $j>0$. The second follows from Cauchy–Schwarz using $r^{-D}=2/R$ and $n\le n+lD$. Take $L=B_{-1}^2$ for general $R$ and allow $L=A^2$ for $R=D^2$. With $p_n=B_n^2/L$, $p=p_{-1}$, Fourier orthogonality gives
$$
 \begin{aligned}
           Y_k&=J_k/(D L)=h(\delta^k),\\
           h(z)&=p z+p_0+\sum_{n=1}^{D-2}p_n z^{-n},\\
       d|p-1|&\to0,\qquad \sum_{n\ge1} n|p_n-b_n^2|\to0,
 \end{aligned}                                                       \tag{5}
$$
extending the list by zero. This uses (3), (4) and dominated convergence for the damped coefficients. In particular $h'(1)\to a$. More generally for each fixed $T$,
$$
          \sup_{|v|\le T}|h'(1+v/d)-a|\to0,                         \tag{6}
$$
since the extra factors on $1\le n\le D-2$ are uniformly bounded there and converge to one for each fixed $n$. Integrating from $1$ to $\delta$ proves the first line of (1).

## 3. Product of successive differences

Here $R=D^2$, $L=A^2$. Put
$$
           F(z)=\sum_{n=1}^{D-2}\frac{p_n}{p}
                 \frac{1-\delta^{-n}}{\delta-1}z^{n+1}.
$$
The individual ratios in (1) are $p(1-F(\delta^{-k}))$. For a polynomial $H$ let $\|H\|_u=\sum_j |[z^j]H|u^j$. Then
$$
       \|F\|_{r^2}\le\frac{1}{p}\sum_{n\ge1} n p_n r^{2n+2}
                       \le 1-a+o(1).
$$
Indeed $|1-\delta^{-n}|\le n|1-\delta|$ and the second estimate in (4) also holds **after multiplying the errors by $r^n$** by the same proof. The right side is strictly below one eventually since $M$ contains a disk. Thus the series $\sum_{l\ge1}F^l/l$ has bounded norm at $r^2$, with no constant term. Summing its values over the $d$ roots retains only powers divisible by $d$, so the sum is $O(d r^{-2d})=O(1/D)$. Finally $d\log p=O(\sqrt D/R)$ by (4). Exponentiating proves the second line of (1).

## 4. Product based at one value

For $|\xi|\le T$ write $h(w)=h(1)+\xi/d$. By (6) one can choose
$$
                 w=1+\frac1d(\xi/a+o(1))
$$
uniformly there. Indeed $d(h(1+v/d)-h(1))$ tends to $av$ uniformly on bounded disks. Apply Rouché's theorem on a fixed circle with radius larger than $T/a+1$. Factor the product as
$$
 \begin{aligned}
 \mathcal D_m(\xi)
    &=p^d (w^d-1)\prod_{k=0}^{d-1}(1-C_w(\delta^{-k})),\\
 C_w(z)&=\sum_{j=1}^{D-2} z^j\sum_{n=j}^{D-2}\frac{p_n}{p} w^{-(n+1-j)} .
 \end{aligned}                                                       \tag{7}
$$
The formula follows by differencing powers and is valid even at coinciding arguments.

To show that the last product tends to one for **fixed** targets too, take nonincreasing bounds for the coefficients,
$$
     M_j=\sum_{n\ge j}\frac{p_n}{p}\exp(Kn/d),\qquad j\ge1,
$$
with $K$ sufficiently large depending on $T,a$. In view of (5), these sequences converge in $\ell^1$ to $(\sum_{n\ge j} b_n^2)_{j\ge1}$, of sum $1-a$. Fix $\rho\in(1-a,1)$, so eventually $\sum M_j\le\rho$. For $l\ge1$,
$$
   d\sum_{b\ge1}\left|[z^{bd}]C_w(z)^l\right|
     \le l\rho^{l-1}\,d\sum_{b\ge1} M_{\lceil bd/l\rceil}
     \le l^2\rho^l .                                                 \tag{8}
$$
One of the $l$ indices must reach $bd/l$. Sum over the others and use monotonicity, comparing right endpoint sums for the decreasing step function $M_{\lceil x\rceil}$ to its integral. For fixed $l$ the first bound in (8) tends to zero. In fact the right endpoint comparison still applies with a factor two when using only the right half of each interval, and the tail beyond $d/(2l)$ tends to zero. Sum (8) with weight $1/l$ and use the roots of unity as in §3. This proves the required product estimate.

Now $p^d\to1$ and $w^d\to e^{\xi/a}$, proving (1). Differentiation at zero is allowed by local uniform convergence. Use $\prod_{k=1}^{d-1}(1-\delta^k)=d$ to obtain (2).

## 5. A test with a second list

Set $R=D^2$ again, and write $J_k(R)$ to indicate the target. For any fixed real $\tau,u$ take the list at $R'=e^\tau R$ and translate its roots by $u/D$. Let $V$ be the sum of the squared moduli of this new list. Then
$$
        \prod_{k=0}^{d-1}\frac{V-J_k(R)}{D R^{2/D}}
                     \longrightarrow e^{\tau-u/(2a)}-1 .            \tag{9}
$$
Indeed (4), including its immediate variant at $n=0$, gives
$$
 J_0(R)=D s^2\left(r^2+c_0^2+
                       \sum_{n\ge1} c_n^2 r^{-2n}\right)+o(1)
$$
and likewise at $R'$. The omitted high terms cost $O(1/R^2)$ and the errors from grouping terms cost at most $O(D/R)$. The derivative of the displayed main term in $\log R$ tends uniformly on this interval to $2a$ by (3). Also $\sum x_i=-D/2$ by the second coefficient of $P_m$ for $m\ge2$, so translation adds $-u+u^2/D$. Substitute $\xi=(V-J_0(R))/(2R^{2/D})$ into (1) to get (9).

Thus at $u=0$ the full product has an explicit limit for any ratio of target radii. Those identities alone cannot calibrate $a$. For example, artificial lists
$$
       \widetilde x_j=v_j-\tfrac12+\lambda/v_j,\qquad
       v_j=R^{1/D}\eta\omega^j,\qquad 0\le\lambda<1
$$
satisfy (1), (2), (9) for $R=D^2$ with $1-\lambda^2$ in place of $a$, directly by (5)–(8) with a single negative mode. They give the identical product limits for $u=0$. They do not satisfy the quadratic orbit recurrence in general. A calculation using that additional input is still needed for any $u\ne0$.

For a version entirely in rational arithmetic, replace $h$ in (5) by $z+\sum_{n=1}^{D-2} b_n^2 z^{-n}$. The conclusion of §4 is unchanged because (5) holds for this new list of coefficients. With $S$ the permutation matrix for a $d$-cycle the product then equals
$$
      \det\left((h(1)+\xi/d)I-h(S)\right).
$$
In particular each principal cofactor of $h(1)I-h(S)$ tends to $1/a$ by translation symmetry and the derivative at zero. This last formulation drops the labels but still requires an independent evaluation of the limiting determinant.

The [exact test](check_cyclic_roots.py) checks the pair polynomial at target $-3$ through degree 16 and tests the grouping, product factorization and matrix determinant on synthetic lists up to $D=64$ using cyclotomic arithmetic.
