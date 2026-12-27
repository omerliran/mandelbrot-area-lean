# The location of a largest coefficient

Informal proof, 27 December 2026. This is a finite integer optimization at each stage. It also gives an explicit test of a possible shortcut through the positive coefficients of the orbit polynomials. The shortcut gives exactly $1/16$ instead of the desired normalized area, even on the actual recurrence.

Use $P_0(z)=z$, $P_{m+1}=P_m^2+z$, $D=2^m$, $dm=dA/\pi$, $a=m(M)$, and let $L=16D$, $K=\lfloor\sqrt D\rfloor$. Form one Sylvester determinant
$$
  \operatorname{Res}_z\left(P_m(z)-t,\sum_{j=0}^{L} v_j z^j\right)
              =\sum_{r,\alpha} A_{r,\alpha}\,t^r v^\alpha
$$
with independent indeterminates. Here $|\alpha|=D$, $0\le r\le L$. Assign the following nonnegative integer to each coefficient
$$
       \mathcal W(r,\alpha)=A_{r,\alpha}^2\,4^{Kr}
                   \prod_{j=0}^L\left(\frac{L!D^j}{j!}\right)^{\alpha_j}.
$$
Take any maximizing pair, and let $r_m$ denote its first index. Also perform the identical optimization using the **permanent** of the Sylvester matrix, with $+t$ in place of $-t$, and call the first index $r_m^+$. In other words this time ignore signs of individual contributions *before* collecting monomials.

Then
$$
         \boxed{\qquad\lim_m\frac{r_m}{D}=a,\qquad
                         \lim_m\frac{r_m^+}{D}=\frac1{16}.\qquad}        \tag{1}
$$
In particular the change in the limiting index is at least $3/8$ in units of $D$, by the main cardioid and period-two disk alone. The gap costs order $D$ positions even though there are only $\exp(O(D\log D))$ terms in the determinant. Neither assertion needs exceptional nullity. The answer on the left still needs an independent evaluation. See [ResultantIndex](ResultantIndex.md) for the version using squared coefficient norms with arbitrary relative growth. The [small exact checks](check_largest_coefficient.py) compare determinant evaluations with quotient multiplication and test the maximum product identity (4).

## 1. How the index recovers the root sum

The common factor $(L!)^D$ can be omitted. Put $q_j=(D^j/j!)^{1/2}$ and
$$
 T(u)=2^{Ku},\qquad
 C(u)=\max_{r,\alpha}|A_{r,\alpha}| T(u)^r\prod_j q_j^{\alpha_j}
$$
for $u>0$. We show for any fixed $u,w>0$ that
$$
        \frac{\log C(u)-\log C(w)}{DK\log2}\longrightarrow a(u-w).
                                                                         \tag{2}
$$
Since the logarithm is a maximum of affine functions of $u$, the slope of any maximizing term at $1$ is bounded by the two secant slopes to $1/2$ and $2$. This gives the first limit of (1).

At these radii every root $x_i$ of $P_m(z)=t$, $|t|=T(u)$, lies in $|z|\le3$ for large $m$. Indeed for $|z|\ge3$, $|P_{i+1}|\ge(2/3)|P_i|^2$, which implies exponential growth in $D$. For all $|x|\le3$,
$$
      \log\max_{0\le j\le L} q_j|x|^j
                 =D|x|^2/2+O(\log D).
$$
The sum of the squared terms is bounded by $e^{D|x|^2}$ and is at least a constant times this value by the mean estimate for a Poisson variable with parameter at most $9D$.

On the torus $|v_j|=q_j$, the logarithm of the maximum absolute value of the determinant at fixed $t$ is
$$
             \frac D2 \sum_i |x_i|^2 + O(D\log D).
$$
The upper bound follows by the product formula for the resultant and the triangle inequality. For the lower bound take the torus average of the logarithm of the modulus. For each factor $\sum_j v_j x_i^j$, integrate in the phase of a largest term first. Jensen's one-variable formula gives at least the logarithm of that term. One does not need to choose separate maximizing phases for the different roots.

The largest coefficient with the indicated weights is at most the maximum modulus on the torus including $|t|=T(u)$, by Cauchy. It is at least that maximum divided by the number of monomials, by expansion. This number is at most $(L+1)\binom{L+D}{D}=\exp(O(D))$. Therefore
$$
    \log C(u)=\frac D2\max_{|t|=T(u)}J(P_m-t)+O(D\log D),\qquad
       J(Q)=\sum_{Q(x)=0}|x|^2.                                      \tag{3}
$$

Here a simple calculation deals with the maximum in (3). For $R=T(u)$ put
$$
         I(R)=\int_{|z|<4}\log\max(|P_m(z)|,R)\,dm(z).
$$
By integration of the logarithm of a monic polynomial on this disk,
$$
         \frac12 J(P_m-t)
            =\int_{|z|<4}\log|P_m(z)-t|\,dm(z)
                  -16D(\log4-1/2).
$$
The angular average of the integral on the right is $I(R)$, and its supremum is between $I(R)$ and $I(R)+16\log2$. Meanwhile
$$
      \frac{I(T(u))-I(T(w))}{K\log2}\longrightarrow (u-w)a.
$$
The pointwise normalized difference is bounded by $|u-w|$, tends to zero outside $M$ by escape, and equals $u-w$ eventually on $M$. This proves (2).

## 2. The unsigned calculation

For the permanent use $P_m+T(u)=\sum_{k=0}^D p_k z^k$, so $p_0=T(u)$, and the $q_j$ from §1 for the other rows. All entries are nonnegative. We first compute the logarithm $V(u)$ of the largest **permutation product**. Define
$$
        \ell_j=\log q_j,\qquad
        h_i=\ell_{i-1}-\ell_i=\tfrac12\log(i/D),\qquad
        \varphi(h)=\max_{0\le k\le D}(\log p_k+kh).
$$
There is an exact identity
$$
              V(u)=D\ell_L+\sum_{i=1}^L \varphi(h_i).                  \tag{4}
$$

To prove it use increasing powers in the columns. The rows are the $L$ successive shifts of the first polynomial and the $D$ successive shifts of the second. First replace $(\log p_k)$ by its upper concave envelope, increasing the possible maximum. The sequence $\ell_j$ is already concave. Within each family of rows, the assigned columns may now be taken increasing. Indeed, when two assignments cross, swapping preserves the sum of the two offsets and moves them closer together, staying in range. Concavity shows the swap does not reduce the product.

We are left with interleavings of the two lists. Number the first list by $i=1,\ldots,L$, and let $k_i$ be the number of second-list rows placed before row $i$ in column order. Its offset is $k_i$. For a second-list row, its offset is the number of first-list rows already placed. Consequently the sum of logs contributed by all second-list rows is
$$
                         D\ell_L+\sum_{i=1}^L k_i h_i .
$$
Each individual maximization defining $\varphi(h_i)$ can be realized at an original coefficient, since replacing by the concave envelope leaves the support maximum unchanged. As $h_i$ is increasing, these maximizing $k_i$ can be chosen nondecreasing. They specify a valid interleaving and give (4) already with the original entries.

Now the constant term wins in $\varphi(h_i)$ when $i/D\le1/16$ for all large $m$, since
$$
           \max_{k\ge1} p_k e^{k h_i}
                    \le P_m(\sqrt{i/D})\le2.
$$
For every fixed $\epsilon>0$, when $i/D\ge1/16+\epsilon$ the reverse decision holds eventually. Indeed
$$
           \max_{k\ge1} p_k e^{k h_i}
                     \ge P_m(\sqrt{1/16+\epsilon})/D
$$
and this grows exponentially in $D$, since every real parameter greater than $1/4$ escapes. This proves the analogue of (2) for $V$ with $1/16$ in place of $a$. The logarithm of the largest weighted coefficient in the permanent lies between $V$ and $V+\log((L+D)!)$. Thus the same secant argument proves the second limit of (1).

## 3. The cancellation that must be computed

Let $C^+$ stand for the coefficient maximum defined as $C$ with the unsigned coefficients. For fixed $u>w>0$ the proof gives
$$
        \lim_m\frac1{DK\log2}\log\frac{C^+(w)C(u)}{C(w)C^+(u)}
                    =(u-w)(a-1/16).
$$
In particular the logarithmic loss $\log(C^+(w)/C(w))$ for any fixed $w$ grows faster than $DK$, since $u$ can be any larger fixed number and $C^+(u)\ge C(u)$. The coefficient estimate in §1 is after all determinant cancellations. A permutation count cannot bound this loss from above. The unsigned rule only sees the positive real escape threshold.

The rule uses only integer arithmetic at each step and a choice of maximizing index. It is still a limit of growing calculations. In particular no finite expression for the missing cancellation is implied.

## 4. Even growing blocks of exact determinants miss the area

Here is a stronger test. Partition the $L$ successive shifts of $P_m-t$ into **any consecutive blocks of sizes at most** $D^{1/32}$. Take the entire family of shifts of the degree-$L$ polynomial as one more block. Expand the Sylvester determinant by column sets assigned to the blocks. In each summand do the determinants within the blocks exactly, multiply them, then replace the coefficients of the resulting polynomial by their absolute values. Add these nonnegative polynomials, discarding the signs between summands. The maximizing index in §1 for this polynomial still satisfies
$$
                         r_m^{\rm block}/D\to 1/16.                    \tag{5}
$$
Thus some of the missing cancellation must occur between assignments of columns. The exponent here is only a convenient choice.

### A minor at an active radius

Write $p_j^0=[z^j]P_m(z)$, extended by zero out of range. Take $0<r\le4$ such that $P_m(r)>T(u)$ for fixed $u>0$. Let $k$ be a nearest integer to $rP_m'(r)/P_m(r)$, rounding ties down. For $1\le b\le D^{1/32}$, uniformly at these radii,
$$
 k\ge b,\qquad
 \det\left(p_{k+i-j}^0\right)_{0\le i,j<b}
   \ \ge\ \exp(-C b^2\log D)\left(P_m(r)r^{-k}\right)^b .               \tag{6}
$$
We prove this below. The choice of $k$ is nondecreasing with $r$ since the derivative of the mean of an exponentially tilted distribution with respect to the log radius is its variance.

Given (6), in each block of $b$ first-family rows starting at index $i$ in the numbering of (4), choose a common offset $k$ as follows. Use $r=e^{h_i}$ and take $k=0$ when $P_m(r)\le T(u)$, otherwise use (6). These offsets are nondecreasing from block to block. Use the same interleaving rule as in (4), with all rows of a given first-family block sent to consecutive columns. At $k=0$ the selected minor is triangular with diagonal $-t$. At an active radius $k\ge b$ excludes any constant term, so (6) applies up to transposition. In both cases the minor has log magnitude at least
$$
                    b\big(\varphi(h_i)-k h_i\big)-C b^2\log D .
$$
For the last block of all $D$ second-family rows, its increasing column assignment contributes a monomial with coefficient of modulus one. No different permutation can give it. Indeed the sum of squares of the offsets is uniquely minimized by the increasing assignment, by the strict rearrangement inequality. This sum depends only on the monomial.

Consequently we get a weighted coefficient whose logarithm is at least $V(u)-O(D^{1+1/32}\log D)$. For the error within a block, using $h_i$ in place of $h_{i+b-1}$ costs at most $2bD(h_{i+b-1}-h_i)$ since $\varphi$ is $D$-Lipschitz and $k\le D$. Sum by monotonicity of $h$, and use $\sum b^2\le L D^{1/32}$ for the errors in the minors. The full unsigned permanent gives an upper bound. Both errors are $o(DK)$, proving (5) by the secant argument.

### Proof of (6)

Use the probability distribution on positive integers given by the coefficients of $P_j(r z)/P_j(r)$. Write $X_j$ for a variable of this law and $\phi_j(\theta)$ for its characteristic function. At step $j\ge1$, with probability
$$
                       a_j=P_{j-1}(r)^2/P_j(r)
$$
the variable is the sum of two independent copies of the previous variable. Otherwise it is one.

Let $h$ be the first index with $P_h(r)\ge D^3$ and write $n=2^{m-h}$. This index exists for large $m$. Since $P_h(r)\le D^6+4$ and $P_m(r)\le(2P_h(r))^n$,
$$
                      n\ge c_u\sqrt D/\log D .                         \tag{7}
$$
We will need only polynomial bounds in $m$ for moments at time $h$, along with a common estimate away from angle zero. Specifically
$$
        \mathbb E X_h^3\le C(1+m)^C,\qquad
        |\phi_h(\theta)|\le 1-c\theta^2\quad(-\pi\le\theta\le\pi).     \tag{8}
$$

To verify these facts note first that $r>1/4$. Let $j_0$ be the first index $j\ge1$ with $P_j(r)>2$. Then $P_{j_0}(r)\le20$ and $h-j_0=O(\log(2m))$ by successive squaring. Through $j_0$ one has $2a_j\le 2P_{j-1}(r)$ by monotonicity of the orbit. The sum of the positive parts of $P_i(r)-1/2$, $0\le i<j_0$, is $O(\log(2m))$. Indeed a positive $y_i=P_i(r)-1/2$ satisfies $y_{i+1}\ge y_i+y_i^2$. While $y_i\le3/2$ the reciprocal drops by at least $2/5$ per step. This gives $y_i\le C/(j_0-i)$, with the possible single initial case $j_0=1$ bounded separately.

It follows that $\prod_{j=1}^h\max(1,2a_j)$ is at most polynomial in $m$. The recursion for each moment of order one through three has leading term $2a_j$ times the preceding moment of that order, plus a bounded linear combination of products of lower moments and a constant. Induction gives the first bound of (8). At time $j_0$ the masses at one and two are both bounded below uniformly since the first two coefficients are one. This gives the second bound at $j_0$ by taking the squared modulus of the characteristic function. The deficit $1-|\phi_j|$ at subsequent steps is at least $a_j(1-|\phi_{j-1}|)$. The product of these $a_j$ is bounded below by a positive constant since $a_j=(1+r/P_{j-1}(r)^2)^{-1}$ and $P_{j_0+i}(r)\ge 2^{2^i}$. This proves (8).

We give details of the estimates for $\phi_m$ to account for the very small size of the determinant. On $|\theta|\le n^{-2/5}$ we have $|\phi_h|\ge1/2$ for large $m$. Iterating from the value $P_h(r e^{i\theta})$ of modulus at least $D^3/2$ and factoring the square at each subsequent step gives
$$
                \phi_m=\phi_h^n\exp(O(nD^{-6})).
$$
Here the error can be complex. The same estimate in absolute value as an upper bound holds on the rest of the circle with $|\phi_h|$ replaced by $\max(1/2,|\phi_h|)$, by starting the real recursion at this fraction of $P_h(r)$ and using the triangle inequality. Therefore on $n^{-2/5}<|\theta|\le\pi$,
$$
                         |\phi_m|\le\exp(-c n^{1/5}).
$$

Also $|\mathbb E X_m-n\mathbb E X_h|=o(1)$. Couple to a sum of $n$ copies using the recursive construction. The probability of any failure to split above level $h$ is at most $4nD^{-6}$, and the variables are bounded by $D$. In particular $k\ge b$. Taylor expansion in the small interval now gives
$$
 e^{-ik\theta}\phi_m(\theta)
     =\exp\left(-n\operatorname{Var}(X_h)\theta^2/2
          + i(n\mathbb E X_h-k)\theta
          +O(n(1+m)^C|\theta|^3+nD^{-6})\right).
$$
Use (8) in the Taylor remainder for $\log\phi_h$. The total phase of any product of $b$ of these factors tends uniformly to zero on the small box, by (7).

Finally the determinant in (6), divided by $(P_m(r) r^{-k})^b$, equals
$$
 \frac1{b!}\int_{[-\pi,\pi]^b}
      \prod_{j=1}^b\left(e^{-ik\theta_j}\phi_m(\theta_j)\right)
      \prod_{i<j}|e^{i\theta_i}-e^{i\theta_j}|^2
                   \prod_j\frac{d\theta_j}{2\pi}.
$$
Expand the two Vandermonde determinants and take Fourier coefficients to see this. On the small box the real part of the integrand is at least half its modulus for large $m$. Restrict further to $b$ disjoint intervals, each of length and separation at least $1/(4bD^2)$, inside $[0,D^{-2}]$. There each characteristic function has modulus at least $1-1/D$ by the support bound. This gives a lower bound $\exp(-C b^2\log D)$ for the small box including the factorial. The absolute contribution from outside the box is at most $\exp(C b^2-c n^{1/5})$, negligible by (7) and $b\le D^{1/32}$. This proves (6).
