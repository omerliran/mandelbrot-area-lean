# The sharp radial spacing of the finite Gamma formula

Informal proof, 31 December 2026. The [Gamma grid](GammaGrid.md) has two discretizations. The angular one was treated in [AngularCutoff](AngularCutoff.md). Here we give the exact condition on the radial one when the angular cutoff is large enough. The unwanted terms have positive mass at the critical spacing. At that spacing we also evaluate their contribution exactly for all angular cutoffs $o(\log n)$.

## 1. Result

Keep $h=1/(n+2)$, $J=\lceil\log_2(n+2)\rceil$, $D=J^2$ and $0\le B\le n^2$ from GammaGrid. Use the independent binomial angular filters. Let the log-radius period $L>0$ now vary freely with $n$ in (6) there, and write $S(L)$ for the resulting number. It is still the finite expression in [GammaGrid (3)](GammaGrid.md#1-the-finite-expressions) with $R=L/(2\pi)$ and $|l|\le RD$. For rational $R$ the Gamma arguments are still algebraic. Set
$$
                  q=e^{-2h L},\qquad a=|M|/\pi.
$$
If $B/\log n\to\infty$, then
$$
  \boxed{\displaystyle S(L)\to a\quad\Longleftrightarrow\quad
              2L/(n+2)-\log n\to+\infty.}                            \tag{1}
$$
Equivalently the required condition is $nq\to0$. For $nq\to t\in[0,\infty)$ we prove more,
$$
 \boxed{\begin{aligned}
   e^t a+(e^{2t}-e^t)/16
       &\le \liminf S(L)\le\limsup S(L)\le e^{2t}a
                        && (B/\log n\to\infty),\\
                S(L)&\longrightarrow e^{2t}/16
                        && (B=o(\log n)).
 \end{aligned}}                                                       \tag{2}
$$
The last line includes keeping only the zero angular frequencies. The upper bound in the first line is strict if $t>0$. The difference between the two lines is important for a summation attempt. The fully radial terms can have their limit multiplied by any factor above one by choosing the grid. Such an adjustment does not produce a calculation of the original area.

## 2. A product bound uniform in the starting state

In the positive integral (6) of GammaGrid use
$$
  -L/2\le r\le L/2,\qquad
  v_j=e^{r+X_j+i(\theta+\Theta_j)},\qquad
  z_j=e^{L m_j}v_jY_{j-1}^2,\quad Y_j=1+z_j,\quad Y_0=1 .
$$
Sum over all $m_j\in\mathbb Z$. The integrand for a given vector of integers is exactly
$$
               \prod_{j=1}^n F(z_j),\qquad
                 F(z)=|z|^{2h}|1+z|^{-4h}.                          \tag{3}
$$
Indeed all intermediate powers of $|Y_j|$ cancel. We can start the product from any nonzero state, including after fixing a prefix. Exact zeros have probability zero and can be ignored.

Until §6 assume $nq$ bounded. Fix all $X_j$. Let $H=2B+1\le3n^2$ and $\ell_j=\log|z_j|$. For a single step and an arbitrary earlier history, the angular estimate [AngularCutoff (3)](AngularCutoff.md#2-uniform-integrability-and-large-angular-cutoffs) gives
$$
 \begin{aligned}
  \mathbb E_{\Theta_j} F(z_j)&\le (CH)^{4h}e^{-2h|\ell_j|},\\
  \sum_{m_j}\mathbb E_{\Theta_j} F(z_j)
                  &\le (CH)^{4h}\frac{1+q}{1-q}.
 \end{aligned}                                                        \tag{4}
$$
The sum of the translated exponentials is largest at a lattice point by convexity between successive ones. Iteration bounds the sum and expectation of any consecutive product of at most $n$ steps by $C n^8$, uniformly in the starting state. For $O(\log n)$ steps it gives $1+o(1)$. All constants can depend on the bound for $nq$.

It suffices to work at $L\le n^2$ and $|X_j|\le\delta_n=J^{-1/4}$. For $L\le n^2$, the excluded radial event costs $o(1)$ by (4) and [GammaGrid (8)](GammaGrid.md#4-discarding-the-repeated-copies). For $L>n^2$ the original argument of GammaGrid §4 gives a negligible contribution of the nonzero copies. More explicitly, the error per coordinate in its (9) is at most $C e^{-hL/8}+C_A L^{-A}$ for any fixed $A$ and large $n$, by the power tail there. Multiplication by $L n^{11}$ still gives $o(1)$. For the zero vector, (7) there integrates in $r$ to at most $C n^8/h$ uniformly in the $X_j$, by retaining only one factor. Thus the excluded event still costs $o(1)$. AngularCutoff applies and $nq\to0$ in this range.

## 3. Large absolute log radii

In the range left by §2 the total from $|r|\ge(\log n)^3$ is negligible. Put
$$
            D_j=\log^+\frac{\max(1,|z_j|)}{|1+z_j|}.
$$
Given the earlier history and $m_j$, its tail at $s>0$ is at most $\min(1,CH e^{-s})$ by the chord estimate in AngularCutoff. For $0<u\le1/2$ this gives $\mathbb E e^{uD_j}\le (CH)^u$ by enlarging $C$. We have
$$
  F(z_j)\le e^{-2h|\ell_j|+4hD_j},\qquad
  |\log|Y_j||\le|\ell_j|+D_j+\log 2 .
$$
As $|r|$ is the distance of $r$ to the lattice, the relation for $\ell_{j+1}$ gives
$$
    |r|\le|\ell_{j+1}|+1+2|\ell_j|+2D_j+2\log2 .
$$
Use a fraction $\epsilon=1/\log n$ of the negative exponent in (3) to apply this inequality after summing in $j<n$. We obtain
$$
  \prod F(z_j)\le C e^{-c\epsilon |r|}
                 \prod_j e^{-2h(1-\epsilon)|\ell_j|+6hD_j}.
$$
As in (4), summing and averaging yields an upper bound of $C n^{12}e^{-c|r|/\log n}$. Indeed $n q^{1-\epsilon}$ is bounded and $6h\le1/2$. This proves the claim after radial integration.

## 4. Positive log radii outside a fixed disk

Now assume $10\le r\le(\log n)^3$. We show uniform decay on this whole strip by grouping (3) into blocks of $k=\lceil 20\log n\rceil$ steps. For one block and any nonzero starting state the sum of the expected products is at most $1/2$ for large $n$.

Take $A=n\log n/16$, and number the steps within the block starting at one. If at any step $|\ell_j|>A$, the contribution is $O(k e^{-2hA})=o(1)$. Indeed the two geometric tails in (4) now start at most at $e^{-2hA}$, and both preceding and following block portions are bounded by $1+o(1)$. If $|Y_j|<e^{-A}$ at any step, the contribution is also negligible. This requires $D_j>A$. In the estimate $F(z_j)\le e^{-2h|\ell_j|+4hD_j}$ use the moment at $u=1/2$ and extract $e^{-(1/2-4h)A}$.

It remains to consider $|\ell_j|\le A$ and $|\log |Y_j||\le A+\log2$. The first integer $m_1$ has at most one choice for the given starting state. All later $m_j$ must vanish by
$$
             3A+2\log2+(\log n)^3+1<L
$$
for large $n$, since $nq$ is bounded. The product in the block is at most
$$
             \exp\big(2h A+2h(k-1)(r+1)+4h A\big)\le n
$$
by using $|z_1|^{2h}$ at the start and $|Y_k|^{-4h}$ at the end of the telescoping product.

For $j\ge2$ we now have $Y_j=1+v_jY_{j-1}^2$ with $|v_j|\ge e^9$. If $|Y_j|\ge1/2$ for $j\le \lfloor k/2\rfloor$, then $|Y_{j+1}|\ge(e^9/2)|Y_j|^2$. This iterated bound exceeds $e^{A+\log2}$ by the end of the block, for large $n$. Hence all those first states $Y_j$ must lie in the disk of radius $1/2$.

Fix the angles of the block except the first. Each of the two inverse branches of $1+v_j y^2$ on that disk maps it into itself with derivative of modulus at most $1/16$, by the square root formula. Therefore the possible first states lie in at most $2^l$ sets of diameter at most $16^{-l}$ with $l=\lfloor k/2\rfloor-1$. They are on the circle centered at one of radius $|z_1|$, necessarily at least $1/2$ if there is any such state. The probability for the first angle is bounded by $C H\,8^{-l}$ by the chord estimate and independence. Even multiplied by $n$ this tends to zero. This proves the block bound. Multiplying it over successive blocks and using (4) on the remaining shorter block proves negligible contribution on the strip.

## 5. The limit on the remaining region

Work on $-(\log n)^3\le r\le10$. Use the reindexing of [GammaGrid (10)](GammaGrid.md#5-what-the-other-copies-do-to-the-dynamics). In integers $u_j$ with $u_0=0$, set
$$
 \begin{aligned}
     m_j&=u_j-2(u_{j-1})_+,\qquad Y_j=e^{L(u_j)_+}Z_j,\qquad Z_0=1,\\
     Z_j&=e^{-L(u_j)_+}+v_j e^{-L(-u_j)_+} Z_{j-1}^2.
 \end{aligned}
$$
At **each** prefix length $j$ the product in (3) is
$$
        \exp\left(2h\sum_{i\le j}(r+X_i)\right)
                       q^{\sum_{i\le j}|u_i|}|Z_j|^{-4h}.           \tag{5}
$$
The sum of the discrete weights here is $W^j$, with $W=(1+q)/(1-q)$ and $W^n=O(1)$. Call the probability weights after division by $W^j$ the independent integer law. The next three exclusions are uniform in the given $X_i$ and in $\theta$. Each costs $o((\log n)^{-3})$ in the sum of expected products (3).

* Discard paths that reach $|Z_j|>\exp(10n\log n)$. At first crossing (5) costs at most $C e^{-40nh\log n}$ times the discrete weights, since $r\le10$. Sum over the crossing time and use $C n^8$ for the suffix by (4). For each fixed prefix the reindexing of remaining integers is still a bijection.
* Discard paths where some $u_j\le0$ and $|Z_j|<\exp(-(\log n)^3)$. Here $Y_j=Z_j$. Apply the small-output estimate of §4 in the original variables with threshold $(\log n)^3$ for the negative logarithm. The cost at that step is bounded by $C H^{1/2} e^{-(1/2-4h)(\log n)^3}$, while summing the earlier and later products costs at most a fixed power of $n$ by (4).
* Discard paths having twenty consecutive positive integers. At the end of the first such run the preceding state before the run has modulus at least $\exp(-(\log n)^3)$, unless already excluded by the second test. For these twenty steps $|Z_j|\ge\exp(-C_3(\log n)^3)$ with an absolute $C_3$. In fact at a positive integer the first term in $Z_j$ has modulus at most $e^{-L}$. The second is at least $\exp(-(\log n)^3-1)|Z_{j-1}|^2$, so one loses at most a factor two from subtraction in each of the twenty steps, since $L\ge (n+2)(\log n-O(1))/2$. Thus the last factor in (5) is $1+o(1)$ as an upper bound. The probability of these twenty positive integers at a specified position under the independent integer law is at most $q^{20}$. Sum over the positions in (5) and use (4) for the suffix, costing at most $C n^9 q^{20}$.

On all remaining paths $|Z_n|^{-4h}\le1+o(1)$ uniformly by the same argument at the last run of at most nineteen positive integers. It follows that the full integrand after summing and taking expectation in (3) is bounded by
$$
                     (1+o(1))e^{2hn r} W^n+o((\log n)^{-3}).        \tag{6}
$$
More precisely, if we restrict to **any event**, the first term can be multiplied by its probability under the independent integer law and the given laws of the angles. This holds conditional on the small radial perturbations. The first bound is integrable uniformly at negative $r$, by $e^{2hn r}\le e^r$ there. The second error is negligible even after integrating over the whole region.

Suppose $B/\log n\to\infty$. For fixed $c=e^{r+i\theta}$ outside $M$ the zero-integer recurrence reaches a large escape radius in a fixed number of steps with probability tending to one. This holds uniformly in the small $X_i$, since the first fixed number of angles tend to zero in probability. All subsequent zero-integer steps then give at least quadratic growth, as in [AngularCutoff §2](AngularCutoff.md#2-uniform-integrability-and-large-angular-cutoffs). The high threshold of the first exclusion is passed within $O_c(\log n)$ steps. The probability of a nonzero integer that early tends to zero, since $nq$ is bounded. By the event version of (6) the limiting density is zero.

For $B=o(\log n)$ the same argument works for all $|c|>1/4$. By [AngularCutoff §3](AngularCutoff.md#3-the-value-obtained-at-low-bandwidth) the probability of reaching the large radius in the first $\lfloor\sqrt n\rfloor$ steps of the zero-integer recurrence tends to one. The probability of any nonzero integer in that interval and the following $O_c(\log n)$ steps tends to zero.

For $0<|c|<1/4$ we have $|Z_j|\le2$ for **all** integer paths for large $n$, by induction. Thus (5) gives a lower bound asymptotic to $e^{2r}W^n$ at step $n$, and (6) supplies the upper bound. This already proves the last line of (2) because $W^n\to e^{2t}$.

In the large-bandwidth case fix a nonzero parameter with an attracting cycle. For all sufficiently small angular and radial perturbations the orbits with **only nonpositive integers** are bounded independently of $n$. Indeed the zero-integer map is stable from a neighborhood of the starting point one, by the trapping argument of AngularCutoff §2. A negative integer returns every bounded state in that construction to this starting neighborhood, since its quadratic coefficient has modulus at most $|v_j| e^{-L}$. Apply this observation successively, starting afresh after every such step. All angles satisfy the smallness requirement with probability tending to one by the bandwidth hypothesis. Hence there is a lower bound with limiting density at least $e^{2r}e^t$, since the total weight of the nonpositive paths is $(1-q)^{-n}\to e^t$. For $0<|c|<1/4$ use the stronger lower bound already proved. Together with (6) and [exceptional nullity](swarm/exceptional/ZeroExceptional.lean), integration proves the first line of (2). Here $e^{2r}\,2\,dr\,d\theta/(2\pi)=dm(c)$.

To see strictness of the upper estimate for $t>0$, select a superattracting center close to $-2$ by the real construction in [AngularCutoff §4](AngularCutoff.md#4-a-finite-multiple-of-the-logarithm-still-loses-area). At one phase of its attracting cycle the state $x=cZ$ is $c$ itself. With $u_j=1$ at the next step, the map in that variable tends to $x\mapsto x^2$, so the image is near four, followed by uniform escape for zero integers. On a small open neighborhood in the component with the same period $p$, repeated zero-integer steps with all angles small keep this phase near $-2$ by the same trapping argument. Use one integer equal to one at such a phase in the middle third of the steps, all others zero. There are $n/(3p)+O(1)$ choices. Their total discrete weight tends to $t/(3p)>0$, but their contribution tends to zero since they pass the first exclusion with probability tending to one. The upper bound on this open set therefore decreases by a positive amount, proving the assertion.

## 6. Necessity

The case $nq\to0$ of (2) gives sufficiency in (1). For the converse, if $L\to\infty$ but $nq$ is bounded below by a positive constant, the zero vector in (6) of GammaGrid by itself has lower limit at least $a$. For this use just the small radial event and the attracting lower bound of AngularCutoff §2. The vectors with one $m_j=-1$ and all others zero add a further positive amount, by (5) on a fixed closed annulus in $0<|c|<1/4$, where the normalized states are bounded by two. These are precisely vectors with one $u_j=-1$ and all other $u_i=0$. Their total discrete weight is $nq$.

If $0<L\le C_0$ along a subsequence, restrict each integer instead by $r+Lm_j\le-4$. Conditional on $|X_j|\le\delta_n$ for all $j$, this keeps $|Y_j|\le2$ uniformly, since $|v_j e^{L m_j}|\le e^{-3}$. At each step the sum of $\exp(2h(r+Lm_j+X_j))$ on these integers is at least
$$
        \frac{\exp(-2h(5+L))}{1-\exp(-2hL)}
              \ge \frac{c(C_0)}{hL}.
$$
The integrated lower bound is at least a constant times $L(c(C_0)/(hL))^n$, which tends to infinity even if $L$ shrinks to zero. These two alternatives on further subsequences prove necessity.

The sharp threshold eliminates one choice of regularization in the search for the area. It gives no summation of the nonzero angular frequencies at spacings satisfying (1).
