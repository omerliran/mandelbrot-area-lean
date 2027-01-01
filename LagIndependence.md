# An obstruction to recurrences in consecutive contact values

1 January 2027. Informal proof. This restriction on scalar recurrences applies to the actual values at multiplier one in [TraceProjection (2)](TraceProjection.md), even with an $o(1)$ perturbation. It leaves open a finite expression for their factorial limit.

Let $A_n$ be those real contact sums. The only input is
$$
 A_n=\sum_{p\mid n}a_p+o(1),\qquad a_p>0,\qquad \sum_p a_p<\infty.
                                                                    \tag{1}
$$
See [SingleTarget §§3,5](SingleTarget.md) and the center count in [MultiplierPlateau §3](MultiplierPlateau.md). In particular the sequence is bounded.

## 1. Independent choices of limits

For any distinct integer shifts $h_1,\ldots,h_s$ and any fixed progression $n=b\bmod L$, the set of subsequential limits of
$$
                         (A_{n+h_1},\ldots,A_{n+h_s})
$$
contains a Cartesian product of $s$ infinite real sets.

To see this, include among the small primes all divisors of $L$, all primes at most $s$, and all prime divisors of the nonzero $h_i-h_j$. Choose $n_0$ in the progression with $n_0+h_i\ne0$. Fix at every small prime the valuations of $n+h_i$ to those of $n_0+h_i$, by fixing $n$ modulo sufficiently large powers. Write $C_i$ for the resulting small-prime part of $n+h_i$. Partition the remaining primes into disjoint infinite sets $\mathcal Q_i$. Choose one $q_i\in\mathcal Q_i$ for each $i$. Impose
$$
                         n=-h_i+q_i\bmod q_i^2.
$$
Each $q_i$ divides precisely one of the shifted arguments, to exponent one. At every unchosen large prime take any residue that avoids the $s$ forbidden ones. Satisfy successively longer finite lists of these conditions by the Chinese remainder theorem, taking $n\to+\infty$. For each fixed integer $d$, divisibility $d\mid n+h_i$ eventually agrees with $d\mid C_iq_i$. By (1) and summability the $i$-th limit is
$$
                 \sum_{d\mid C_i} a_d+\sum_{d\mid C_i}a_{dq_i}.
$$
The second sum is positive and tends to zero with $q_i$, so has infinite range. Choices at different $i$ are independent.

## 2. Polynomial tests and rational recurrences

If $P\in\mathbb C[X,Y,Z_1,\ldots,Z_s]$ is nonzero, then
$$
             P(n,2^n,A_{n+h_1},\ldots,A_{n+h_s})=0                  \tag{2}
$$
cannot hold for all sufficiently large $n$ on the progression. Divide by the largest $Y$-power evaluated at $2^n$, and within that part by the largest $X$-power evaluated at $n$. The surviving nonzero polynomial in $Z$ would vanish on the full product above since the sequence is bounded. Successive univariate root counts exclude this. The same proof allows an error of little-oh of the leading scale, or replacement of every $A_j$ by $A_j+o(1)$. It works for coefficients with periodic factors by restriction to a single progression where some coefficient survives.

In particular (2) excludes rational recurrences using any bounded number of state coordinates updated by fixed rational formulas in that state, $n$, $2^n$ and fixed complex constants. With $d$ coordinates, the next $d+1$ outputs are rational functions of the current $d$ coordinates over $\mathbb C(n,2^n)$. These functions satisfy an algebraic dependence over that field, which can be cleared of denominators. This assumes the update and output denominators are defined along the run. A fixed finite set of possible rational updates or output maps is also allowed, by multiplying the nonzero relations for the finitely many possible windows of update choices.

The same obstruction applies to a fixed finite collection of algebraic update and output correspondences with finite fibers at every allowed input. To see this, treat the two variables for time and exponential growth as independent, with update $(X,Y)\mapsto(X+1,2Y)$. With $d$ state coordinates, the algebraic set of finite runs for $d+1$ outputs, restricted to the constructible locus of finite choices, has dimension at most $d+2$ by projection to the initial data. Consequently its projection to $(X,Y,\text{outputs})$ has closure of dimension less than $d+3$. A nonzero polynomial vanishing there would contradict (2) on the actual sequence.

A recursion for a growing coefficient table, such as [TraceProjection §2](TraceProjection.md), falls outside these assumptions. The argument also needs all sufficiently late times in a fixed progression. It gives no such conclusion on factorials alone.
