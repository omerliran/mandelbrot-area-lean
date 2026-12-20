# Lower bounds for the area of the attracting components

The largest run in this directory gives
$$
 |H|\ge \frac{637448061071402497337446925381770915}{2^{120}}\pi
     > 1.50659040590281069635048201 .
$$
Here $H$ is the union of all attracting components. Each such component
lies in the Mandelbrot set. The computation uses C++ integer arithmetic
and Python, outside the Lean kernel. For the separate formal lower bound
see [the Lean certificate](../MandelbrotArea/RadialSumWeightedBandVerified.lean).
There is no upper bound on the contributions left out. Both proposed
[radial sums](../RadialSum.md) remain possible.

## Replay

Use a C++20 compiler with 64-bit `long`, signed and unsigned 128-bit
integers, GMP with its C++ interface, and Python 3. The `fill` stage
and all longer runs use NumPy and SciPy. The optional independent sample
test uses python-flint. The reference run used Apple Clang 21 on arm64,
NumPy 2.5.5, SciPy 1.18.1 and python-flint 0.9.0.

From this directory, obtain the compressed `data/components.txt.gz`
from the [original ScienceJournal study](https://sciencejournal.ai/studies/sha256:273f8c3d75de1377c17f8861b884972d8e223531df0288abebaa305ea2cb245e).
The [replay driver](replay.py) checks the digest. Its input is a
list of starting guesses only. It never uses area bounds or
arithmetic certificates supplied by that study.

```sh
curl -fSL 'https://sciencejournal.ai/api/v1/files/sha256:a32b291753008ff9ce7b52115422eaeb013465c1d52075a7030f369a601e170e' -o components.txt.gz
mkdir -p bin
c++ -O3 -std=c++20 jets.cpp -o bin/jets
for source in satellites grid levels
do
  c++ -O3 -std=c++20 -ffp-contract=fast "$source.cpp" -o "bin/$source"
done
for source in check fast merge quadratic
do
  c++ -O3 -std=c++20 "$source.cpp" -lgmpxx -lgmp -o "bin/$source"
done
python3 -B replay.py components.txt.gz results --tools bin --workers 4 --through inventory --tight --batches 3
python3 -B bands.py results/periods.txt
```

Use local include and library paths for GMP when installed outside the
compiler's search path. Each run needs an unused output directory.
Allow at least 210 GB of free disk space for the longest run. Its search
and verification can take many hours. With `--batches 3` the merge reads
each input three times, sorting one residue class of periods per pass.
Increasing the number of passes reduces peak memory. Without this option
all proposals are held in memory together.
`--through base` checks only the original seeds. `--prepare-only`
generates the arbitrary-precision inputs and certifies nothing.
All generation and verification after obtaining the input are offline.

| Last stage | Distinct components | Strict lower bound rounded down |
| --- | ---: | ---: |
| `base` | 1,234,827 | 1.50652139832911608700981591 |
| `add` | 2,349,137 | 1.50654256272797791067373086 |
| `next` | 6,221,945 | 1.50655520283036642744621266 |
| `fill` | 6,388,383 | 1.50655615992041257685562597 |
| `deep` | 50,542,969 | 1.50656634395089838376095587 |
| `grid` | 54,307,341 | 1.50657432173726896080618981 |
| `polish` | 64,385,475 | 1.50658037053090001068864086 |
| `full` | 113,234,628 | 1.50658209897723863069664524 |
| `tier` | 243,045,765 | 1.50658703592389549723303804 |
| `wide` | 258,279,542 | 1.50658782603754240380634650 |
| `sprouts` | 275,988,232 | 1.50658803321822642255102659 |
| `third` | 290,428,566 | 1.50658816271621509825940672 |
| `finer` | 341,840,198 | 1.50658877361440741429992983 |
| `ultra` | 542,062,818 | 1.50658916290378772975100207 |
| `nano` | 582,885,811 | 1.50658938854170614457291764 |
| `nanofull` | 584,493,919 | 1.50658941370170469407258200 |
| `descendants` | 686,306,790 | 1.50658954606529597096978284 |
| `grandchildren` | 687,276,720 | 1.50658955112966983328431211 |
| `meshbuds` | 979,390,398 | 1.50659001833511308869715196 |
| `inner` | 1,069,449,404 | 1.50659007761821050368570817 |
| `affiliates` | 1,127,431,531 | 1.50659010157182639216132971 |
| `pico` | 1,219,960,451 | 1.50659031150891136014815279 |
| `spray` | 1,337,130,852 | 1.50659040459866131932095575 |
| `picofull` | 1,337,130,852 | 1.50659040520015844007018122 |
| `inventory` | 1,353,674,220 | 1.50659040590281069635048201 |

Only the last three rows use `--tight`.
The last row retained 677,207,431 representatives and dropped 215,261,655
proposals, including the lists superseded by the inventory. The maximum
period retained was 10,944. The last line of `periods.txt` contains the
totals. Different floating-point implementations can give different
proposals and change the exact last digits. Every run checks its own
proposals. A smaller list still gives a lower bound.

## Counting every center through period 24

A shorter run checks just the first 24 periods. It uses the two
compiled programs `levels` and `check` and Python's standard library,
without any downloaded list of seeds.

```sh
python3 -B inventory.py early --tools bin
```

This run gives $|H|>1.50217688866551324487647236$ on its own.
[Lean proves](../MandelbrotArea/RadialSumInventoryExtended.lean) the number of
distinct components at each of those periods and a total of 16,772,858.
If $N_p$ is the number at exact period $p$, then
$\sum_{d\mid p}N_d=2^{p-1}$. [Inventory](inventory.py) computes this
table independently and stops if its count for any period disagrees.

[Levels](levels.cpp) follows $|f_c^p(0)|=6$ in the upper half-plane,
using 16 steps and four starting guesses per turn in the image.
See [Vigneron and Mihalache](https://arxiv.org/abs/2402.06083) for
prior work on level lines and much larger enumerations. The tracing
and Newton steps only generate proposals. The integer checker
verifies the roots, their exact periods and the area lower bounds
as below. In `--inventory` mode it labels each output row `Q192`
and measures the area in units of $\pi/2^{192}$. [Aggregate](accumulate.py)
checks disjointness including conjugates at spacing $2^{-80}$.
The 8,760,855 input rows include duplicates and real centers.

For each period the integer total is rounded down once to units of
$\pi/2^{120}$. When extending a longer run, keep the complete count
for that period and use the **larger** of its two lower bounds.
This avoids adding a center a second time. All higher periods are
copied unchanged. There is no completeness claim above period 24.

## Testing the two proposed attracting areas

[The rational check](bands.py) groups the contributions by the
highest power of two dividing each period. It uses the exact cardioid
area in place of its lower bound. It checks the period totals against
the summary row. Numerical inputs to Lean's [four-band test](../MandelbrotArea/RadialSumWeightedBandRefinement.lean)
are rounded **down** to 20 places. These four inputs remain explicit
hypotheses in Lean.

For the candidates the script bounds $\zeta(4)$ by $\pi^4/90$ using
both sides of Machin's identity. For $\zeta(3)$ write
$b_n=1/(n+1)^3=\int_0^1 t^n\log^2(t)\,dt/2$ and use the expansion
$1/(1+t)=\sum_{j\ge0}(1-t)^j/2^{j+1}$. Integrating gives
$3\zeta(3)/4=\sum_{j\ge0}\Delta^j b_0/2^{j+1}$ where
$\Delta b_n=b_n-b_{n+1}$. Every difference belongs to $[0,1]$,
so the remainder for $\zeta(3)$ after 160 terms is at most
$(4/3)2^{-160}$. All bounds are propagated with rational arithmetic.
The two candidate ceilings allow overlapping intervals for the
[period correction](../RadialSum.md#testing-the-class-four-modulo-eight-directly).
Neither candidate is excluded.

## Separating search and verification

[Jets](jets.cpp) estimates Taylor coefficients and allocates effort.
[Satellites](satellites.cpp) uses a multiplier on the parent boundary
to predict a child, then uses Newton iteration to find a seed.
The order and size filters in `replay.py` only affect discovery.
[Grid](grid.cpp) refines a mesh where the orbit is sensitive to the
parameter and tries Newton steps near new minima of the absolute
critical orbit. The grid is adaptive and makes no completeness claim.

The `polish` and `full` stages check extra coefficients of selected
centers from the two mesh searches. The second sweep is split into
two horizontal residue classes, with a separate discovery table for
each class. Later stages take proposed satellite centers as the next
generation of parents. The `--offspring` option initializes the slope
from the orbit derivatives, with zero as its quadratic correction.
This approximation only seeds the subsequent search. A failed Newton
iteration contributes nothing. Overlaps between discovery lists are
checked in the final merge. The `refined` stage checks longer prefixes
for selected centers from `wide`. The `nano` mesh searches four
horizontal residue classes separately, then checks up to two coefficients
at their centers. The `nanosat` stage searches for satellites of those
centers. The `nanofull` stage computes longer prefixes for selected
parents. The `descendants` stage generates 51,567,339 further proposals
from five earlier satellite lists. Of these, 51,558,275 passed the
short check and 9,064 passed the higher precision retry. These counts
include repeats. The next three stages apply the same search to
other parent lists. The numbers of proposals, including repeats,
were 6,840,930 in `grandchildren`, 107,528,790 in `ancestry` and
67,746,025 in `meshbuds`. Respectively 546, 30,669 and 8,995
proposals required a high precision retry. The `ribs` and `inner` stages use the same size range on
`grid` and `mesh` parents and on the original parents of small period,
respectively. The 43,856,392 and 1,413,618 proposals required 3,660
and 46 retries. The `affiliates` stage applies the same size range to
seven earlier satellite lists, giving 83,608,382 proposals with 7,937
retries. The `pico` stage searches a finer mesh in four residue classes,
with 56,298,179 proposals and 15,406 retries. The `halo` stage checks
53,496,490 satellite proposals from the original parents, including
30,404 retries. The `spray` stage checks 58,305,492 from the `pico`
parents, including 8,445 retries. Every retry passed. The `picofull`
stage recomputes 1,631,430 of those original mesh proposals with
longer series and GMP. After taking the maximum at each component
and applying the inventory, the bound increased in 601 periods.
No component count changed.
All `--through` options operate cumulatively.

The [input reader](proposal.hpp) accepts finite subnormal coordinates.
Even a coordinate rounded to zero must pass the same integer disk
test as every other guess. On the reference run one imaginary
coordinate below the normal binary64 range stopped a standard
stream extraction. The affected batch resumed with coordinates
smaller than $10^{-100}$ rounded to zero, far below one Q60 unit.
The total number of completed checks matches the proposal count.

The three checkers independently start from dyadic coordinates.
Write $f_c(z)=z^2+c$, $Z_j(c)=f_c^j(0)$, $D_j=Z'_j(c)$ and
$A_j=(f_c^j)''(0)$, with the last derivative in the initial point.
For $j\ge1$ the recurrences are
$$
 Z_1=c,\quad D_1=1,\quad A_1=2,\quad
 D_{j+1}=2Z_jD_j+1,\quad A_{j+1}=2Z_jA_j.
$$
Take a closed disk of parameters with center $m$ and radius $r$.
Enclose $Z_p(m)$ in modulus by $b$ and $D_p$ on the disk by a
disk of center $d$ and radius $e$. The test $b<r(|d|-e)$
makes $c\mapsto c-Z_p(c)/d$ a contraction of that closed disk
into itself. Its unique fixed point is a superattracting center.
All $Z_j$ for $1\le j<p$ are bounded away from zero on the disk,
so the period is exact.

## Area of each component

Use the [unique center and multiplier chart](../MandelbrotArea/Uniformization.lean)
of an attracting component $U$. For the inverse multiplier
$g(t)=\sum b_k t^k$, the
[image identity](../MandelbrotArea/MultiplierAccess.lean) and the
[area formula](../MandelbrotArea/DirichletGrowth.lean) give
$$
 |U| = \pi\sum_{k\ge1} k|b_k|^2.
$$
The first term alone gives $\pi/|A_pD_p|^2$ at the center.
For the higher terms, let $u(t)$ be the periodic point through zero.
Compute $z_j=f_{g(t)}^j(u(t))$ and $v_j=(f_{g(t)}^j)'(u(t))$.
They satisfy $z_{j+1}=z_j^2+g$, $v_{j+1}=2z_jv_j$, $z_0=u$, $v_0=1$,
$z_p=u$ and $v_p=t$. In degree $k$ first put $u_k=b_k=0$ and
compute the resulting coefficients $x=[t^k]z_p$ and $y=[t^k]v_p$.
Replacing these zeros adds $D_p b_k$ and $A_p u_k$ respectively.
Indeed the derivative in the initial point of $z_p$ vanishes at
the center, and $v_p$ vanishes identically for initial point zero.
Hence
$$
 u_k=(\mathbf1_{k=1}-y)/A_p,\qquad b_k=(u_k-x)/D_p .
$$
The same updates at the earlier positive indices allow the next step.
Only a completed prefix contributes, with each squared lower bound
rounded down in units of $2^{-120}$ or $2^{-192}$ in inventory mode.

### A short calculation for the quadratic coefficient

[Quadratic](quadratic.cpp) checks more coefficients on the meshes
and on a selection of satellite candidates. For the second coefficient
alone, keep $C_j=Z_j''(c)/2$ and $H_j=A_j'(c)$, starting with
$C_1=H_1=0$. Differentiate the two updates to get
$
 C_{j+1}=2Z_jC_j+D_j^2,\qquad H_{j+1}=2(Z_jH_j+D_jA_j).
$
Suppress the index $p$ at the center. Evenness in the initial point
gives $u_1=1/A$, $D b_1=u_1$ and
$
 A u_2 + H b_1 u_1=0,\qquad
 D b_2 + C b_1^2 + A u_1^2/2=u_2.
$
Consequently
$
 b_2=-b_1/2-(H/A+C/D)b_1^2
     =-\frac{D^2 A^2+2D H+2 A C}{2A^3D^3}.
$
The signed numerator is evaluated as a single disk to keep cancellation
before taking its lower norm bound. Use the upper norms of $D$ and $A$
in the denominator. The added area term in units of $\pi$ is $2|b_2|^2$.

### Integer arithmetic

* [Check](check.cpp) uses complex disks in integer units $1/L$ with
  $L=2^b$ and $b\in\{192,320,512\}$. The parameter radius is $2^{-108}$.
  Norm bounds use integer square roots. For a product the radius before
  rounding is bounded by $|x|r_y+|y|r_x+r_x r_y$ in physical units.
  Division requires a positive lower modulus for the denominator.
  The quotient displacement bound uses the midpoint quotient scaled
  up by two integer units to cover truncation. Three added units
  cover flooring the radius and truncating the two midpoint coordinates.
  The initial Newton iteration only chooses the center of the disk.
* [Fast](fast.cpp) checks the first coefficient using 60 fractional
  bits for the orbit and 32 for the two derivatives. The orbit over
  the disk and at the midpoint uses one common midpoint with two
  different error radii. At each step their errors update by
  $(2|z|+e_z)e_z+r$ and $(2|z|+e_0)e_0$ plus rounding. The
  derivative error updates by $2((|z|+e_z)e_D+e_z|D|)$ plus rounding.
  The bound for $|A|$ is multiplied by $2(|z|+e_z)$, rounded up.
  A floating square root proposes an integer upper norm which is
  checked by exact squaring. The strict contraction test uses the
  floor of the required threshold plus one, squared.
  Coordinates, radii and the second-derivative bound are below
  $2^{61}$ at the start of each step. Accepted upper norms are below
  $2^{62}$. The sums forming $2|z|+e_z$ stay below $2^{64}$,
  and the products and sums before the shifts fit in 128 bits.
  Larger values or an inconclusive test send the row to `check --linear`.
  If $d,a$ are the integer upper bounds on the final derivatives,
  the contribution is $\lfloor 2^{248}/(da)^2\rfloor$.
* [Quadratic](quadratic.cpp) uses the orbit and contraction tests
  above with complex disks on grids of 32 fractional bits for $D,A$
  and 16 for $C,H$. A rescaled product gets three extra integer
  units after flooring the midpoint coordinates and the radius.
  A sum of two such products gets six. The bound on the coordinates
  and radii is $2^{61}$, with upper norms below $2^{62}$.
  Each product of a norm and a radius is less than $2^{123}$ and
  the sum of three fits in 128 bits. Larger inputs fail the test.
  The numerator of $b_2$ is formed in GMP at 128 fractional bits.
  If $t$ is its nonnegative lower norm in these units, the second
  contribution is $\lfloor 2^{247} t^2/(da)^6\rfloor$. Failed
  proposals go to `check` with two coefficients requested.
* [Merge](merge.cpp) groups by exact period and floors each
  midpoint coordinate to a grid of spacing $2^{-34}$. Each verified
  center lies in the rectangle $[x-1,x+2]\times[y-1,y+2]$ in grid
  units, since the disk radius is at most $2^{-35}$. Accept two
  rows only if one coordinate differs by at least four units.
  For $y\ge4$, the reflected rectangle is strictly below every
  retained nonnegative-side rectangle. The same separation holds
  among reflections. For runs through `fill` the
  [Python accumulator](accumulate.py) instead uses a finer grid
  of spacing $2^{-80}$ and checks both orientations explicitly.
  All methods can discard some valid contributions.
* In `--tight` mode the merge floors each midpoint to a grid of
  spacing $2^{-50}$. For a short row of disk radius $2^{-k}$ use
  a closed square of half side $r=1+2^{50-\min(k,50)}$ in these
  units. For a full row take $r=2$ to include the earlier rounding
  to $2^{-80}$ and the disk radius $2^{-108}$. Compare all pairs
  of intersecting squares at the same period. Retain a row only
  if it wins every comparison by larger area, then smaller radius,
  then earlier position in sorted order. Thus two retained squares
  are disjoint. Count a reflection only if $y>r$. For different rows
  reflection preserves separation since $y_1+y_2\ge |y_1-y_2|$.
  Changing the number of merge passes preserves the comparisons.
* The final integer sum is multiplied by a rational lower bound on
  $\pi/2^{120}$. The lower bound uses Machin's identity with 38
  terms for $\arctan(1/5)$ and 13 terms for $\arctan(1/239)$,
  taking account of the minus sign. The displayed decimals round down.

### Independent spot checks

[Cross](cross.py) takes six-column output rows of `check`.
It uses complex balls in FLINT, a fresh contraction test,
fixed-point iteration in the parameter series and reversion of the
multiplier series. For example, after replay run

```sh
head -n 20 results/base0.out | python3 -B cross.py
```

This verifies the sampled contributions by a different algorithm.
It does not check disjointness. The reference run checked 512 such
rows and compared 607,153 short-integer rows to the corresponding
GMP bounds. In those comparisons the short checker was conservative.
A further 4,950 two-coefficient comparisons against GMP gave the same
outcome, with every short lower bound at most the GMP result.
