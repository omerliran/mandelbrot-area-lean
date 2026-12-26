# The exceptional set and the sum of attracting areas

**Status.** The [joint Lean proof](swarm/exceptional/README.md) now establishes
that the exceptional area is zero and the sum of the attracting areas equals
the full area of the Mandelbrot set. A finite closed form remains open.
The earlier reductions and conditional arguments below document how the
two geometric obstacles arose. The [coverage split](swarm/coverage/README.md)
isolates the two satellite cases for independent checking.

[A common growth bound in the dynamical plane](Surgery.md#a-common-growth-bound-in-the-dynamical-plane). For almost every parameter with infinite returns, the logarithms of all derivative magnitudes along the first n iterates are uniformly o(√n). The same scale controls approach to zero and to every precritical point.

[Transferring derivative bounds from any initial fraction](Surgery.md#transferring-derivative-bounds-from-any-initial-fraction). Lean proves a finite choice between a bounded center score and a comparison of the two derivatives. The orbit sum in the comparison needs only an arbitrarily short initial fraction.

[Which geometric copies can exist](Distortion.md#which-geometric-copies-can-exist). For a noncenter, uniformly controlled geometric copies are equivalent to infinitely many bounded scores. Lean also proves coverage for a sequence with growing distortion at an explicit logarithmic rate.

[Pointwise coverage from shrinking copies](Distortion.md#pointwise-coverage-from-shrinking-copies). Lean proves coverage and infinitely many bounded component scores under weaker forward distortion and marking assumptions. Existence of these copies at every infinite return is open.

[The square root at the endpoint](AtOne.md#the-square-root-at-the-endpoint). Evaluating the finite layer polynomials at one gives the reciprocal dynamical product. An explicit correction recovers the exterior derivative through any prescribed degree.

[Central returns and the inverse map](Surgery.md#central-returns-and-the-inverse-map). The power bound on pairs is equivalent to a Hölder inverse on the closed orbit. Failure of subexponential growth forces arbitrarily large losses in separation compared with the preceding central radius.

[Near-opposite orbit points and derivative growth](Surgery.md#near-opposite-orbit-points-and-derivative-growth). A power bound on how closely two orbit points approach negatives of one another implies uniform subexponential derivative growth on the closed postcritical set. This gives coverage under the rapid drop hypothesis.

[A geometric outer expansion for the area](AtOne.md#a-geometric-outer-expansion-for-the-area). The new multiplier splits the endpoint into nonnegative terms. Each takes at least 2/π of what remains. Each individual term still needs infinitely many Taylor degrees.

[A strict contraction from the moment series](AtOne.md#a-strict-contraction-from-the-moment-series). The reciprocal is well-defined throughout the disk. Its nonconstant part contracts every finite coefficient norm, and an exact normalized sum survives the infinite limit.

[Finite evaluation of every shifted correlation](AtOne.md#finite-evaluation-of-every-shifted-correlation). Each shift of the positive Taylor degrees sums to a polynomial moment. Lean proves a two-sided estimate for every finite Toeplitz matrix and a joint bound on the moment and exterior series.

[A square root rate for parameter disks](Surgery.md#a-square-root-rate-for-parameter-disks). At almost every parameter in M, any positive multiple of the square root of time eventually bounds the logarithmic depth of the nearest center. The same estimate controls parameter derivatives of every order.

[A rate for distance to the nearest center](Surgery.md#a-rate-for-distance-to-the-nearest-center). A local count of 3n+2 across all periods through n gives two almost-everywhere logarithmic rates and a comparison with the finite escape radius.

[A finite calculation at each positive Taylor degree](AtOne.md#a-finite-calculation-at-each-positive-taylor-degree). Factoring out a universal square root gives an exact finite Gram formula for each pair of degrees. The normalized diagonal sums to one and yields an expectation for the area.

[Exact positive-degree mass of every row](AtOne.md#exact-positive-degree-mass-of-every-row). All positive Taylor degrees together give a finite binomial expression divided by π for each pair of rows. In the first row the weighted mass is 2/π.

[Orthogonality of the shifted dynamical rows](AtOne.md#orthogonality-of-the-shifted-dynamical-rows). The full Taylor arrays of any two odd Grunsky rows satisfy an absolutely convergent correlation identity at every relative shift.

[Reconstruction from one dynamical row](AtOne.md#reconstruction-from-one-dynamical-row). For each odd part of an index, one Grunsky row yields all logarithmic and exterior coefficients across powers of two. The odd block has an entrywise inverse at almost every landing angle.

[The Grunsky matrix and its unweighted product](AtOne.md#the-grunsky-matrix-and-its-unweighted-product). A formal residue argument gives the transpose symmetry in all degrees. The unweighted product is the identity on typical Julia fibers. Its first diagonal difference on the parameter plane equals $|M|/\pi$.

[Orthogonality on the dynamical fibers](AtOne.md#orthogonality-on-the-dynamical-fibers). Lean proves the mixed coefficient identity for general normalized exterior maps. At almost every parameter landing angle it yields orthogonal rows simultaneously for all degrees on the dynamical plane.

[Recovering high indices from lower degrees](AtOne.md#recovering-high-indices-from-lower-degrees). Lean proves a common coefficient identity for every odd multiple of a power of two. A finite triangular construction gives both the logarithmic velocity and the exterior area coefficients.

[Gaps and their first nonzero terms](AtOne.md#gaps-and-their-first-nonzero-terms). Lean locates the first nonzero logarithmic velocity coefficient on each class of odd multiples of a power of two. The values are scaled central binomial coefficients.

[Area from the higher correlations](AtOne.md#area-from-the-higher-correlations). Lean proves an absolutely convergent formula pairing the higher rows with the logarithmic derivative of the exterior map. The identity includes a truncation bound for any finite set of modes. A finite closed form remains open.

[Orthogonality of all shifts of the coefficient table](AtOne.md#orthogonality-of-all-shifts-of-the-coefficient-table). Lean evaluates every shifted weighted correlation. Each positive shift gives zero, so the higher rows determine the autocorrelation of the exterior map. The exact area is still open.

[The derivative series equals the geometric slope](AtOne.md#the-derivative-series-equals-the-geometric-slope). Lean proves strong angular convergence of the coefficient derivative series to the slope for almost every parameter. Its energy gives the horizontal marginal on every measurable subset of the Mandelbrot set.

[Uniqueness of the angular recurrence](AtOne.md#uniqueness-of-the-angular-recurrence). For every parameter in the set, Lean proves uniqueness among measurable angular solutions up to null sets. This makes the lifted slope independent of the choice of limiting system.

[The slope recurrence on the closed Mandelbrot set](AtOne.md#the-slope-recurrence-on-the-closed-mandelbrot-set). Lean proves the differentiated quadratic recurrence for the limiting slope over the whole parameter set, including any boundary mass, without assuming pointwise convergence of derivative ratios.

[The vertical trace and the angular lift](AtOne.md#the-vertical-trace-and-the-angular-lift). The vertical measure over the whole Mandelbrot set is one eighth of planar area times angle measure pushed forward by Julia landing. Lean now identifies its exact marginal and gives the directional formula on the landing space.

[Landing and the Green measure on every connected fiber](AtOne.md#landing-and-the-green-measure-on-every-connected-fiber). Lean constructs a jointly measurable landing map, proves almost everywhere landing for each parameter in the Mandelbrot set and identifies the Green Laplacian with angle measure of mass $2\pi$.

[A radial formula on each dynamical plane](AtOne.md#a-radial-formula-on-each-dynamical-plane). For every parameter in the Mandelbrot set, Lean approximates the distributional Laplacian of the escape rate by explicit probability densities in the external radius, with a uniform error bound on test functions.

[A single slope for the whole trace](AtOne.md#a-single-slope-for-the-whole-trace). A measurable function gives every directional measure over the parameter disk, including over the boundary of the Mandelbrot set. Lean also gives power bounds on the vertical and horizontal masses where the slope is large.

[No common lower measure in all directions](AtOne.md#no-common-lower-measure-in-all-directions). Lean combines local slope comparisons across arbitrary open covers and proves that no nonzero positive measure on the parameter disk lies below every directional limit with first coordinate one.

[A root test at the observation point](Surgery.md#a-root-test-at-the-observation-point). A single scaled logarithmic derivative or higher Taylor coefficient can certify the nearby root using the one-return disk integral. The two-return coverage criterion then needs only data based at the parameter under study.

[Exact quadrature for the first two periods](Periodic.md#exact-quadrature-for-the-first-two-periods). All integrable holomorphic moments of the main cardioid and period-two disk reduce to three evaluations. Their combined signed area derivative in real quartic time is $-3\pi/8$.

[One fixed offset on a dyadic grid](Surgery.md#one-fixed-offset-on-a-dyadic-grid). A fixed pair of integers and a single return time per successful level suffice to characterize infinitely many bounded scores outside the attracting locus. Each test uses finite polynomial arithmetic.

[First derivatives at shrinking scales](Surgery.md#first-derivatives-at-shrinking-scales). Infinitely many bounded scores are equivalent outside the attracting locus to first derivative and logarithmic mean tests, with fixed absolute thresholds. Existence of such scales in general remains open.

[Finite logarithmic detection at every radius](Surgery.md#finite-logarithmic-detection-at-every-radius). A logarithmic disk average bounds the number of coefficients needed to detect a nearby zero. The proof works for entire functions with any fixed margin between the detection and exclusion disks.

[Symmetry and the first two response functions](Periodic.md#symmetry-and-the-first-two-response-functions). The signed response on the entire attracting locus is real. On the main cardioid and the period-two disk both the response and its derivative have explicit polynomial formulas in multiplier coordinates.

[Area variation to every order](Periodic.md#area-variation-to-every-order). The moving areas of countably many disjoint pieces admit a common error bound after any truncation. The first derivative in physical quartic time is the signed integral of the response derivative.

[Integrating the quartic response up to the boundary](Periodic.md#integrating-the-quartic-response-up-to-the-boundary). The derivative of the quartic velocity belongs to both $L^1$ and $L^2$ across all periods. A single integrable function bounds the squared Taylor coefficients in aggregate.

[One quartic motion for every period](Periodic.md#one-quartic-motion-for-every-period). A common time disk realizes the response series on the entire attracting set. Disjointness gives a uniform integral bound on the squared spatial derivative.

[Holomorphic response on the full interior](Periodic.md#holomorphic-response-on-the-full-interior). The quartic velocity extends to the entire interior of the Mandelbrot set, with locally uniform convergence and an absolute derivative bound. No assumption about hyperbolicity of the interior is needed.

[Realizing the velocity by analytic curves](Periodic.md#realizing-the-velocity-by-analytic-curves). For every attracting cycle, Lean constructs a holomorphic motion of its parameter and phase point at constant multiplier for an explicit perturbation, including the quartic family.

[The unique velocity at constant multiplier](Periodic.md#the-unique-velocity-at-constant-multiplier). Lean proves uniform convergence on the filled Julia set and termwise differentiation on its interior. The resulting linearized cycle equations have a unique solution even at a center.

[Exact periods from continuity and multiplier transfer](Surgery.md#exact-periods-from-continuity-and-multiplier-transfer). A continuous family preserving multipliers at a specified iterate maps each entire source component bijectively onto one of the predicted least period. Lean proves the area identity even without assuming an injective parameter map.

[Two returns and logarithmic disk means](Surgery.md#two-returns-and-logarithmic-disk-means). Lean recovers the exact leading coefficient at a repeated center. Coverage follows if arbitrarily close roots satisfy a uniform integral estimate involving only the orbit at the return time and twice that time.

[A logarithmic modulus on the filled Julia set](Periodic.md#a-logarithmic-modulus-on-the-filled-julia-set). The correction vanishes at zero and changes by at most a constant times distance times a logarithm. At a small return the terminal derivative times the prefix error is at most quadratic with one logarithmic loss.

[Holomorphic tests along the whole orbit](Periodic.md#holomorphic-tests-along-the-whole-orbit). At every parameter in the Mandelbrot set a bounded correction transfers time-dependent holomorphic tests to divided differences at the critical value. For infinitely renormalizable parameters the prefix error is negligible relative to total weight.

[Exact bounded corrections for Cauchy kernels](Periodic.md#exact-bounded-corrections-for-cauchy-kernels). Packing an entire inverse tree gives a bounded solution for arbitrary time weights and every parameter in the Mandelbrot set. The resulting rational tests constrain the optimal error in all return classes.

[Strict cancellation on periodic rays](Periodic.md#strict-cancellation-on-periodic-rays). Lean proves that the optimal normalized error is strictly below one for every infinitely renormalizable parameter. The same argument gives a uniform gap for single rotation responses after multiplying by that error. Vanishing remains open.

[Sharp bounds from regular interval families](Periodic.md#sharp-bounds-from-regular-interval-families). The optimal error, when positive, is attained as the largest dual constant. It gives an unconditional upper bound on products of this error with the Fourier variation, the disk discrepancy, and every rotation response.

[An exact sliding window test](Periodic.md#an-exact-sliding-window-test). A limit of sliding sums of reciprocal derivatives equals the optimal uniform approximation error. The trials may depend on the horizon and only need a uniform weighted mean budget. Whether the error vanishes unconditionally remains open.

[A dual criterion on the tail of the orbit](Periodic.md#a-dual-criterion-on-the-tail-of-the-orbit). For every infinitely renormalizable parameter, eventual bounds on the weighted error suffice for simultaneous approximation on all prefixes. Failure is equivalent to a linear obstruction invariant under the derivative shift, which can be chosen to realize all return class moments together.

[Return classes and the first moment](Periodic.md#return-classes-and-the-first-moment). A failure of bounded approximation forces the inverse Fourier data from periodic multipliers to obey one uniform bound for every choice of disks containing the corresponding orbit classes. Each individual affine test tends uniformly to zero.

[From trace bounds to bounded approximate derivatives](Periodic.md#from-trace-bounds-to-bounded-approximate-derivatives). A bounded subsequence of real off-multiple traces gives one bounded approximate solution of the parameter derivative recurrence at every tolerance, valid simultaneously on all prefixes. Failure forces decay of the mean square of the rotation responses.

[Distances to roots and attachments](Periodic.md#distances-to-roots-and-attachments). Lean expresses each rotation response by distances to rational multiplier attachments. If bounded normalized center distances recur at shielded times, the high-period distance products must grow at a fraction tending to one of the angles of each large level.

[A signed trace test for cancellation](Periodic.md#a-signed-trace-test-for-cancellation). Large signed prefixes force the real trace summed off multiples of the level period to tend to positive infinity. This is necessary whenever the normalized center distance stays bounded along infinitely many shielded returns.

[Sparse times and whole renormalization pieces](Surgery.md#sparse-times-and-whole-renormalization-pieces). In every sufficiently long window about a late index the total reciprocal derivative mass exceeds any prescribed multiple of its central term. Lean deduces uniform small shares for visits far apart in time, for every high-period tile, and for neighborhoods of connected subsets of the common tower.

[No concentration of reciprocal derivatives](Surgery.md#no-concentration-of-reciprocal-derivatives). Lean rules out the last two-sided orbit exception for infinitely renormalizable parameters. Every disk of sufficiently small fixed radius captures arbitrarily little of the normalized weight, uniformly in its center at late cutoffs. In particular $W_{n+m}/W_n\to1$ for each fixed $m$.

[A power comparison on all sets](AtOne.md#a-power-comparison-on-all-sets). Lean bounds the horizontal measure and the full trace by a power of the vertical measure. Every rational exponent strictly between 0 and $1/257$ works uniformly over $|c|<3$. This also controls the trace above any parameter set in that disk by the same power of its planar area.

[Comparing the two finite derivative measures](AtOne.md#comparing-the-two-finite-derivative-measures). At each finite depth beyond the cutoff, Lean bounds the parameter derivative mass by a multiple of the phase derivative mass and a vanishing additive error on arbitrary subsets of the open tests.

[Packing all surviving preimages](AtOne.md#packing-all-surviving-preimages). Lean bounds the sum of inverse squared derivatives on a whole fiber by separating preimages with a forward quadratic estimate. A weighted change of variables integrates the bound.

[Uniform tubes over the full parameter disk](AtOne.md#uniform-tubes-over-the-full-parameter-disk). Lean proves a bound for every Borel target over all of $|c|<3$, including $M$. The integral of the absolute logarithmic error stays bounded uniformly in the critical iterate without degree normalization.

[Open tests for finite pullbacks](AtOne.md#open-tests-for-finite-pullbacks). A uniform cutoff puts every orbit free of trapping disks into an open set with a strict stop and control of both derivatives. Lean verifies the openness in the two variables and the uniform inclusion.

[Derivatives at shrinking clearances](AtOne.md#derivatives-at-shrinking-clearances). On orbits free of trapping disks, Lean bounds the inverse derivative by a constant times an arbitrarily slow exponential and the inverse squared clearance. A stronger first-entry bound survives at small scales.

[Avoiding trapping disks on the trace](AtOne.md#avoiding-trapping-disks-on-the-trace). Lean rules out strict trapping disks almost everywhere on the trace and proves an arbitrarily small exponential derivative loss away from zero. The parameter may have attracting cycles elsewhere.

[Vanishing of the polarized exterior term](AtOne.md#vanishing-of-the-polarized-exterior-term). Lean constructs positive measures for the directional derivatives along one limiting filter and verifies the signed exterior limit, including the transition of an explicit squared-modulus cutoff.

[Identification of the trace measure](AtOne.md#identification-of-the-trace-measure). Lean proves the distributional Laplacian identity for every weak cluster point of the polynomial measures. The same measure satisfies the exterior estimate without degree normalization.

[Vanishing exterior logarithmic error](AtOne.md#vanishing-exterior-logarithmic-error). For every weak limit of the capped polynomial pullbacks, Lean proves that the absolute exterior error goes to zero with no degree normalization. The uniform logarithmic tail works for every continuous moving target.

[Uniform mass near moving targets](AtOne.md#uniform-mass-near-moving-targets). Both derivative contributions to the finite pullback measure have exponentially summable tube bounds uniform in every measurable target over the exterior. The proof uses an unvisited annulus and the improved first entrance estimate.

[Rates past the shielded horizon](Cubic.md#rates-past-the-shielded-horizon). An expanding collision controls the weighted velocities and rates through every fixed extra multiple of the interval following the first visit, in the second visit's parameter units. A later witness now suffices for the coverage test.

[The rate difference vanishes at every strong collision](Cubic.md#the-rate-difference-vanishes-at-every-strong-collision). The previous upper bound involving the logarithm of the multiplier drops to zero under failure of coverage, in units of the second visit. The first visit needs a derivative lower bound.

[Expanding returns have bounded visit counts](Cubic.md#expanding-returns-have-bounded-visit-counts). A strong visit returning with a fixed expansion gain admits only boundedly many nearby visits through the entire shielded time. Under failure of coverage both parameter rates vanish in the second visit's units.

[The logarithmic derivatives at both visits](Cubic.md#the-logarithmic-derivatives-at-both-visits). If coverage fails, both rates at a close pair tend to zero in units of the second center distance under a local count bound. One strong interior visit suffices without a count, return speed or moment hypothesis.

[From return speed to inverse disks](Cubic.md#from-return-speed-to-inverse-disks). Polynomially fast returns with bounded exit derivative supply shielding and a power bound on all earlier inverse derivatives along a common sequence. A close pair then restricts parameter derivatives at every later visit of comparable size if coverage fails.

[The first return with bounded exit derivative](Cubic.md#the-first-return-with-bounded-exit-derivative). An arbitrarily small derivative forces a comparable return in a short initial fraction with an absolute derivative bound. The coverage test now allows unrestricted earlier visits above a fixed derivative threshold.

[Exact evaluation of the weighted table](AtOne.md#exact-evaluation-of-the-weighted-table). Lean proves $T=1$ and $\int_M |P_n'|^2/(\pi 2^n)\to0$ without further hypotheses. The proof excludes interior as well as positive boundary area for the filled Julia set at almost every landing angle. The unweighted area problem is still open.

[Zero area of the Julia boundary](AtOne.md#zero-area-of-the-julia-boundary). For almost every landing angle, repeated inverse disks at a density point force that point to be interior. This proves zero area for the boundary of the corresponding filled Julia set.

[Uniform return area and repeated inverse disks](AtOne.md#uniform-return-area-and-repeated-inverse-disks). The area of bounded orbits visiting the disk of radius $r$ about zero at time $n$ is at most $Cr$, uniformly in $n$. Almost every bounded orbit admits inverse disks of a fixed positive radius at arbitrarily late times.

[Inverse disks at closest returns](AtOne.md#inverse-disks-at-closest-returns). For almost every landing angle, a closest approach to zero at distance $t>0$ sufficiently small permits a full inverse branch of radius $\sqrt t$. All possible obstruction radii near zero satisfy a summable bound.

[The Lyapunov exponent for almost every landing angle](AtOne.md#the-lyapunov-exponent-for-almost-every-landing-angle). Both dynamical and parameter derivatives along the critical orbit have exponent $\log 2$ almost surely in angle. The proof uses the second moment of cut logarithms and interpolation between sixth powers.

[An upper bound for products at separated times](AtOne.md#an-upper-bound-for-products-at-separated-times). Cutting the logarithm off below at $-k\log 4$ gives an exponentially decreasing upper bound on the angular mean of two factors separated by at least $10k$ iterates.

[Uniform harmonic measure of critical returns](AtOne.md#uniform-harmonic-measure-of-critical-returns). The fraction of angles with $|P_n(c(\theta))|\le r^2$ is at most $8r$ for every $n$. Almost every angle eventually satisfies $|P_n(c(\theta))|>(n+1)^{-4}$.

[The mean filled Julia area at landing parameters](AtOne.md#the-mean-filled-julia-area-at-landing-parameters). Almost every parameter ray lands on the boundary of $M$. The missing weight $1-T$ is exactly the average of the normalized filled Julia area at the landing points.

[The missing weight as a mean area](AtOne.md#the-missing-weight-as-a-mean-area). The dynamical Taylor coefficients give the area of each filled Julia set in the connected case. Their parameter expansions give the exact radial mean of the area inside the critical equipotential in the exterior.

[Recovering the derivative integrals together](AtOne.md#recovering-the-derivative-integrals-together). The parameter derivatives of the dynamical coefficients are square summable almost everywhere on $M$. A growing square in each dyadic row recovers all their integrated squared norms with any bounded real weights.

[All coefficient blocks in a dyadic row](AtOne.md#all-coefficient-blocks-in-a-dyadic-row). Lean reconstructs every block from a single table of formal series. The unweighted row sum has a limit with a uniform tail estimate. The weighted table bounds the normalized derivative moment.

[A partition test on one orbit](Surgery.md#a-partition-test-on-one-orbit). Three signed sums are ratios of second derivatives. Lean supplies the terminal conditions at arbitrarily late times. Bounded variation of order below two and small normalized curvature would suffice for coverage.

[A coverage test from approximate orbits on a circle](Surgery.md#a-coverage-test-from-approximate-orbits-on-a-circle). Lean controls orbit errors and derivative products using a signed sum, a square sum and the one-step errors. A single real projection forces a center, allowing shorter periods and requiring no shielding or center distance.

[A distribution on the failed interval](Surgery.md#a-distribution-on-the-failed-interval). Failure forces a large relative derivative or consecutive blocks with ordered earlier visits. The number of visits enters cubically in the bound on each block.

[A common starting time for every endpoint](Surgery.md#a-common-starting-time-for-every-endpoint). A failed return test forces an earlier orbit point near every later endpoint from one fixed start. The disk enlargement for short intervals is now linear, with time and reciprocal weight controlled together.

[Two consecutive degrees control the exceptional area](AtOne.md#two-consecutive-degrees-control-the-exceptional-area). For any finite selection of exterior and component coefficients, two consecutive gaps bound the exceptional area with a constant independent of the degree. The normalized tests are algebraic.

[Area from consecutive high degrees](AtOne.md#area-from-consecutive-high-degrees). The first block in every dyadic row contains an exact copy of the exterior coefficients. Two successive blocks recover the area, with a proven lower bound on the error.

[Mixed moments of the critical orbit](AtOne.md#mixed-moments-of-the-critical-orbit). The cascade coefficients give every pairing of two critical parameter derivatives over the entire Mandelbrot set. The first diagonal entry recovers the area series.

[Short intervals in the middle of the orbit](Surgery.md#short-intervals-in-the-middle-of-the-orbit). For nearby centers a failed test forces intervals away from both ends on which the signed sum stays large and changes arbitrarily little. The required disk radius grows explicitly with the precision.

[Injectivity only where the signed sum stays large](Surgery.md#injectivity-only-where-the-signed-sum-stays-large). The shielded coverage test uses no temporal square sum or second derivative bound. A failed interval forces an inverse branch to meet the critical value at every later time.

[Finite tests for the exceptional area](RadialSum.md#finite-tests-for-the-exceptional-area). A finite selection of algebraic chart coefficients gives a one-sided area bound. The test allows the polynomial and its degree to change. Passing it at arbitrarily small scales remains open.

[A center from a partition of the orbit](Surgery.md#a-center-from-a-partition-of-the-orbit). An interval can use a source disk or a gap to early critical values. A weak terminal visit with controlled center distance forces an earlier visit on the derivative scale and a lower bound on the mass of the complementary prefix.

[Removing the spatial square sum at shielded returns](Surgery.md#removing-the-spatial-square-sum-at-shielded-returns). Switching to the original phase coordinates when the input is small removes the spatial square sum. The criterion still requires parameter derivative bounds.

[One disk for the exterior and the attracting components](RadialSum.md#one-disk-for-the-exterior-and-the-attracting-components). Inversion gives three nonnegative expansions for the area outside the period-two disk, its attracting part and its exceptional part. A single equality of inverse moments, or a finite linear dependence among consecutive moment rows, is equivalent to nullity.

[A coverage test from square sums without shielding](Surgery.md#a-coverage-test-from-square-sums-without-shielding). The discrete Riccati equation gives a component criterion without a shield or a bound on the total absolute velocity. Spatial and parameter derivative conditions remain.

[Coverage using cancellation in the quadratic term](Surgery.md#coverage-using-cancellation-in-the-quadratic-term). A signed quadratic sum replaces smallness of two absolute moments by boundedness. Failure near a center forces a large second derivative in the prefix.

[Coverage from a single jump in velocity](Surgery.md#coverage-from-a-single-jump-in-velocity). A large final response compared with two sums on the strict prefix gives a center of the exact period and two bounds on its score.

[Isolation without a maximum signed sum](Surgery.md#isolation-without-a-maximum-signed-sum). A weighted moment suffices for the inverse branches and isolation tests. Each earlier neighbor of a strong return replicates a later large velocity.

[Isolation from a large logarithmic derivative](Surgery.md#isolation-from-a-large-logarithmic-derivative). Expansion follows from a subsequent signed sum. At a velocity peak a second nearby orbit label suffices for coverage, with no derivative or ordering requirement on that label.

[Center distance and logarithmic parameter derivatives](Surgery.md#center-distance-and-logarithmic-parameter-derivatives). Two finite sums constrain the nearest center at every shielded time. An expanding close pair and a concentration of logarithmic parameter derivatives give a coverage test using just one orbit.

[Disjoint intervals characterize the mean error](Surgery.md#disjoint-intervals-characterize-the-mean-error). Lean bounds the optimal error by sums of reciprocal derivatives over disjoint intervals, in both directions. One sequence works simultaneously for every horizon with a factor of two.

[Bounded approximate solutions and parameter disks](Surgery.md#bounded-approximate-solutions-and-parameter-disks). A small weighted mean error in the linearized recurrence controls the full relative motion through every prefix on a weighted parameter disk. The argument needs no collision or prior distance estimate to centers.

[Two disjoint intervals with large signed changes](Surgery.md#two-disjoint-intervals-with-large-signed-changes). If coverage fails, a moving pair forces a fixed fraction of the total reciprocal-derivative weight both through the first label and between the labels. A single nearby parameter produces large signed changes on both intervals.

[Nearby stationary parameters from a moving pair](Surgery.md#nearby-stationary-parameters-from-a-moving-pair). If coverage fails, a moving visit with a close earlier neighbor forces exact reciprocal-sum zeros and repeated orbit values at both labels. Unconditionally, the stationary parameters for different orbit polynomials are disjoint.

[Weak visits on larger parameter disks](Surgery.md#weak-visits-on-larger-parameter-disks). If coverage fails, only boundedly many visits at a shielded scale can move appreciably on the tested parameter disks. Each moving visit forces every nearby orbit position to move at the same parameter. This gives a coverage test using one moving visit with many earlier neighbors.

[Summing over components before Taylor orders](RadialSum.md#summing-over-components-before-taylor-orders). Signed corrections converge in total variation for common finite sets of modes. For the unweighted sum all off-diagonal entries cancel, and both iterated sums are justified.

[Finite evaluation of every mixed moment](RadialSum.md#finite-evaluation-of-every-mixed-moment). Lean solves the triangular moment recurrence in the allowed grammar. This gives a finite model sum for polynomial derivatives of any degree and explicit signed series for genuine charts.

[Interior disks at every attachment](RadialSum.md#interior-disks-at-every-attachment). The model matches each contact in value and derivative. Disjoint disks give a geometric bound for the full area over all generations and an absolutely convergent correction over all components.

[Taylor errors at satellite contacts](RadialSum.md#taylor-errors-at-satellite-contacts). For every parent, Lean proves that the squared errors in the Taylor approximations at the contact point sum over all cutoffs and all direct children. The proof bounds these errors using a derivative at one boundary point.

[Excursions independent of the parent period](RadialSum.md#excursions-independent-of-the-parent-period). For a satellite of order $q$, Lean bounds the multiplier disk area where the old cycle's logarithmic displacement reaches $s$ by $32\pi/(s^2 q^4)$. The bounds sum over all angles even at threshold $s/\sqrt q$ and allow a different parent at each angle.

[One early return controls later positions](Surgery.md#one-early-return-controls-later-positions). Without requiring a collision, Lean bounds the motion of every bounded visit and all its Taylor orders on one disk. A sufficiently large signed response forces a nearby center through the tested index. A large signed sum at a strong visit also separates every earlier strong visit from all other positions in the orbit segment.

[Returning orbits at nearby parameters](Surgery.md#returning-orbits-at-nearby-parameters). Lean proves a two-variable orbit estimate through a fixed multiple of an initial segment without strong visits. Following any small return at a nearby parameter, the block repeats with controlled errors in its positions, derivatives and both inverse derivative sums. The time of the return is unrestricted.

[Strong visits before preimages and folds](Surgery.md#strong-visits-before-preimages-and-folds). Lean removes the collision hypothesis from the early center test. If coverage fails, an initial segment without a strong visit gives injectivity on an enlarged disk, clearance of all preimages of zero and exclusion of nearby centers through any fixed multiple of its length. The [signed sums at close pairs](Surgery.md#signed-sums-at-close-pairs) now obey cancellation at both visits without an expansion assumption.

[Cancellation at strong visits](Surgery.md#cancellation-at-strong-visits). At an expanding collision, failure of coverage forces the complex reciprocal sum at every strong visit to be small relative to the absolute sum. Lean also proves that all nearby centers must follow a gap of fixed relative size in the cumulative masses at strong visits. The existence of suitable collisions and the exclusion of these gaps remain open.

[Area error for high satellite orders](RadialSum.md#area-error-for-high-satellite-orders). For every fixed parent $U$, the sum over direct children of order $q\ge Q$ of the absolute errors in the reciprocal model is $O_U(Q^{-2})$. The weighted squared coefficient error is $O_U(Q^{-3})$. Both Lean estimates cover all Taylor orders at once.

[A multiplier disk for every direct satellite](RadialSum.md#a-multiplier-disk-for-every-direct-satellite). For an old cycle of period $m$ over a child of relative order $q$, Lean proves $q|G(z)-G(1)|^2\le Cm\log|R(z)|$ on the full open child disk. Here $G$ is a logarithm of the old multiplier $R$. This gives a uniform $O_m(1/q)$ collar for the reciprocal multiplier.

[Periodic external rays over a satellite component](RadialSum.md#periodic-external-rays-over-a-satellite-component). Lean proves that every repelling periodic point for $c\in M$ is the landing point of a periodic ray. For a direct satellite, a fixed cycle of distinct rays lands at the marked old point throughout the child disk. The convergence is uniform on compact subdisks.

[Precritical encounters and sums over all depths](Surgery.md#precritical-encounters-and-sums-over-all-depths). Near a preimage of zero with clearance $R$ and landing derivative of magnitude $L$, Lean gives inverse disks at scale $R/L$. The sum of $L^{-2}$ over all such preimages within $TR$ is at most $CT^2$. All sufficiently close encounters in one excursion predict the same time of first entry. The step to parameter coverage remains open.

[Recovering the area from positive inverse moments](RadialSum.md#recovering-the-area-from-positive-inverse-moments). Lean recovers the unweighted radial sum from inverse powers of the period-two multiplier. The first $n$ moments give error at most $2(11/13)^n$ times the attracting area outside the period-two disk. Each moment has an absolute series with algebraic terms after removing $\pi$. The infinitely many terms in each input remain unevaluated.

[Reciprocal multipliers and all Taylor orders](RadialSum.md#reciprocal-multipliers-and-all-taylor-orders). At fixed parent period $p$, the reciprocal multiplier maps of all children have total Dirichlet integral at most $\pi$ times the number of parents. For a fixed parent the approximation and its area correction are absolutely summable. Lean gives rates for the squared coefficient error and for the correction weighted by inverse frequency. The unweighted area sum remains open.

[Parameter motion across the whole orbit segment](Surgery.md#parameter-motion-across-the-whole-orbit-segment). Under failure of coverage, every strong collision has vanishing scaled rate difference. Expanding collisions force simultaneous logarithmically weighted bounds through the last visit. The derivative of the limiting multiplier vanishes at the center in both cases. The required collisions and a violation of these bounds remain open.

[Expanding and parabolic collisions](Surgery.md#expanding-and-parabolic-collisions). Lean proves that a strong collision either expands and has bounded local visits or has a root-of-unity multiplier and a nontrivial parabolic power. For expanding collisions the coverage test needs no count, shrinking-scale assumption or time margin. The existence and relative parameter motion of suitable pairs remain open.

[Coverage from slow collisions alone](Surgery.md#coverage-from-slow-collisions-alone). Lean removes the extra geometric hypothesis from the single collision criterion. Every clear point admits inverse branches at a uniform relative size, with no time bound on the return. Existence of arbitrarily accurate slow collisions with a fixed visit bound is still open.

[Testing only the start of the critical orbit](Surgery.md#testing-only-the-start-of-the-critical-orbit). For a terminal return with bounded exit derivative, Lean tests a radial lower bound on an initial fraction and counts only nearby failed inverses there with a controlled time-weighted derivative. A bounded count gives a component of bounded score or a uniform inverse disk. The middle of the orbit is unrestricted.

[Child area terms from a mean-one function](RadialSum.md#child-area-terms-from-a-mean-one-function). For every fixed parent Lean controls the actual child coefficients through a constant times the squared attachment order. For the first $N$ area terms the total absolute error above order $Q$ is at most $720\pi M^2N^3/Q^4$ when $16N\le\delta Q^2$. Three pooled coefficients remove the leading part of a paired derivative sum.

[Failed inverse disks at separated times](Surgery.md#failed-inverse-disks-at-separated-times). At an approximate minimum, Lean allows a fixed number of earlier failed visits and arbitrarily many visits with available inverses. Failure at a sufficiently small scale at a minimum forces many earlier failures near the same point at widely separated times. A connected passage gives an alternative for general returns.

[Cancellation of the second derivative at satellite contacts](RadialSum.md#cancellation-of-the-second-derivative-at-satellite-contacts). For every fixed parent Lean proves an unconditional error of order $o(1/Q)$ after pairing two derivative terms. It evaluates two related sums over actual children of the cardioid and period-two disk. Separate absolute convergence uses external multiplier estimates.

[Connected pullbacks and the middle of the orbit](Surgery.md#connected-pullbacks-and-the-middle-of-the-orbit). Lean removes the middle-visit condition from the component or shielding alternative. A comparison at twice the final radius on any fixed initial fraction suffices at bounded exit derivative. A separate connected pullback estimate has no derivative cap.

[Uniform inverse disks from a factor of two](Surgery.md#uniform-inverse-disks-from-a-factor-of-two). When the first half of an orbit stays at twice the final radius or farther, Lean gives a uniform inverse disk. A bounded exit derivative then gives shielding. A separate coverage criterion tests only earlier visits below a time-dependent derivative threshold.

[Quadratic terms at every satellite depth](RadialSum.md#quadratic-terms-at-every-satellite-depth). Lean sums a quadratic model over all finite paths in six zeta values, corrects the period-two disk exactly, and bounds the real part of a second derivative term at satellite contacts. An absolutely convergent correction from periods three and higher remains open.

[Coverage from an initial fraction of the orbit](Surgery.md#coverage-from-an-initial-fraction-of-the-orbit). Lean proves a component exists when a return with bounded exit derivative is sufficiently small compared with every visit in a fixed initial fraction. At half the orbit one can retain the exact period and allow derivative growth. The existence of enough qualifying returns at every infinitely renormalizable parameter remains open.

[Two fixed circles for all iterates](RadialSum.md#two-fixed-circles-for-all-iterates). Lean recovers the entire attracting area and the unweighted radial sum by averaging log integrals of the multiplier resultant at radii $1$ and $e^{-1}$. A second formula uses rational trace polynomials, with no rate condition linking the period cutoff to the radius. Both retain a limit. The finite evaluation and the exceptional area remain open.

[Coverage from a drop over an interval](Surgery.md#coverage-from-a-drop-over-an-interval). At a sufficiently large drop in distance to dynamical preimages of zero, a bound on the terminal derivative alone gives an attracting component of the required period. Lean removes the earlier derivative and cancellation conditions from this test. It also [improves the global and local derivative exponents](Cubic.md#complementary-inverse-radii) from $3$ to $\log_2(27/4)$ and bounds the [growth of reciprocal sums](Surgery.md#growth-across-a-fixed-number-of-steps) over every fixed time interval. The existence of sufficiently many qualifying drops is open.

[A single orbit for all concentration points](Surgery.md#a-single-orbit-for-all-concentration-points). For an infinitely renormalizable parameter, the points where normalized reciprocal derivatives can concentrate form either the empty set or [one entire two-sided orbit](MandelbrotArea/SurgeryRootFloorShiftLocus.lean). The latter requires a boundary parameter and a [nonzero sum of complex weights](MandelbrotArea/SurgeryRootFloorShiftNonzero.lean). A proof of coverage in the remaining cases is still needed.

[Fixed and cumulative drops](Surgery.md#fixed-and-cumulative-drops). At every fixed proportional decrease in distance to preimages of zero, Lean gives a positive lower bound on the terminal derivative with no derivative hypotheses. An upper bound at the same time gives a return on the corresponding scale. The [interval estimate](MandelbrotArea/SurgeryRootFloorTimeWindow.lean) handles drops spread over arbitrarily many steps. The resulting sum controls forward derivatives. Earlier reciprocal derivatives remain an obstacle to unconditional coverage.

[A drop in distance to preimages](Surgery.md#a-drop-in-distance-to-preimages). Lean shows that a large enough drop relative to the square of the terminal derivative forces an isolated root and a deep return. The estimate has no condition on earlier derivatives. At a [weighted derivative record](MandelbrotArea/SurgeryRootFloorRecordComponent.lean), a sufficiently large fixed drop gives a component of exact period with a uniform score bound. A [second coverage test](MandelbrotArea/SurgeryRootFloorDropCoverage.lean) uses only the terminal derivative and a logarithmic threshold on cancellation. It remains open whether every infinitely renormalizable parameter passes a coverage test.

[Locating a large partial sum after a return](Surgery.md#locating-a-large-partial-sum-after-a-return). At a shielded cutoff, the steps between a nearby preimage of zero and an actual return to an enlarged disk carry arbitrarily little relative reciprocal mass. Under a bound on center distance times total mass, a large complex partial sum must occur at or after a separated strong return. [The estimate for counting visits](MandelbrotArea/SurgeryRootFloorEntryMass.lean) needs no center-distance assumption.

[Where reciprocal derivatives can concentrate](Surgery.md#where-reciprocal-derivatives-can-concentrate). For every infinitely renormalizable parameter, the normalized absolute reciprocal derivatives give arbitrarily small mass near each point whose orbit meets the critical orbit. [Lean also checks two sufficient conditions for coverage](Surgery.md#two-sufficient-conditions-for-coverage), one using preimages of zero and one comparing how close returns move with the parameter. Their applicability to all infinitely renormalizable parameters remains open.

[Distance to centers and cancellation](Surgery.md#distance-to-centers-and-cancellation). Lean bounds the distance to a dynamical preimage of zero by the distance to a center times the sum of the absolute reciprocal derivatives, with a logarithmic improvement from cancellation. The estimate applies at every time outside the attracting locus. [At a shielded return](MandelbrotArea/SurgeryRootFloorLogarithm.lean) one complex partial sum captures a fixed fraction of that sum of absolute values if the normalized product of distance and inverse mass stays bounded.

[Diameter growth and wandering components](Surgery.md#diameter-growth-and-wandering-components). If rapid distance drops recur and coverage fails, uncountably many connected components of the common tower in the dynamical plane have a uniform positive lower bound on diameter. Each meets the postcritical closure and wanders. The [derivative estimate](MandelbrotArea/TileGrowthUncountable.lean) is independent of the drop hypothesis.

[Early progressions without derivative assumptions](Surgery.md#early-progressions-without-derivative-assumptions). A sufficiently quick drop in nearest-center distance after close visits forces an early arithmetic progression if coverage fails. The [coverage test](MandelbrotArea/RimReturnPlaneSeparatorSparseCoverage.lean) uses only positions and times to exclude a pair in that progression. The existence of the required configurations remains open.

[A common short period at a distance drop](Surgery.md#a-common-short-period-at-a-distance-drop). If coverage fails, a drop across comparable visits forces one of a bounded list of periods to give the same nearly neutral return at an endpoint and an early weak visit. The [derivative comparison](Surgery.md#comparing-derivatives-between-visits) holds without a coverage hypothesis.

[How a small derivative delays a change of scale](Surgery.md#how-a-small-derivative-delays-a-change-of-scale). A drop in nearest-center distance near a weak visit forces a preimage of zero near that visit whose derivative grows at an explicit rate. This gives a longer window in which the distance stays nearly constant if coverage fails.

[A short neutral period at every weak visit](Surgery.md#a-short-neutral-period-at-every-weak-visit). A single period from a bounded list controls the orbit ratio up to sign, the dynamical derivative ratio and its logarithmic derivative. The result holds unconditionally with a fixed fraction of time remaining and at every visit if coverage fails. The simultaneous rigidity has yet to be excluded.

[Exceptional scales for changes in center distance](Surgery.md#exceptional-scales-for-changes-in-center-distance). If coverage fails, among the dyadic band indices through $2^n$ only $o(n)$ bands admit a fixed relative change of nearest-center distance within logarithmic time of a shielded return. Each late exception requires exponential growth at an isolated record of the phase logarithmic derivative.

[Spacing of visits and forward control](Surgery.md#spacing-of-visits-and-forward-control). At a shielded return, any two visits on its scale force an earlier strong visit of period at most their time gap. Under failure of coverage, the nearest-center distance changes by a vanishing fraction both before and after the return whenever $4^{|n-k|}|P_k|$ stays bounded.

[Rigidity for all close visits](Surgery.md#rigidity-for-all-close-visits). Lean removes the derivative lower bound on both visits. If coverage fails, a single tolerance controls how their ratio and logarithmic velocities vary at every shielded return. The [short preimage theorem](Surgery.md#short-preimages-with-bounded-derivative) also applies when coverage holds. It gives a derivative bound independent of the requested fraction of the return time.

[Windows at every shielded return](Surgery.md#windows-at-every-shielded-return). Lean removes the lower bound on the terminal derivative. Under failure of coverage, a fixed fractional drop in the nearest-center distance ending at such a return takes longer than any fixed multiple of the logarithm of the inverse return radius. The elapsed time is controlled by shorter strong periods.

[Period windows without a collision assumption](Surgery.md#period-windows-without-a-collision-assumption). If coverage fails, Lean proves that the distance to centers changes by a vanishing fraction over the final window determined by two strong returns. At every sufficiently late strong shielded return the dynamics supplies such a window. Its length relative to the full period remains uncontrolled.

[A sharp derivative test for expanding revisits](Surgery.md#a-sharp-derivative-test-for-expanding-revisits). Under failure of coverage, the limiting phase derivative has modulus at least one throughout the normalized disk. Lean bounds the limiting difference of the scaled logarithmic derivatives by twice the log of the expansion factor.

[Rigidity of neutral return derivatives](Surgery.md#rigidity-of-neutral-return-derivatives). If the phase derivative approaches modulus one at the base parameter and coverage fails, Lean proves that the limiting derivative is constant across the full normalized disk. A second test uses the logarithmic derivatives of the dynamical derivative products.

[Rigidity at every strong revisit](Surgery.md#rigidity-at-every-strong-revisit). Lean removes the expansion hypothesis. Failure of coverage forces both locally uniform convergence of the visit ratio to one and stability of nearest-center distances through any fixed multiple of the remaining return time. Flat revisits and the existence of strong close revisits remain open.

[Coverage from motion at expanding revisits](Surgery.md#coverage-from-motion-at-expanding-revisits). At uniformly expanding strong close revisits, Lean proves coverage if the ratio of the two orbit values fails to tend to one anywhere in the normalized parameter disk. Failure of coverage forces locally uniform convergence to one. The result above extends this to neutral revisits.

[Moving preimages at expanding returns](Surgery.md#moving-preimages-at-expanding-returns). A strong revisit preserves a fixed fraction of the distance to earlier centers for any fixed number of further return intervals. Under uniform expansion, Lean constructs a nearby preimage of zero moving with bounded landing derivative. Neither result requires a parameter velocity bound. The intersection argument above uses these preimages.

[Attracting area calculation](numerics/README.md). The search through `inventory` gives $|H|>1.50659040590281069635$ from 1,353,674,220 components. [Lean counts](MandelbrotArea/RadialSumInventoryExtended.lean) all 16,772,858 components through period 24. The area checks run outside Lean. [The direct correction test](RadialSum.md#testing-the-class-four-modulo-eight-directly) leaves both candidates open.

[A single point of positive frequency](Surgery.md#a-single-point-of-positive-frequency). Lean removes the countable exceptional set in the two-disk test. One point of positive relative frequency per continuum with repeated visits now suffices under the same slow trials. General existence of the trials and the frequency condition remain open.

[Attracting area calculation](numerics/README.md). An integer check of two Taylor coefficients and a wider search give $|H|>1.50658803321822$ through `sprouts` from 275,988,232 components. The calculation runs outside Lean. Both proposed values remain open.

[Relative frequencies in two disks](Surgery.md#coverage-from-relative-frequencies-in-two-disks). Under arbitrarily fine slow trials, a position-only test on critical orbit segments suffices. A failure requires a continuum with repeated visits to every neighborhood, yet outside a countable subset the fraction of visits in a smaller disk vanishes on excursions avoiding zero. The trials and exclusion of that behavior remain open.

[Attracting area calculation](numerics/README.md). The enlarged search and integer checks through `tier` give $|H|>1.50658703592389$ from 243,045,765 components. The checks run outside Lean. Both proposed values remain open.

[Coverage by testing only the critical orbit](Surgery.md#coverage-by-testing-only-the-critical-orbit). Given arbitrarily fine slow trials, failure would force the critical orbit to repeat both position and complex derivative to arbitrary relative accuracy after arbitrarily many blocks, with no intervening close approach to zero. This removes the time margin and tests on other orbits. The trials and exclusion of those long repetitions remain open.

[Computer-assisted lower bound](numerics/README.md). Integer disk arithmetic and disjointness checks on 54,307,341 attracting components give $|H|>1.50657432173726$. This computation is separate from the Lean certificate. It leaves both proposed values open.

[Coverage from visits in a derivative band](Surgery.md#coverage-from-visits-in-a-derivative-band). With interior trials, it suffices to bound the number of earlier visits whose remaining derivative lies between $1/24$ and $4$, at one point per nontrivial continuum. A separate inverse theorem for shielded families uses only past visits and holds outside a countable set.

[A lower bound on finite coefficient blocks](Research.md#the-contact-at-minus-three-quarters). Every doubling progression of exponents starting at 16 or above has infinitely many blocks with mass greater than $1/(10^6 k^3)$. The third logarithmic moment diverges. The resulting area test still admits both proposed values for the attracting area.

[Inverse branches and connected sets of failures](Surgery.md#inverse-branches-and-connected-sets-of-failures). With arbitrarily fine interior trials, coverage follows if failures of local lifting are totally disconnected. A counterexample would force one compact connected set of failures with simultaneous matching of return times at every scale. The trials and exclusion of that obstruction remain open.

[Arbitrary return times and matching gaps](Surgery.md#recurrent-paths-and-matching-return-times). A bounded count of visits before reaching a compact target now suffices to eliminate a point, regardless of elapsed time. In the interior case, the remaining paths avoid a fixed central disk. Returns without a uniform inverse require arbitrarily many matching critical visit gaps. These are necessary conditions for the obstruction, with the slow collisions and residual geometry still open.

[Long orbit segments can be removed from the geometry test](Surgery.md#beyond-every-fixed-multiple-of-the-original-time). Under interior slow collisions, failure of coverage forces control past every fixed multiple of the marked time, including new limiting positions outside the original prefix. The remaining test concerns points outside those segments and their finite chains of landings. General existence of the collisions and the residual geometry remain open.

[The multiplier condition has been removed](Surgery.md#removing-the-multiplier-condition). For slow collisions with a bounded local visit count, only the geometric tests near nonisolated excluded positions and at infinity remain. The proof uses the actual order-two poles of the parameter calculation. General existence of these trials and geometric bounds remains open.

[A single expanding collision](Surgery.md#a-single-expanding-collision-controls-all-isolated-positions) removes the local geometric test at every isolated prefix position. This still requires slow collisions and tests at nonisolated positions and infinity. Failure under those tests and an interior slow collision would force an unstable neutral return.

[Two simple real zeros](RadialSum.md#exactly-two-zeros-of-the-signed-correction) are the only zeros of the correction in the closed unit disk if the attracting area is at most 1.50714139. Both candidate values would imply [narrower intervals](MandelbrotArea/RadialSumWeightedZeroCandidates.lean) and rule out an affine numerator over an analytic denominator. The area ceiling and both candidate equalities remain unproved.

[Instability at a single strong revisit](Surgery.md#instability-at-a-single-strong-revisit) follows without a velocity or orbit geometry test. The [analytic return limit](MandelbrotArea/RimReturnPlaneDuoAnalytic.lean) cannot be conjugate to a rotation. For an interior collision, [new positions](MandelbrotArea/RimReturnPlaneDuoInterior.lean) must accumulate near an isolated limiting prefix point. Existence of the required collisions and general coverage remain open.

[Signs of the corrections](RadialSum.md#signs-on-both-sides-of-the-class-four-modulo-eight) are now determined for all three period classes if either proposed formula holds. The sum for periods indivisible by four is positive unconditionally. Both candidates require a negative sum for $4\bmod 8$ and a positive sum for multiples of eight. [Lean checks the selected components](MandelbrotArea/RadialSumWeightedBandVerified.lean) from their orbit data. The exact evaluation at weight one is still open.

[A delay before new orbit positions](Surgery.md#delay-before-a-new-orbit-position) holds after a return near a single strong visit. [Spacing](MandelbrotArea/RimReturnPlaneDuoSpacing.lean) needs no separation from predecessors or time margin. [Every interior trial](MandelbrotArea/RimReturnPlaneDuoTrial.lean) controls the normalized orbit for growing multiples of the original observation time. Slow motion and control of still later visits remain open.

[Separate regions](Surgery.md#coverage-using-separate-regions) suffice in the slow collision test. A [local condition](MandelbrotArea/RimReturnPlaneFlightLoose.lean) on the set left after removing those regions is needed only at excluded prefix positions and near infinity.

**Correction.** [A common lag](Surgery.md#a-common-lag-excludes-the-successive-pattern) forces any two sufficiently close isolated pairs to overlap in time. Lean [excludes the successive pattern](MandelbrotArea/RimReturnPlaneDuoImpossible.lean) under shielding alone for `InfiniteReturns`. The two-collision coverage test is therefore vacuous. The single-collision tests below use different hypotheses.

[Coverage using connected boundaries](Surgery.md#coverage-using-connected-boundaries) removes the dimension and projection tests. A [totally disconnected limit](MandelbrotArea/RimReturnPlaneFlightDisconnected.lean) suffices. Alternatively, [one clear region](MandelbrotArea/RimReturnPlaneFlightPassage.lean) can supply boundaries around just the initial punctures and infinity. Both tests still require the slow close visits.

The [weighted comparison](RadialSum.md#a-unique-weighted-comparison-below-an-area-ceiling) holds at exactly one interior weight if $|H|\le1.50682$. Each proposed unweighted value [requires a negative aggregate correction](MandelbrotArea/RadialSumWeightedModels.lean) at periods $4\bmod 8$. The area ceiling and the evaluation at $t=1$ remain open.

[Coverage from a single limiting critical orbit](Surgery.md#coverage-from-a-single-limiting-critical-orbit) gives an [interior-visit criterion](MandelbrotArea/RimReturnPlaneFlightDimension.lean) with no count or inverse-branch assumption. It needs slow close visits and a condition on the limiting orbit. If coverage fails at arbitrarily accurate slow clusters of bounded size, [deep late visits must account for a whole interval of limiting distances](MandelbrotArea/RimReturnPlaneFlightLength.lean).

[Coverage from local visit counts and inverse returns](Surgery.md#coverage-from-local-visit-counts-and-inverse-returns) replaces the global power bound on earlier inverse derivatives with a local visit count and a test on inverse branches of nearby returns. Slow motion is measured against the two visits’ own rates. The [transfer estimate](MandelbrotArea/RimReturnPlaneExchangeEstimate.lean) needs no growth bound. The new coverage criterion is conditional.

[Coverage from slow relative motion in a cluster](Surgery.md#coverage-from-slow-relative-motion-in-a-cluster) is another sufficient condition at shallow returns. It needs a power bound on earlier inverse derivatives and two close visits with slow relative parameter motion throughout their cluster. The [orbit estimate](MandelbrotArea/RimReturnPlaneTaylorVelocity.lean) controls the differential on every test window. Whether all infinitely renormalizable parameters satisfy a coverage test remains open.

[Six distinct first entries](Surgery.md#singularities-at-every-post-including-the-marked-value) eliminate the last restriction on the location of poles under failure of coverage. The [finite estimate](MandelbrotArea/RimReturnPlaneBranchFinite.lean) allows singularities at all normalized posts through the terminal time. It uses relative growth control on the remaining region.

At [shallow returns](Surgery.md#countably-many-singularities-at-shallow-returns) the set of limiting normalized posts is countable and has uniformly finite Cantor–Bendixson rank on each bounded disk. The single-chart [estimate](MandelbrotArea/RimReturnPlanePunctureFinite.lean) now allows arbitrary poles at every visit before first entry. This version needs a growth bound on the remaining region and does not allow an arbitrary singularity at the marked value.

The [odd-period correction](RadialSum.md#a-positive-correction-after-summing-all-odd-periods) is strictly positive. The [period-four correction](RadialSum.md#period-four-alone-exceeds-the-proposed-deficits) alone is more negative than either conjectured total. Both finite expressions therefore require positive net cancellation from the remaining periods. The full radial sum remains unevaluated.

A [single inverse chart](Surgery.md#a-single-inverse-chart-excludes-every-nonzero-entire-limit) now excludes any nonzero entire limit of rescaled differentials with vanishing transfer error under failure of coverage. Convergence on a dense open set suffices. The [finite estimate](MandelbrotArea/RimReturnPlaneFinite.lean) permits any prescribed growth bound. The remaining task for this approach is to control poles and growth for actual orbit differentials at shallow returns.

[Coverage from deep returns](RimReturn.md#coverage-from-deep-returns-with-no-energy-bound) now needs only a bound $E_n\le A$ and $|P_i|\ge L(A)|P_n|$ for all $i<n$ at infinitely many times. The [derivative moment assumption](TransferEstimate.md#removing-the-earlier-derivative-condition) has been eliminated. Arbitrarily small visits supplied by infinite renormalizability could still have earlier visits of comparable size. On the radial side, [two distinct finite candidates](RadialSum.md#a-finite-candidate-for-the-full-sum-and-a-falsifiable-test) pass the same empirical test. [Odd periods alone](RadialSum.md#obstruction-after-summing-every-odd-period) provably cannot account for the second candidate's correction. Neither candidate has been established.

[Coverage with slowly decaying energy](TransferEstimate.md#coverage-with-a-slowly-decaying-energy) needs only $E_n\le A$ and $W_n\le\exp(-C(A)\sqrt{\log(n+1)})$ infinitely often at a parameter without an attracting cycle. A [whole-return estimate](TransferEstimate.md#comparing-the-first-and-last-direction-through-a-whole-return) bounds integrated phase loss independently of the period. [The orbit counts](Surgery.md#the-remaining-mass-must-be-far-from-the-previous-minimum) and [near-neutral cycles](RimReturn.md#repelling-periodic-points-near-every-sufficiently-weak-return) constrain possible failures of coverage. On the radial side [one family of limits](RadialSum.md#a-uniform-limit-on-the-entire-positive-cut) now converges uniformly at every radius. The increment between $1/4$ and $2$ remains unevaluated.

[Coverage from a fixed gain](Surgery.md#coverage-at-any-sequence-of-fixed-gains-with-bounded-derivative) now holds at any exceptional parameter with bounded terminal derivative on that subsequence. All earlier-orbit assumptions have been removed. [A second criterion](TransferEstimate.md#a-component-of-the-exact-period-from-a-weighted-return) gives an attracting component of the exact return period from a sufficiently deep return with a bounded terminal derivative and positive weighted moment. It requires no gain. The [radial calculation](RadialSum.md#elementary-evaluation-at-the-first-singularity) gives the exact leading square-root singularity of the full transform at each prime. The integral over the rest of the cut is still needed.

[Relative derivative estimates](TransferEstimate.md#relative-derivative-estimates-at-a-deep-return) now compare every earlier rescaled return and orbit ratio with the final rescaled return. They require small weighted inverse derivatives and a deep return. The [radial transform](RadialSum.md#a-finite-elementary-rate-for-the-full-transform-on-the-inner-interval) has a finite elementary growth rate on its inner interval. The positive-ray jump remains open.

A [weighted inverse derivative test](TransferEstimate.md#a-deep-return-with-small-weighted-inverse-derivatives) gives $|s'_n|\to\infty$ and $d_n\to0$ along deep returns with bounded $|D_{n+1}|$ and $\sum_{i<n}|P_n/P_i|^2/|D_{i+1}|\to0$ at a nonattracting $c\in M$. The proof [removes double poles](MandelbrotArea/QuadCutComparison.lean) and [compares pairs of annuli](MandelbrotArea/QuadBandStack.lean). Whether the weighted test holds often enough remains open.

A [single disk for every iterate](Cubic.md#one-disk-for-all-iterates-in-an-attracting-component) gives a derivative estimate uniform in the number of laps and a [two-period test](Cubic.md#the-center-detected-by-a-small-derivative) for a weak derivative. There are [gaps in the finite critical orbit](RimReturn.md#uniform-holes-in-the-finite-critical-orbit) at shielded returns. At a fixed gain with bounded derivative, [an expanding return](Surgery.md#isolation-and-expansion-up-to-nearly-twice-the-second-time) is one of the two remaining alternatives in the product argument. The radial calculation evaluates [the positive-axis discontinuity with one inverse factor](RadialSum.md#the-discontinuity-itself-with-one-inverse-factor) as $-2\pi$ in the prime filter. The same test without that factor still needs to be evaluated.

[Precritical returns with any prescribed comparison factor](RimReturn.md#arbitrarily-prescribed-comparison-factor) now hold at every infinitely renormalizable parameter. For each $B>1$, one derivative bound works simultaneously for all those parameters. This [eliminates the no-supply alternative](Landing.md). The obstruction involving synchronized continuation radii remains. A new [parameter-space criterion](Cubic.md#a-surrounding-set-with-delayed-returns) gives coverage if there are surrounding sets without early comparable visits. The radial calculation gives a [closed form for an exterior limit](RadialSum.md#a-closed-form-for-the-exterior-cauchy-transform-limit) and a [sharp quadratic cutoff](RadialSum.md#the-sharp-support-of-every-inverse-response). The positive-axis jump needed for the unweighted sum remains open.

At [a fixed gain with bounded derivative](Cubic.md#early-matches-or-later-repetitions-at-a-gain), failure of coverage forces an early close match to the terminal orbit point or arbitrarily many nearly equal values and complex derivatives on a later arithmetic progression. The [localized count](Cubic.md#close-visits-to-the-terminal-point) applies to a disk of any relative radius. On the radial side [the first positive moments of the prime filter](RadialSum.md#the-first-nonzero-positive-moments-of-the-prime-filter) now have explicit leading terms at each fixed offset. Neither result settles the full problem.

A [local cubic bound](Cubic.md#a-local-cubic-bound-in-units-of-the-first-return-time) measures the derivative at a return in units of the first earlier return within a radius factor of 16. Weak derivatives at shielded returns force [arbitrarily many covering disks](Rescaling.md#weak-derivatives-and-variable-cutoffs) independently of parameter gains. The [Laurent moments of one projection](RadialSum.md#finite-evaluation-of-all-laurent-moments-of-one-projection) are now finite rational multiples of $\pi$ at every integer order. The mass on the positive axis still needs to be evaluated.

[One fixed disk](Rescaling.md#two-generations-of-chains-at-a-common-scale) can contain arbitrarily many smaller disks that each cover it by the first return map. This is a necessary condition along shielded returns with a fixed cumulative gain if coverage fails. [A rotational projection](RadialSum.md#a-common-projection-with-finite-support-for-every-inverse-moment) recovers the unweighted sum from its mass on the positive axis. All inverse moments from order two have finite support in the grouped series. The mass on the axis remains open.

[Chains of earlier centers](Rescaling.md#chains-across-the-full-diameter) must span nearly twice the nearest-center distance at late shielded returns on the boundary if coverage fails. [A single generation of roots](MandelbrotArea/RescaleClusterPhase.lean) obeys a related condition in the dynamical plane after a cumulative improvement. [Positive real products](RadialSum.md#positive-real-projections-select-equal-components-across-all-periods) select the contributions from equal components. Every fixed holomorphic moment of the resulting complex measures stabilizes after finitely many periods. The mass on the positive axis remains to be evaluated.

A [fixed gain at a shielded return](RimReturn.md#a-fixed-gain-at-a-shielded-time-suffices) suffices for coverage. If many smaller gains accumulate instead, [roots of one generation](RimReturn.md#cumulative-gains-force-dense-projections-of-one-generation-of-roots) have to fill intervals after projection. The [shortest enclosed period](Rescaling.md#the-remainder-at-the-shortest-enclosed-period) gives a separate test at the original parameter. The [Dirichlet norm of the summed reciprocal displacements](RadialSum.md#pairings-of-the-complete-traces) has squared value $7/36$. It includes products between different components. The area requires only the terms for each component paired with itself.

[Deep returns](Rescaling.md#rigidity-for-deep-returns-with-a-clear-invariant-core) now give a necessary condition for failure of coverage at boundary parameters. The rescaled critical value must vary arbitrarily little across each fixed smaller parameter disk when the return has a clear invariant core. The [radial work](RadialSum.md#closed-sums-on-all-laurent-diagonals-of-the-rational-functions) evaluates every fixed Laurent diagonal. The [residue needed for the area](RadialSum.md#which-coefficient-is-needed-at-a-real-pole) moves with the return order.

A [center formed from two short pieces](Rescaling.md#centers-formed-from-two-short-pieces) gives a new test for coverage. If it fails, a fixed change in nearest center distance forces a large derivative at a nearby preimage of zero. The [running product test](Rescaling.md#running-products-and-the-total-change-in-distance) bounds the combined effect of many small changes. The [radial calculation](RadialSum.md#a-single-critical-orbit-calculation-with-finite-polynomial-tests) now uses a single critical orbit for each return. The varying tests in the unweighted sum still require a finite evaluation.

The [nonrecurrent exceptional locus](Fatou.md) has zero area. Even pointwise, all parameters in `residual` have recurrent critical points on their Julia sets. The [rescaling argument](Rescaling.md) gives a conditional test for coverage using only critical derivatives, orbit distances and gains in proximity to centers. The [affine radial contribution](RadialSum.md) has a finite evaluation and the first nonzero correction occurs at period three. A [geometric error estimate](MandelbrotArea/RadialSumLags.lean) controls truncation in the generation difference, with all periods retained.

| Target | Main theorem in the namespace `MandelbrotArea.Periods` |
| --- | --- |
| Zero area of the exceptional set | [`exceptional_null_iff`](MandelbrotArea/Split.lean) |
| Growth at almost every parameter | [`rate_ae`](MandelbrotArea/Rate.lean) |
| Area carried by the remaining boundary | [`boundary_reduction`](MandelbrotArea/Targets.lean) |
| Sum from rational counts | [`Grid.inside_limit`](MandelbrotArea/Count.lean) |
| Arithmetic test of zero area | [`Grid.zero_iff`](MandelbrotArea/Count.lean) |
| Sum from repeated period tests | [`lambert_endpoint`](MandelbrotArea/Lambert.lean) |
| Simultaneous test of both goals | [`joint_iff`](MandelbrotArea/Targets.lean) |

Write $f_c(z)=z^2+c$, $P_n(c)=f_c^{\circ n}(c)$ and $M=\{c:(P_n(c))_n
\text{ is bounded}\}$. Use planar Lebesgue measure throughout. Let $T_q$
be the parameters at which $f_c^{\circ q}$ has an attracting fixed point.
Let $H_q$ be the part of $T_q$ outside all earlier tests. Put

$$
H=\bigcup_{q\ge1}T_q,\qquad E=M\setminus H,\qquad
S=\sum_{q\ge1}|H_q|=|H|.
$$

In Lean $T_0$ is empty. The sets $H_q$ group the attracting components
by exact period. Counting each parameter at its first successful period
avoids duplicating cycles when $T_q$ also detects smaller periods.
See [AllPeriods.lean](MandelbrotArea/AllPeriods.lean) and
[Divisors.lean](MandelbrotArea/Divisors.lean).

## Two separate obstacles

[Split.lean](MandelbrotArea/Split.lean) proves the following identities.

$$
\begin{aligned}
|E| &= |\partial M|+|\operatorname{int} E|,\\
\operatorname{int} E &= \operatorname{int} M\setminus\overline H,\\
S &= |\operatorname{int} M|-|\operatorname{int} E|.
\end{aligned}
$$

Consequently

$$
\boxed{|E|=0\ \Longleftrightarrow\
   |\partial M|=0\ \text{ and }\ \operatorname{int}M\subseteq\overline H.}
$$

The first equality is the substantive step. A general closed subset
of the plane can have a boundary of positive area inside another
closed set. Here the portion of the boundary of $E$ interior to $M$
has measure zero. The proof uses the dynamics.

1. [Stability.lean](MandelbrotArea/Stability.lean) uses the divided
   difference of an iterate to obtain a single contracting disk for
   nearby parameters. Thus $H$ is open and $\partial M\subseteq E$.
2. [Eliminate.lean](MandelbrotArea/Eliminate.lean) and
   [Neutral.lean](MandelbrotArea/Neutral.lean) use a double resultant.
   A cycle with multiplier modulus $r$ gives a pair of periodic points
   at $c,\bar c$ whose multipliers multiply to $r^2$. For any fixed
   $q\ge1$ and $0<r\le1$, the polynomial condition fails at the origin.
   Restrict it first to the real line, then to vertical lines. Almost
   all vertical lines have only finitely many solutions. Fubini gives
   area zero. Taking $r=1$ and a countable union over $q$ removes all
   neutral cycles, including irrational rotations.
3. [Residual.lean](MandelbrotArea/Residual.lean) also removes all
   parameters where two distinct critical iterates agree. The polynomials
   have different degrees. Almost every point of $E$ has an infinite
   critical orbit and every periodic point is strictly repelling.
4. [Continuation.lean](MandelbrotArea/Continuation.lean) considers such a
   point $c$ in the interior of $M$. If an attracting parameter $a$ is
   sufficiently close, there is a closed disk in $M$ centered at $a$
   containing $c$ in its interior. For some $m,q$, $q>0$, the differences

$$
g_n(w)=P_{m+q(n+1)}(w)-P_{m+qn}(w)
$$

decay geometrically on a neighborhood of $a$ and have modulus at most
four on the disk. Apply the maximum modulus principle to
$g_n(w)/(w-a)^j$ on an annulus. For every $j$, the resulting upper bound
at $c$ is eventually $4(|c-a|/R)^j$, with $R$ the outer radius.
Thus $g_n(c)\to0$. Yet on the compact dynamical disk of radius two,
a sufficiently small return to a point with a repelling fixed-point
limit cannot decrease on the next step. This follows by continuity
of the divided difference on the diagonal. The nonzero gaps cannot
converge to zero, giving a contradiction.

This leaves two genuine problems. The boundary-area question is
explicitly posed in the [introduction of Astorg et al.](https://www.idpoisson.fr/astorg/papiers/lebesgue.pdf#page=2).
Even an affirmative zero-area result for the boundary would still leave
the possibility of open regions in $M$ without attraction.

## A restriction at almost every possible exceptional parameter

[Rate.lean](MandelbrotArea/Rate.lean) proves, simultaneously for every
fixed order $k\ge0$ at almost every $c\in M$,

$$
\boxed{\lim_{n\to\infty}
  \frac{\big(\log\max\{1,|P_n^{(k)}(c)|\}\big)^3}{n^2}=0.}
$$

The derivative is with respect to the parameter. The equivalent
growth estimate is $\log^+|P_n^{(k)}(c)|=o(n^{2/3})$.
It is stronger than the subexponential bound from
[Density.lean](MandelbrotArea/Density.lean).

* In [Shells.lean](MandelbrotArea/Shells.lean), define the escape shells
  $B_n=\{w: |w|\le5/2,\ 5/2\le |P_n(w)|\le7/2\}$.
  After a visit the next modulus is at least $15/4$ and subsequent
  moduli exceed $7/2$. The shells are disjoint and have finite total area.
* [Enlargement.lean](MandelbrotArea/Enlargement.lean) enlarges every disk
  of radius at most one contained in $B_n$ by $K\ge1$ about its own center.
  Vitali covering bounds the area of the union by $16K^2|B_n|$.
  With $K=256\cdot 2^j$, the weighted total over $n,j$ using weights
  $8^{-j}$ is finite. This gives a choice of scales at almost every
  parameter.
* Suppose $|P_n|\le3$ on the disk of radius $R\le1/4$ about $c\in M$.
  If the next iterate exceeds three in the disk of radius $(1-d)R$,
  it reaches modulus three somewhere in that disk. Schwarz's lemma
  gives a disk of radius $dR/96$ inside $B_{n+1}$. Taking $d=2^{-j}$,
  its enlargement would contain $c$. Avoiding those enlargements yields
  radii $R_n=\delta\prod_{i<n}(1-d_i)$ with $\delta>0$, $0\le d_i\le1/2$,
  $\sum_i d_i^3<\infty$, and $|P_n|\le3$ on the whole disk of radius $R_n$.
* The inequality $(\sum_{i<n}d_i)^3\le n^2\sum_{i<n}d_i^3$ applied to
  tails gives $\sum_{i<n}d_i=o(n^{2/3})$. Cauchy's estimates give the
  result at every fixed order.

[Targets.lean](MandelbrotArea/Targets.lean) proves that the part of
$\partial M$ satisfying these restrictions still has the entire boundary
area. Nothing here rules out a positive area of such slowly growing orbits.

### A separate dynamical implication

Write $D_n=(f_c^{\circ n})'(c)$, where the derivative is in the dynamical
variable. [Expansion.lean](MandelbrotArea/Expansion.lean) proves

$$
\frac{P_n'(c)}{D_n}=\sum_{j=0}^n D_j^{-1}
$$

when the denominators are nonzero. At a parameter with subexponential
parameter derivatives, eventual growth $|D_n|\ge b^n$ for some $b>1$
would force the absolutely convergent sum to vanish.
[Avila, Corollary A.4](https://arxiv.org/pdf/math/0109172#page=9)
gives nonvanishing in the summable case.
[SummableTransversality.lean](MandelbrotArea/SummableTransversality.lean)
now proves this for the quadratic family in $M$ by studying the pole
series on the exterior. Applying the conditional Lean corollary
**ae_no_expansion_of_nonvanishing** gives **ae_no_expansion** without
an external premise.

## Computing the sum without component areas as inputs

For each $n$, tile $[-3,3)^2$ by half-open squares of side $h=2^{-n}$.
Let $A_n$ count the squares accepted by the contraction test and $B_n'$
count those certified to escape. The implementation uses rational
arithmetic. [Count.lean](MandelbrotArea/Count.lean) proves

$$
\boxed{
S=\lim_{n\to\infty}4^{-n} A_n,\qquad
|E|=\lim_{n\to\infty}\bigl(36-4^{-n}(A_n+B_n')\bigr).
}
$$

These limits are unconditional. They are not finite closed forms.

For the implementation, see [Arithmetic.lean](MandelbrotArea/Arithmetic.lean).
At a lower left corner $a$, set $\eta=2h$. For each $0\le q,m,j\le n$,
put $p=P_m(a)$ and $r=2^{-j}$. Start $z_0=p$, $D_0=1$. Iterate

$$
z_{i+1}=z_i^2+a,\qquad D_{i+1}=2z_iD_i,\qquad
e_{i+1}=(2+|z_i|^2+|D_i|^2+2e_i)e_i+\eta .
$$

Use $e_i(r)$ and $e_i(0)$ to distinguish the two initial radii.
A square is accepted if one triple satisfies

$$
|D_q|^2<1/16,\quad |z_q-p|^2<r^2/16,\quad
e_q(r)<1/4,\quad e_q(0)<r/4.
$$

[Certificate.lean](MandelbrotArea/Certificate.lean) proves that the
entire square then shares a contracting disk. Conversely, take a
multiple of an attracting period with multiplier modulus below $1/4$.
Choose a small trapping radius and approximate the periodic point by
a critical return. Strict inequalities persist at nearby corners as
the mesh shrinks, so every attracting parameter is eventually covered.

For the escape test put $p=a$ and $e_0=\eta$. A square is excluded
if $|P_m(a)|^2>(2+e_m)^2$ for any $m\le n$. Every escaping parameter
in the initial square is eventually excluded.
[Cells.lean](MandelbrotArea/Cells.lean) derives the area limit using
intersections of tails. The selected sets need not be nested.

The algorithm is designed for exact proofs. Exhaustive grids and exact
rational orbits become expensive very quickly. The proof supplies no
rate of convergence to zero for the gap. In particular,
**Grid.zero_iff** reduces the first problem to
$\forall j\,\exists n,\ 36-4^{-n}(A_n+B_n')<2^{-j}$.
A finite computation alone cannot establish this statement.

## Cancellation at the endpoint

[Lambert.lean](MandelbrotArea/Lambert.lean) gives a second approach.
For $0\le x<1$ put $L(x)=\sum_{n\ge1}|T_n|x^n$.
Each exact period $q$ is detected precisely at its positive multiples,
so $|T_n|=\sum_{q\mid n}|H_q|$. Hence

$$
L(x)=\sum_{q\ge1}|H_q|\frac{x^q}{1-x^q},\qquad
2L(x)-4L(x^2)=\sum_{q\ge1}|H_q|\frac{2x^q}{1+x^q}.
$$

The last weights are in $[0,1]$ and tend to one. Lean proves

$$
S=\lim_{x\uparrow1}\left(2L(x)-4L(x^2)\right).
$$

The divergence cancels exactly. The remaining finite limit is unevaluated.

## How to test a proposed answer

For $a_n=4^{-n} A_n$ and $u_n=36-4^{-n}B_n'$, the last two results in
[Targets.lean](MandelbrotArea/Targets.lean) are

$$
\bigcap_n [a_n,u_n]=[S,|M|],
$$

$$
\boxed{
|E|=0\ \text{ and }\ S=K
\quad\Longleftrightarrow\quad
\forall j\ge0\ \exists n\ge0:\quad
K-2^{-j}<a_n\ \text{ and }\ u_n<K+2^{-j}.}
$$

The second test needs a proof uniform in $j$. Simply placing a candidate
inside every interval would leave open a positive gap. For the build
commands and dependency pins, see the [README](README.md).
