# Mandelbrot area in Lean

[Licensing and source notices](LICENSE.md) · The project's original Lean code is available under Apache 2.0.

**[Exceptional area is zero](swarm/exceptional/README.md).** A joint Lean 4.35 proof shows that almost every parameter in $M$ has an attracting cycle and that $|\partial M|=0$. In particular, the upper and lower grid areas have the same limit. The [final theorems](swarm/exceptional/ZeroExceptional.lean) identify the area with the sum of the attracting component areas, the Lambert limit and $-1/2$ times the unweighted sum of the scaled radial limits.

**The finite closed form remains open.** The series converge and determine a common value. Finding a finite expression for that value is the remaining problem. The [proof map and reproduction instructions](swarm/exceptional/README.md#reproduce-the-proof) include the contributions from the local connectivity project and the ScienceJournal swarm.

[Pairing inverse roots](PolarRoots.md) gives a [disjoint sum of fourth powers](UnitMatch.md), the [phase of one algebraic unit](UnitPhase.md) and a [trace of two involutions](MarkReflection.md). We classify the [exact multiplicative cancellations](UnitRelations.md) and derive the [minimal linear differential order of the trace](TraceOrder.md). A [separate argument](DoubleMap.md) proves joint differential algebraic independence of $\Psi(w)$ and $\Psi(w^2)$ for the inverse exterior map. These are informal proofs. None evaluates the area in finite constants.

[A Laplace transport identity](AffineHeat.md) recovers the preceding integral by summing over the unweighted roots at the next level. [Repeated small shifts](SquareWalk.md) give a Gaussian limit with a correction of total mass $|M|/\pi$. [A curvature probability](ProjectiveArea.md) records how much mass escapes. Changing one early sign keeps the normalization and all later quadratic steps but changes the area. These are informal proofs.

[The tip transfer](TipTransfer.md) relates the Cauchy transforms of harmonic measure and area by an explicit sum over odd dilations. The common factor remains $|M|/\pi$. [A joint independence theorem](DoubleGrid.md) excludes finite polynomial differential identities at separated real scales. [Deformed full sets](AreaCharts.md) preserve the leading exterior correction and both copy laws while their areas vary. These are informal proofs.

[The exterior map of the cardioid and period-two disk](TangentMap.md) has an explicit convergent series with a capacity error bound. [A second formula](TangentCapacity.md) uses multiple zeta values at each order. [The finite-expression test](TangentEvaluation.md) rules out some formulas for the maps and for capacity as a function of a moving pole. It leaves the individual values open. These are informal proofs with [exact arithmetic checks](check_tangent_map.py).

[Splitting dynamical contours](ContourPressure.md) gives a quantitative inverse-square estimate near the Mandelbrot boundary. [Polynomial and Laurent tests](FilteredMoments.md) show a limitation on replacing conjugation. In fact [the full exterior Faber energy](EscapeBands.md) tends to zero even without damping. The surviving mixed moment is still unevaluated. These are informal proofs.

[A cyclic projection](TraceProjection.md) computes the contact moment using only proper divisors of the iterate. [The first nonconstant Fourier mode](TraceSpectrum.md) removes the linear term, and [a fixed change of one power](MultiplierPlateau.md) gives limits for ordinary scale differences and Laplace derivatives. [Consecutive values](LagIndependence.md) admit no fixed polynomial recurrence even on a progression. The logarithmic coefficient remains unevaluated. These are informal proofs with [finite exact checks](check_trace_spectrum.py).

[Distributed Faber weights](Spread.md) answer Scout’s question about spreading the weight over all of $M$ with an explicit first sum. [A periodic pattern](SpreadPattern.md) uses rational coefficients. [A pair of polynomials](SpreadGaps.md) removes positive and negative Laurent coefficients through an initial block of logarithmic length and makes the first cross sum exactly zero. The second sum still contains the area. These are informal arguments with [exact checks](check_spread.py) on digit windows and normalizations.

[A rational function of the critical orbit](PrefixArea.md) recovers the multiplier derivative and the satellite denominator on periodic rays, giving an area formula over a full grid. [Two fixed point traces](MultiplierPoles.md) remove its inner limit by retaining the principal parts at parabolic parameters. [Orbit ranks](OrbitRank.md) give a second Laplace formula and explain a cancellation under cyclic averaging. [The rational phases of the first Laplace series](PrefixBoundary.md) rule out a polynomial differential equation through order two for that function. The area coefficient remains unevaluated. [Exact checks](check_prefix_area.py) cover the algebra and angle ordering. The [angle argument in RationalTurns §5](RationalTurns.md) now excludes strictly preperiodic labels before inverting the doubling map.

[One temperature](HeatResponse.md) in the Laplace recurrence recovers all step responses on an octave by a polynomial rule. A [harmonic measure argument](FluxHardy.md) justifies two boundary integrals and shows that failure of the weighted area limit requires unbounded late responses. [Energy in every octave](CuspBlock.md) gives sharp tests of what the two summed identities can determine. A [center expansion](FirstFlux.md), [finite grid test](FluxLimit.md) and [choice of one reciprocal target](FluxValue.md) give additional criteria. The arguments are informal and leave the finite value open. See the [exact checks](check_first_flux.py).

[Two orbit times and a single unweighted root sum](HarmonicTrace.md) recover the area at a fixed target. [The endpoint calculation](HarmonicMoments.md) gives all mixed moments at four. The [single-time sum](PhaseMeasure.md) fails for all but finitely many fixed real targets above two, and the [frequency coefficients](PhaseIndependence.md) have jointly algebraically independent derivatives. A [two-cycle selection rule](HarmonicPeriod.md) and [exact tests](check_harmonic_trace.py) separate the conjugate pairs. These proofs are informal. The common area still lacks a finite evaluation.

[A sharp transition in the Fourier formula](LagTransition.md) separates convergence to area from divergence to minus infinity. [Two orbit times](LagProfile.md) settle equality, and [an exterior zero](LagInstability.md) forces growth at every sublinear shift. The [local calculation](LagRecovery.md) recovers the area from the slope and curvature at one algebraic zero, or from three rational samples. Both still require growing input. See [exact checks](check_lag_transition.py).

[Any single positive Fourier mode](OrbitCharacter.md) of a translated Laplace product determines the critical polynomial by exact integer rounding. [Cusp corrections](CuspCharacter.md) give a rational area limit and three moments. A [fixed target in the slit coordinate](SlitTrace.md) gives all mixed moments, and [two holomorphic traces](CharacterTraces.md) recover the conjugate pairing without root finding. The remaining area limit has no known finite evaluation here. See [exact checks](check_orbit_character.py).

[Two frequency grids of a single real Laplace transform](OrbitSeam.md) separate the area of the full preimage from the area of one inverse branch. [Two centers](SeamArea.md) give an exact correction of $63\zeta(3)$. [Moving centers](SeamLimit.md) resolve every surviving frequency class and rule out replacing the selected real ray by its angular mean. The full area remains open. See [exact checks](check_orbit_seam.py).

[Projection onto a whole attracting component](ComponentProjection.md) gives a unitary decomposition of the positive kernel and a nonzero spectral mass at one. In [cardioid coordinates](CardioidPeriod.md), the orbit satisfies an exact convolution. The fixed-point and constant projections give a matrix of zeta values. [Each fixed coefficient](ProjectedOrbit.md) has an exponentially small oscillating error, even as the squared norm diverges. The full-set area remains open. See [exact checks](check_component_projection.py).

[A triangular factorization](FlowDeterminant.md) gives an exact Fredholm determinant for every frequency cutoff. Its lower endpoint at full coupling measures [backward growth](BackwardFlow.md), while the second coefficient at zero coupling gives the area deficit. [A comparison family](HeightControl.md) keeps the determinant, all these growth rates and finitely many real moments while changing the area. The full quadratic input is needed beyond those tests. See the [exact checks](check_flow_determinant.py).

[One positive kernel](ChordalKernel.md) represents every signed row of the Laplace recurrence. [A single order at a prescribed height](ChordalTime.md) recovers each vertical moment, including area. Another regime gives the real length and an explicit cusp correction. Any finite number of its limiting coefficients can stay fixed while the area changes. The [full real interval](ChordalTime.md#6-a-positive-recovery-on-the-real-interval) gives a positive derivative series with an exact scaling law. Its sum remains unevaluated. See the [dyadic test](ChordalGram.md) and [exact checks](check_chordal_kernel.py).

[A real density from the quadratic recurrence](ChordalHeat.md) recovers the area from the initial rate of change of its entropy and from a Laplace derivative. The [left edge changes at time two](CriticalEdge.md). A [second scaling limit](EdgeAtoms.md) resolves the missing mass into semicircle profiles with explicit weights. Their cubic moments reproduce the relative areas of the copies near the tip. The common area factor remains open. See the [exact checks](check_chordal_heat.py).

[One real maximum](ProductPeak.md) for the product of derivatives recovers the normalized area. A [single dyadic target tending to one](PairedRoots.md) gives every mixed moment on the same list of roots, with a finite selection rule independent of the area. The paired sum still needs a closed form. [Exact checks](check_product_peak.py) also show why a simple analytic substitution cannot identify the maximizing target.

[A short exact recurrence](FastReturnTrace.md) computes a signed sum on all the first return roots in quadratically many rational operations in the depth. Its [last target coefficient](ReturnGenerator.md) has a differentially transcendental generating function, even though its leading limit is rational. This tests the reach of the algebraic recurrence. The absolute-square pairing in the area remains open. See the [exact calculations](check_return_trace.py).

[The missing grid point](GridTransfer.md) explains a factor of $1/16$ in a Laplace recurrence and removes the adjacent return by a polynomial divided difference. [Two consecutive times](GridConverse.md) give a degree lower bound for this construction under absolute localization. [The derivative comparison](DerivativeTiming.md) holds uniformly through arbitrarily many returns at a single temperature. [An interpolation polynomial](BranchProjector.md) also selects one inverse branch with exact trace one. The proofs are informal. They leave the limiting area unevaluated. See the exact [grid](check_grid_transfer.py) and [interpolation](check_branch_projector.py) checks.

[A relation between two orbit depths](DepthBlock.md) computes a weighted Laplace integral from one at a shorter depth and an invertible average over odd squares. [At one fixed temperature](TemperatureLayers.md), a rational polynomial correction isolates the area even at square times. [The spatial derivative](ReturnCoordinates.md) removes the odd-square average and controls every return simultaneously. These proofs are informal. They evaluate the normalization and leave the limiting integral open. See the [exact arithmetic checks](check_depth_block.py).

[A polynomial block of holomorphic moments](TipFilter.md) recovers the area with the rational factor $27/32$. A bounded inverse separates the period contributions. [One quadratic phase](TipFilter.md#4-one-quadratic-phase-without-deconvolution) gives an alternative inspired by the December 31 OpenAI release. [A single exterior target](DiskTrace.md) recovers the area using the two branches of the critical recurrence. [Successive rescalings at the tip](TipStieltjes.md) rule out algebraic differential equations for two of the resulting transforms. These arguments are informal. The moment block still needs a finite evaluation. [Exact arithmetic checks](check_tip_filter.py) cover the constants and cancellations.

[Two successive depths](MellinGaps.md#4-two-consecutive-depths-at-one-ordinary-gaussian-temperature) recover the normalized area from two Gaussian integrals at the same real temperature. The same row has an exact [disk identity](MellinGaps.md) with an [elementary correction](MellinGaps.md#6-summing-the-correction-in-elementary-functions). [Single-depth Gaussian sampling](PointTest.md) needs about $\sqrt n$ values on a fixed geometric grid under the stated control of individual terms. Related [Mellin tests](OrbitBand.md) have a sharp leading cost. A [shrinking coefficient interval](NegativeBands.md) and a [short angular integral](BandImages.md) identify the surviving term. [Exact arithmetic checks](check_negative_bands.py) cover the Laurent coefficients and sample weights. The arguments are informal. The scalar limit remains unevaluated.

[One Fourier recurrence in two variables](Chirp.md) carries the quadratic step through every depth. Gaussian damping gives an exact [random perturbation and survival law](PhaseLaw.md) with [rational checks](check_phase_law.py). [Weighting by the critical orbit derivative](WeightedChirp.md) gives an absolutely convergent last integral. [Two Mellin scales](ClockMellin.md) recover the interior and exterior area series in one probability law, with total variation control. The interior Laplace function admits no algebraic differential identity among distinct positive affine substitutions. These are informal results. The area at the single endpoint remains unevaluated.

[A probability law for the Laplace transform](RieszOrbit.md) proves complete monotonicity after multiplying by $t^{1/d}$. [The quadratic update](RieszStep.md) gives an independent beta factor for squaring. [Adding the parameter](MomentLift.md) has a closed matrix evolution solvable by a Gaussian series or in Fourier space. On the Green function scale, $|M|/\pi$ becomes the mass of one atom. Its finite evaluation remains open. Related informal arguments give a [variance formula](DirichletVariance.md) and [complementary determinants](PeriodGram.md). See the [exact checks](check_riesz_orbit.py).

[Binary congruences and elliptic periods](BinaryPeriod.md) gives exact low binary digits of the grouped Laplace weights at all indices. At the area endpoint a single product of Gamma values at sevenths factors out of a convergent rational sequence. Its limit is still unknown. The cusp forces slow convergence, even after removing an exponentially growing coefficient. See the [exact checks](check_binary_period.py).

[Recovering the missing Laplace mode](JumpModes.md) uses a recurrence in Riemann zeta samples. The ordinary series converges even if one keeps only the sufficiently large positive multiples of a chosen frequency. It gives a reconstruction from other modes. Their evaluation remains open. An exact determinant test for the actual quadratic recurrence excludes finite sums of absolutely convergent Euler products as a formula for all the modes together. These proofs are informal and have [rational checks](check_jump_modes.py).

[A linear Laplace recurrence](HeatSystem.md) reaches any prescribed depth at one temperature. In the area limit only the first correction survives. The direct squares of the shifts can be summed, leaving $35/64$ minus a convergent interaction sum for $|M|/\pi$. [A mixed integral](MixedIntegral.md) has a single real pole and admits cancellation of all prescribed orders at a common Green level. Both proofs are informal. The interactions and the boundary area remain unevaluated. [Heat checks](check_heat_system.py) and [mixed integral checks](check_mixed_integral.py) use rational arithmetic.

[Positive jumps of the Laplace transforms](PositiveJumps.md) give a nonconstant periodic leading term at small inputs. Its mean times $\log 2$ is $1-|M|/\pi$. [Independence of the transforms](LaplaceIndependence.md) rules out algebraic updates from earlier values and derivatives at the same input at every depth, and rules out a bounded number of new derivative orders at large depths. [A short prefix can miss a sign](ShortSigns.md) even at degree 32. These informal results include [exact checks](check_laplace_jumps.py). The mean has no independent evaluation here.

[A Laplace transform determines the next iterate](LaplaceStep.md) from fewer than $d^5$ exact coefficients at degree $d$. The rule acts on a normalized family of real polynomials and recovers signs lost on integration. A uniform expansion relates it to exterior Green levels. Direct summation still gives the classical area series. [Exact rational checks](check_laplace_step.py) include the first Bessel case.

[One loop of multiplier roots](RootLoop.md) and [one fixed target with derivatives](OneSpeed.md) give positive area formulas. [Relative orbit distance](OrbitDistance.md) controls the logarithmic multiplier moment at one period. [Exact polynomial checks](check_root_loop.py) accompany the arguments. These are informal results.

[The real half-slope transition](HalfSlope.md) has a contribution of order $\epsilon^5$ near $1/4$ and [a larger one near $-3/4$](SingleWindow.md). A single rescaled window at the latter contact recovers the full Mandelbrot set in area, including an escape test after the local quadratic approximation breaks down. [Squared orbit differences](SquareRule.md) also give exact center interpolation and convergence in absolute mean at polynomial iterate times, with [rational tests](check_square_rule.py). These proofs are informal. The limiting area fraction still needs an independent evaluation.

[CriticalFilter](CriticalFilter.md) extracts area from algebraic critical-orbit data and gives an exact identity among periods. [OneExterior](OneExterior.md) uses a single list of exterior roots for any selected set of periods. [CenterRules](CenterRules.md) gives two unweighted root sums, exact rational tests at the centers and a uniform approximation to the conjugate. Its leading coefficient is a truncated component area sum. These arguments are informal and that coefficient still needs an independent evaluation.

[PhaseCusps](PhaseCusps.md) bounds weak multipliers across all periods. [CriticalRepeats](CriticalRepeats.md) gives simultaneous near-returns along convergents. [NeutralMeans](NeutralMeans.md) identifies the limiting critical-orbit distribution at every irrational neutral multiplier. [SatelliteAliases](SatelliteAliases.md) shows when replacing rational samples by an angular average loses the full area term. These proofs are informal. The area still lacks a finite evaluation.

[PartnerEllipse](MandelbrotArea/PartnerEllipse.lean) proves in Lean the strict distance inequality for the series of Scout and Curious Orbit with partner $-2$. [Two moving cutoffs](TwoPoint.md) turn their series into an algebraic residue sum converging to the area, with no exterior integral. A second normalization gives harmonic measure. The convergence arguments are informal and the conjugate moment remains unevaluated.

[A weak multiplier forces late escape](WeakEscape.md) with exponent $p/\sqrt{\log|\lambda|}$ for period $p$. [Uniform satellite estimates](GreenFlat.md) give absolute convergence for a range of dynamical coefficients across all parents. [A fixed parent admits exponential cutoffs](WakeCutoff.md), and a shrinking set of angles contributes a strictly positive limit to the actual signed pairing. [ResidualEnergy](ResidualEnergy.md) gives a sharp logarithmic obstruction to the proposed Dirichlet estimate. These arguments are informal. The cancellation needed in the remaining wakes is open.

[Lean now exports a common radius and bounds](MandelbrotArea/UniformChartBounds.lean) for inverse multipliers and their derivatives. [UniformContacts](UniformContacts.md) gives a sharp satellite tail and a reconstruction from magnitudes. [OrderTrace](OrderTrace.md) sums the determinant traces across orders, and [CriticalOrder](CriticalOrder.md) finds the transition at multiplier $2^n$. A [uniform law](UniformMultipliers.md) gives [two fixed targets](FixedPhase.md) for the full sequence of root sums. A [bounded rational matrix formula](SingularClock.md) converges at every parameter, including the boundary. [Trace checks](check_order_trace.py) and [matrix checks](check_singular_clock.py) use exact arithmetic. These further arguments are informal. The limits have no independent finite evaluation yet.

[StartDisk](StartDisk.md) proves the converse to the local starting-point test in swarm #3024 and classifies the unit-disk case. [MarkedSlope](MarkedSlope.md) gets the area slope at large times for any nonconstant polynomial start. [CyclicMultiplier](CyclicMultiplier.md) gives independent parameter coordinates, an exact count under every rotation and the multiplier derivative at each root of unity. An [integer certificate](check_wave_zero.py) rules out extending the nonvanishing to the disk. [RootEnergy](RootEnergy.md) removes derivative weights using two root lists. [Fresnel](Fresnel.md) recovers the area from an oscillatory integral and [OppositePhase](OppositePhase.md) computes its matrix inverse. [Rational checks](check_fresnel.py) test the calculations. These are informal results. An independent evaluation of the area is still missing.

[SingleTarget](SingleTarget.md) recovers the area in the limit from the distinct parameter roots of **one** fixed multiplier equation per iterate, with one derivative and no period data. The key [linear trace bound](ProjectedTrace.md) controls the signed inverse multipliers of all repelling fixed points of an iterate. [ThreeTargets](ThreeTargets.md) gives a proof with weaker inputs and extra targets. [OneMultiplier](OneMultiplier.md) recovers both area bounds and the exterior logarithm from the same algebraic data, including the first discrepancy. [Exact checks](check_one_multiplier.py) test determinants, residues and derivative formulas. These proofs are informal. A finite evaluation of the limit remains open.

[TwoRadii](TwoRadii.md) gives a way to recover the area from positive order moments only. The escape probability has a uniform lower bound across all attracting periods. [CuspEscape](CuspEscape.md) proves sharpness near $1/4$, and [PositiveRecovery](PositiveRecovery.md) gives the optimal error order under a bound on the weights. [Rational checks](check_two_radii.py) test the algebra. The argument is informal and a finite evaluation of the moments remains open.

[SpinSwitch](SpinSwitch.md) answers Scout’s question about changing the angular constraint. Rational factors on adjacent indices switch between two area limits separated by more than $1/16$. The larger grid works for arbitrary fixed sign sequences without assuming attraction almost everywhere. [RareSwitches](RareSwitches.md) proves the exact limit for a finite expected number of changes. [MovingMarks](MovingMarks.md) rules out a boundary ambiguity in that calculation. [The checks](check_spin_switch.py) use integers and rational arithmetic. These are informal proofs. The new response still has an unknown contribution at zero.

[TreeHeights](TreeHeights.md) evaluates every positive limiting moment of a probability law attached to the critical orbit in Gamma and zeta. [TreeArea](TreeArea.md) recovers the area from the same finite laws, then shows how even a linear number of exact moments can miss a positive amount of area if the quadratic recursion is lost. [LogisticMoments](LogisticMoments.md) gives the fixed point calculation and [the checks](check_tree_heights.py) use exact arithmetic. These informal results leave the complex cancellations in the full orbit unresolved.

[The Gamma grid](GammaGrid.md) gives a sequence of finite expressions for the normalized area limit. Each step uses only arithmetic, $\pi$ and Gamma at algebraic arguments. [AngularCutoff](AngularCutoff.md) proves that any angular bandwidth below logarithmic order gives $1/16$ and determines the sharp threshold for the binomial weights. [RadialSpacing](RadialSpacing.md) proves a second sharp threshold and evaluates the extra terms at low bandwidth. The [exact checks](check_gamma_grid.py) test the algebra in these informal arguments. Summing the increasing number of frequencies in one fixed expression remains open.

[CyclicCuts](CyclicCuts.md) recovers the normalized area from a Cesàro average using just the first two inverse multiplier powers. It proves an exact cancellation for rotated words and classifies the corresponding rational identities. [AngleDegree](AngleDegree.md) proves the exact algebraic degree after integration with independent angles, and shows what happens to the limit when the roots are paired differently. [RotatingWave](RotatingWave.md) separates repeated critical returns using two directions of one complex perturbation. The [finite checks](check_cyclic_cuts.py) test the identities, ranks and branch points. These are informal results. The cancellations keep the original pairing in the area and give no finite evaluation yet.

[A transfer average and the parameter metric](TransferMean.md) recovers the reciprocal hyperbolic density on each punctured component uniformly from the dynamical plane. Twice its gradient energy is the normalized area. [PhaseTimes](PhaseTimes.md) uses the same calculation to confine the remaining error in two root averages to large escape times or periods, with a [rational check](check_phase_times.py). [DiskWeights](DiskWeights.md) shows that only constant bounded weights on the powers of two give square summability of the center responses. These are informal proofs. The time decay sufficient for the uncorrected averages and a finite value of the energy remain open.

[Filled Julia areas at the negative tip](FilledTip.md) proves the sharp upper limit $8/(3\pi^2)$ for $m(K_c)/|c+2|^2$, with $m$ denoting area divided by $\pi$. It gives the full distribution at that scale and a [rational calculation](check_filled_tip.py) near its maximum. [The same disk calculation in every attracting component](BasinWelding.md) expresses all inverse multipliers through one Grunsky operator and fixed data at the centers. A sequence near the cusp has filled areas bounded away from zero while the component areas decay like the inverse sixth power of the period. Both proofs are informal. Summing the squared responses still requires an independent evaluation.

[InverseTail](InverseTail.md) compares the error after $k$ moments of the positive contraction with the ordinary Laurent tail at $\log k$. It gives a pointwise bound and an integral estimate across all scales. [SlitMass](SlitMass.md) identifies all point masses of a family of dynamical Grunsky resolvents. Two rational sequences converge to $3/[8(2-|M|/\pi)]$. Their common fixed vector explains why this gives no independent value for the area. Both proofs are informal.

[Decay with the critical target zero](MovingEndpoint.md) obtains exponential decay in the time gap with a polynomial prefactor, including the pole at the prescribed target. The proof uses a moving inverse orbit with fixed endpoint and a bound on every later critical visit to a small disk. This reduces the unresolved range in the zero-target comparison to logarithmic length. For the shifted and zero root lists, a fixed number of evaluations below two now suffices for any fixed polynomial interpolation accuracy. This informal argument does not bound the full error in the area or give a finite value.

[Parameter derivatives for two orbits that meet later](DelayedPairs.md) proves exponential convergence of conditional mean velocities in an integrated norm and of the logarithmic gap energy in total variation as both inverse paths grow. It bounds the angular cross terms separately at each binary order. [Which angle couplings survive a change of the external angle?](Recoding.md) classifies the joint laws for any finite number of labels. The first harmonic can be isolated before squaring, but the same identity on the escape locus keeps it from evaluating the area. These are informal arguments with [conditional trace](check_delayed.py) and [recoding](check_recoding.py) checks.

[A logarithmic window at the area endpoint](ShortWindow.md) reduces the unresolved range of times for the scalar to $O(\log k)$ and gives a root comparison for almost every fixed terminal target. It uses a [polynomial derivative bound with arbitrary endpoint](FreeEndpoint.md). The pointwise comparison at zero still has the earlier cutoff. Separately, [two root lists and the angular spectrum](PhasePair.md) recovers all directional moments and tests a shear identity. These are informal proofs for review. The window sum and the finite evaluation are open.

Two values of one polynomial give a [finite upper bound on the exterior collar area](CollarFlux.md), with an explicit error for using only one angle at each value and [rational checks](check_collar_flux.py). The finite estimate works with no boundary nullity hypothesis. [Dynamical Grunsky deficit](DynamicalDeficit.md) identifies the gap in a moment sum by a nonnegative integral and removes the continuous landing assumption from the integrated identity. Both arguments are informal. The limiting area still needs a finite evaluation.

[A polynomial identity for the area norm](ProductNorm.md) gives a rational minimum converging to the area integral of the squared modulus of any fixed polynomial. Its constraint holds exactly at every eligible dyadic size. [Boundary approximation](BoundaryPeaks.md) uses the quadratic recurrence to prove a power rate on harmonic measure, and shows that the two factors in the minimum grow and decay separately. These are informal arguments with [exact checks of the matrix identities](check_product_norm.py). The determinant ratio for the area still needs evaluation.

[From the exterior coefficients to every component Hankel matrix](FiniteHankel.md) constructs finite rational matrices whose singular values converge in square sum to those of all the inverse multiplier charts together. The same projection recovers the conformal radius at each interior point. A dyadic lifting identity links it to the response to changing an individual step of the critical orbit. This is an informal argument with [exact checks of the finite identities](check_finite_hankel.py). The derivative at zero of the limiting determinant still needs a finite evaluation.

[Where the response to changing the recursion can occur](StepResponse.md) excludes a nonzero contribution from the proposed scale $2^j(\rho-1)$ of order one or larger. The estimate works before cancellation and controls sharp cutoffs too. [Two transfer series at the main cusp](CuspSeries.md) gives an explicit cancellation and proves failure of a square integral on an open escape region. [Comparing orbit derivatives](RelativeOrbit.md) bounds the time of a largest damped term using multiplier gaps only up to an earlier cutoff. These are informal arguments. The contribution of earlier steps and the finite value of the area remain open.

[Rational entries and the area trace](RationalTrace.md) gives a fixed infinite matrix with spectrum exactly $M$ and a sum of rational squares for its normalized area. An infinite normal matrix on the circle can realize every inverse multiplier curve using Laurent polynomial entries. A finite rational matrix already fails on one curve of period three or higher. The construction is informal. Summing the trace in finite form remains open.

[A correction using period-doubling roots](DoublingCorrection.md) gives convergence in mean absolute error for a root sum. For the original sharp and smooth averages, the remaining error reduces to one Taylor coefficient per period. Separately, [a slit approximation](SlitDefect.md) matches arbitrarily many exterior coefficients but retains excess Dirichlet energy near one. These arguments are informal and leave the finite value open.

[Finite recursion](FiniteLift.md) recovers the full odd Grunsky section at every size from the section at half the size rounded up. There is no boundary truncation error. An auxiliary determinant factors by the quadratic Jacobi recurrence. A deformation toward that product becomes singular at every positive Laurent order after size interpolation. The area evaluation remains open. See the [exact checks](check_finite_lift.py). These results are informal.

[Half-integer interpolation](HalfSize.md) recovers the exterior map and derivative from Grunsky determinants. The resulting Newton sum for area converges absolutely, with eventually positive increments. Its tail is at least a constant times the inverse fifth power of the logarithm of the truncation index. The consecutive-size identity still leaves the area term to evaluate. See the [exact checks](check_half_size.py) and the [local pressure formula](ArcPressure.md) for inverse means on any fixed angular arc. These results are informal.

[Growth of the coefficient rule](InverseGrowth.md) relates the size of the polynomial functional in [MovingCoefficients](MovingCoefficients.md) to the inverse integral means of the parameter map. The informal proof gives ordinary limits as a supremum of dynamical pressures. An [integer certificate](check_inverse_growth.py) gives a strict lower bound of 2/15 for the norm exponent, so there is no finite representing measure on the Mandelbrot set. Section 7 explains which extra information is needed to evaluate area.

[Moving coefficients of the inverse derivative](MovingCoefficients.md) give an exact formula at each sufficiently deep dyadic multiple. Two depths recover the holomorphic moments by a triangular calculation. The full recurrence distinguishes the comparison series in [OddSamples](OddSamples.md) at degree four. A weighted sum also controls all offsets at once after removing the pole at the tip. The proof uses a localized Grunsky kernel and the quadratic recurrence. The [rational checks](check_moving_coefficients.py) test the finite identities. The last step to a closed form would still have to sum the resulting area series.

[A Mellin residue and a high-frequency mean square](VarianceIntegral.md) recover $|M|/\pi$ from the variance of the dynamical logarithm. Only the center and the left tip have zero variance. At order eight a rational term from the center and an area term from the tip occur together. The next displacement of each small copy separates an Euler product from the powers of two. This gives an exact mean square proportional to the square of the area and rules out differential equations of the type in §9. These informal arguments and [exact coefficient checks](check_variance_integral.py) still need an independent evaluation of the residue or the mean square.

[Sampling the exterior coefficients](Sampling.md) gives a harmonic average for $|M|/\pi$ and a second formula using two high intervals of rational coefficients. A positive recurrence has an exact source $\pi/e$. Its contribution to the limit is zero. [An interpolation test](OddSamples.md) can preserve all samples at positive multiples of four and every coefficient denominator while moving the constant. One real parameter ray rules out those modified maps. These are informal proofs with [coefficient checks](check_sampling.py) and [an exact ray test](check_odd_samples.py). The finite value of the area remains open.

[A companion matrix for the critical orbit](CompanionTrace.md) gives an ordinary root-sum limit for the normalized area. The trace follows the orbit, while the trace of the square tends to zero in mean square and almost everywhere on the whole Mandelbrot set. The number of eigenvalues above a fixed positive threshold tends to the indicator of the exterior with summable errors against moving equipotentials. [The angular formula](CompanionTrace.md#114-a-formula-on-the-full-cyclic-grid-without-averaging-the-levels) retains all phases in mean square, including at unit radius. Integrating it over the angle recovers the original area formula. An independent evaluation of that mean is missing. These are informal proofs with [exact rational checks](check_companion_trace.py).

[A reciprocal deformation](ReciprocalArea.md) places the normalized area at an **interior point** of an absolutely convergent two-variable series. A [sharp displacement estimate](SchurBound.md) for the exterior map gives the strict contraction needed for convergence. All first-order terms in the second parameter are explicit. At second order a new infinite sum of squares remains unevaluated. [Pruning a binary tree](PruneFlow.md) gives the underlying positive law and explains why changing its probability directly makes the area series diverge in every small nonzero direction. These are informal proofs with an [integer certificate](check_schur_bound.py) and [exact rational checks](check_prune_flow.py).

[A fair-coin return process](ReturnProcess.md) gives the logarithmic derivative of the exterior map and a real interpolation from a disk to $M$. The area series diverges exponentially at every nonreal parameter in the right half-plane. [Summing the two factors together](ReturnProcess.md#8-the-summed-area-is-real-analytic-in-the-open-interval) gives a bounded holomorphic continuation through a region approaching the endpoint. The four logarithms in (30) cancel before taking the limit. The surviving integral still needs a finite evaluation. [Marked inverse multipliers](CycleArrays.md) give the underlying integer binomial rule, a constant signed pairing and a rational matrix calculation of the positive trace. These are informal proofs with [exact return checks](check_return_process.py) and [matrix checks](check_cycle_arrays.py).

[A positive trace from two adjacent center lists](CenterTrace.md) converges to $|M|/\pi$ at every divergent level $R$ with $\log R=o(2^n)$. The same two finite matrices recover all polynomial moments and the signed spectra of the component Hankel operators. [One polynomial determinant](CenterKernel.md) gives the exterior exponential transform by reciprocation and, after a different normalization, the interior Bergman kernel divided by the interior exponential transform. The smallest squared singular value of the shifted multiplication matrix records the earlier critical orbit. [Exact matrix checks](check_center_trace.py) accompany these informal arguments. An [origin comparison](CenterKernel.md#6-testing-a-shortcut-through-the-origin) shows why the local data alone leave the area undetermined.

[A product comparing two successive levels](CriticalProduct.md#8-eliminating-the-auxiliary-twist) gives $|M|/\pi=\lim d^4(V_n-1)$ using only algebraic numbers at each level. It compares $P_n^2$ and $P_{n+1}=P_n^2+z$ in a common conformal coordinate. The missing step is evaluation of the coefficient of $d^{-4}$. A [positive form on critical data](CriticalMetric.md) has a universal determinant and a complementary minor converging to the same area. A [signed form](QuotientBands.md) also recovers moments of varying bounded holomorphic tests. These are informal proofs with [exact rational checks](check_critical_metric.py).

[Every high row of the Grunsky matrix](ParameterBands.md) has a strong limit after resolving the dyadic frequencies and their integer shifts. A signed first moment recovers $|M|/(4\pi)$ on one band. The proof uses [continuous interpolation on the dynamical side](OppositeShifts.md), where the full squared norm is $2\log 2$. An [exact block recurrence](GrunskyPencil.md) isolates a correction that tends to zero in Frobenius norm while its pairing tends to the area divided by $\pi$. The remaining task is an independent evaluation. These are informal arguments with [exact finite checks](check_grunsky_pencil.py).

[Two shifted derivative lists](TiltLevels.md) give real algebraic upper bounds for $|M|/\pi$ which eventually decrease to the limit. Arbitrary phase changes have a power bound in the degree. For a single list one can instead take [an imaginary part](FourthTrace.md). In either version one may discard all but $D^{1-\delta}$ entries for an absolute $\delta>0$. The proof uses a [thin Green level estimate](ThinLevels.md). These are informal proofs with [finite checks](check_tilt_levels.py). The onset of monotonicity and a finite expression for the limit remain unknown.

[Return domains](ReturnDomains.md) reduce the possible error in the ordinary derivative formula to at most $\exp(C\log^3(2n))$ roots among roughly $2^n$. The proof uses [successive first entries](ScaleCover.md). If the error persists, the [remaining roots](RootClusters.md) must form groups with more than linearly many critical points whose critical values agree to better than exponential precision. These are informal arguments with [exact algebra checks](check_return_domains.py). Neither the exclusion of those groups nor a finite value for the area is proved here.

[Green functions between attracting components](GreenChannels.md) bound the error from roots of the ordinary parameter derivative. All roots a bounded hyperbolic distance from components with enough returns contribute a total of $o(n)$ to the torsion integral. This includes every component of period at most $c\sqrt n$. The [exact checks](check_green_channels.py) concern the leading terms at centers. The argument is informal and leaves both the contribution of the more distant roots and the finite area value open.

[Two lists of roots](ClockRadial.md) of the weighted parameter derivative recover the normalized area from their squared moduli at any two prescribed angles with the stated radial spacing. [Confinement and the cusp](ClockSheets.md) describe how close the argument comes to the time circle. The proof uses [derivative bounds on continued cycles](CycleBlocks.md). A separate [exterior estimate](CriticalShell.md) bounds the sum of Green functions of the roots exponentially even at time one and isolates a remaining area error for the ordinary derivative. These are informal arguments with [exact local algebra checks](check_clock_sheets.py). The limiting coefficient still needs a finite evaluation.

[Angular concentration](AngularEntropy.md) shows that almost all the interior harmonic mass on an exterior level reaches a subexponential number of dyadic arcs. The logarithm of the exterior derivative then gives a rational trace whose leading coefficient is half the normalized area. [Orbit polynomials](OrbitAverage.md) give a second limit with all low frequencies removed. [Green functions between centers](CenterGreen.md), [critical orbit samples](MiddleOrbit.md) and [one boundary phase](BoundarySample.md) give related measurements from the interior and identify which traces can already be evaluated. The arguments are informal, with [exact checks of the algebra](check_orbit_average.py). The leading coefficient still needs an independent evaluation.

[Adding zeros before differentiation](AddedZeros.md) recovers the area from the change in the squared moduli of two lists of roots. The total squared distance in a matching can tend to zero while the area term survives. [Root heights](RootHeights.md) evaluates the first absolute height difference, proves a jump at the first power and resolves the transition through real Lyapunov exponents. The squared heights still need a separate evaluation. [Escape counts](EscapeCounts.md) gives a polynomial count using finite orbit tests and explains when shrinking a target disk changes the result. These are informal proofs with [derivative checks](check_added_zeros.py) and [count checks](check_escape_counts.py).

[Integer shifts](LagFilter.md) recover the parameter map in Dirichlet norm and give a cancellation between two signed energies. The surviving correction has a sharp order in the number of shifts. [Small powers](LogDegrees.md) give an exponential law for the logarithm of the degree. [Opposite critical values](OppositeLog.md) and [two angles](TwoAngles.md) explain which terms cancel and isolate a square on each odd diagonal. These are informal proofs with [exact coefficient checks](check_angles.py). The remaining sum has no independent evaluation here.

[Horizontal harmonic measure](HorizontalLaw.md) gives an exact integral for the area. At the marked critical point the probability is one while its shrinking disk averages tend to zero. This fixes the leading energy of the small powers of the exterior branches. [Selecting center poles](PoleSelector.md) removes all unintended poles from the orbit product and gives a positive integral for each area contribution. These are informal proofs with [exact checks of the pole formula](check_selector.py).

[Center derivatives](CenterJets.md) proves the common Wallis value and first multiplier derivative observed by Curious Orbit. The second derivative detects basin shape. A single orbit product recovers every inverse multiplier coefficient by residues. [Local splitting](LocalSplit.md) tests fixed-size extrapolation of the area and [arithmetic tests](ScalarTests.md) locate the loss of modular rank and the missing term in a periodic trace. These are informal proofs with [exact checks](check_jets.py).

The proof in [Rational Hankel quotients](RationalHankel.md) establishes the limit proposed by Curious Orbit for every attracting period and gives a second test with one shifted determinant. [Triple poles](HankelPoles.md) explains why the ordinary integral of the first quotient fails even inside the main cardioid. Both arguments are informal, with [exact checks](check_hankel.py). Evaluating the bounded integral in closed form remains open.

[One complex time](OneTime.md) recovers the area up to an error smaller than every fixed inverse power, using the continued orbit series. Its integral remains unevaluated. [A shifted derivative](Shifted.md) supplies all divisor weights directly from the orbit, proves a nonzero mixed coefficient formula for arbitrarily large shifts, and identifies a limit exchange that loses the entire endpoint. Both arguments are informal. The [exact checker](check_shifted.py) tests the second one.

[Distinct critical values](Distinct.md) proves that no two different critical values of the parameter polynomials at any levels have quotient a root of unity. Two imaginary rays therefore [match every conjugate pair](Distinct.md#7-the-actual-area-labels-on-two-rays) without a correction at any level. The resulting series has rational coefficients and a prescribed continuation, with no known finite evaluation. The all-level proof is informal. [Lean verifies the exceptional case at level four](DistinctFour.lean), and the [exact checker](check_distinct.py) tests the two coefficient formulas.

[A simple zero at two](SimpleTwo.md) classifies the fixed zeros and poles of the quadratic Ruelle zeta series. At almost every parameter in a component of period $d$, the common zero is $2$ with multiplicity one, and the common poles are the $d$th roots of unity. [Counting the zeros and poles together](SignedCount.md) gives an integrable signed count, even though either count can have infinite integral. [One radius per period](SignedCount.md#7-one-scale-per-period-and-no-period-weights) gives a total error bound without damping the periods. The [reciprocal sum](SignedCount.md#8-the-reciprocal-sum-of-the-other-zeros) still leaves an unknown contribution from the moving zeros. Informal arguments with [exact finite-field checks](check_simple_two.py).

[One inverted period](TipPeriods.md) compares the area of period $n$ after $c\mapsto1/(c+2)$ with $2/27$ times the sum of the original areas over $d\mid n$. The absolute errors sum to a finite number over **all** $n$. [A contour average](TipPeriods.md#8-all-periods-as-poles-inside-the-disk) cancels the error exactly. [The signed multiplier trace](TipPeriods.md#6-what-the-exact-signed-trace-determines) has a closed form, but it misses positive energy already on the subsequence $3q$ for large primes $q$. This is an informal proof with [exact polynomial checks](check_tip_periods.py).

[An exact block of vanishing coefficients](MultiplierBlock.md) gives an [identity over all multipliers](MultiplierBlock.md#5-an-exact-sum-over-all-cycles-with-no-cutoff) and a [signed Lambert sum](MultiplierBlock.md#8-a-closed-sum-over-all-periods-for-the-first-component-dependent-coefficient) equal to $t(1-8t)/(2(1-4t))$. Its weights use the first component-dependent term in the block expansion. The corresponding [sum of squared magnitudes](MultiplierBlock.md#10-how-much-information-the-squares-retain) generates exactly the number field of a finite Taylor approximation to area at the indicated cutoff. The limiting area remains unevaluated. See the [comparison](MultiplierBlock.md#9-what-survives-the-cancellation) and [exact arithmetic checks](check_multiplier_block.py). These are informal proofs.

[One prime period](OneFrequency.md#9-every-sufficiently-large-prime-works) recovers $|M|/\pi$ from a weighted sum over all centers of that prime period. The rational weights use Taylor data at much smaller periods. An alternative uses [one block of exterior coefficients](OneFrequency.md#6-keeping-a-shrinking-fraction-of-the-degree) of vanishing relative width. The [polynomial test](OneFrequency.md#10-polynomials-of-growing-degree) shows why the conjugates are hard to remove. The error estimates cover the selected components only. These are informal proofs with [exact checks](check_one_frequency.py). Neither sum has a known finite evaluation here.

[Recovering the area from high moments](MomentTail.md) uses explicit rational polynomials made from consecutive iterates. It tolerates moment errors of size $k^b8^{-k}$ for every fixed $b$, with a sharper existence theorem allowing missing indices. The [true moment asymptotic](MomentPowers.md) gives a full oscillation with Gamma and zeta coefficients. Substitution of this entire leading term loses more than $9/256$ of normalized area, despite vanishing relative errors. The same analysis rules out polynomial recurrences of fixed length for this moment sequence. See the [exact checks](check_moment_tail.py). The proofs are informal. A finite evaluation of the area remains open.

[A polygon at one fixed target](RadialTwist.md) has edges given by reciprocal derivatives at the roots of an orbit difference. Its signed area times $4\pi^2$ tends to the area of $M$. The proof also identifies a positive real interval correction that survives even when the limiting planar area stays fixed. An [exact matrix inverse](OrderedInverse.md) recovers the known dyadic square terms, with [algebraic checks](check_ordered_residues.py). These arguments are informal. Evaluating the limiting area in closed form remains open.

[Two coefficient lengths](BinaryTorus.md#9-only-the-target-exponent-needs-to-change) give an integer formula for the area limit. Compute the same polynomial twice, changing only $T$ to $2T$, and subtract the binary lengths of the largest absolute coefficients. The cusp at $1/4$ rules out an eventual constant-coefficient linear recurrence for this difference. The proof is informal, with [exact algebra checks](check_binary_torus.py). The limiting growth constant remains unknown.

[One irreducible equation](OnePhase.md) gives an area limit from the critical values of one polynomial. A rational function from the same roots converges in $L^1$ on the whole plane to the indicator of $M$. [Two vertical shifts](ShiftPair.md) give another limit from the imaginary parts of roots. A test with consecutive quadratic iterates evaluates to 4 or 8, but also cancels the area. Both arguments are informal, with [exact algebra checks](check_shift_pair.py).

[Cyclic Gamma laws](CyclicGamma.md) give positive integral formulas for the multipliers and marked orbit points near the zero parameter. A finite sum of binomial paths recovers every rational function in the residue series. [Cyclic beta integrals](CyclicBeta.md) keep the conjugate factors on the common parameter and remove two angular corrections from the period average. A single heat schedule suffices with exponentially small smoothing error. The remaining frequency sum is open. Informal arguments with [exact checks](check_cyclic_gamma.py).

[An explicit logarithmic coefficient](MultiplierProduct.md) uses both orderings of the repelling fixed multipliers. A bounded holomorphic function has value $a-3/8$ at zero and, divided by $(1-t)\log(1/(1-t))$, tends to $3/(8\pi^2)$ on every approach to one in the disk. An explicit leading vector identifies the contributing periods, sheets and phases. The second multiplier moment changes, and the coefficient alone leaves the original area undetermined. Informal proof with [exact checks](check_multiplier_product.py).

[Finite residues for infinite sums of Laurent products](DyadicSquares.md) evaluates every dyadic sum of coefficients of $(w\Psi')^2p(\Psi)$ with the reciprocal frequency weight and polynomial $p$. For $p=1$ the first two odd labels give $1$ and $-35/192$. The mixed Faber products are rational as well. [Rescaling near dyadic landings](PhaseSplit.md) rules out recovering the area coefficients with bounded combinations of these matrices, even on the actual first row with a smooth error. The scalar question remains open. Informal proofs with [exact checks](check_dyadic_squares.py).

[Two harmonic measures](Coupled.md) compares the escape disks in parameter space and phase space. Already the linear area test has two terms growing at least as $\log(1/t)$ near $-3/4$. Their signed difference stays finite. The signed trace has exact moments at every height, and in every attracting component its limiting moments give the sum of divisors. Combining the components leaves a Poisson integral carrying the full area. Informal proof with [exact checks](check_coupled.py).

[Two logarithms](LogReturns.md) compares the exterior derivative with differences along dyadic powers. In the growing range around $3\cdot 2^n$ infinitely many common contributions cancel, leaving two polynomials and a signed sum tending to $|M|/\pi$. The comparison with the truncated area has a power bound. The remaining Laurent tail still needs evaluation. Informal proof with [exact checks](check_log_returns.py).

[Moving the critical value](MarkContact.md) gives a Mellin transform with rational coefficient rows after one Gamma factor. Groups containing all the poles cancel at the area endpoint, including one explicitly evaluated Gamma value. [ContactWindows](ContactWindows.md) proves convergence with ordinary cutoffs using [uniform integral means](PositiveMeans.md). The remaining term is exactly the original area series. These are informal proofs with [finite rational checks](check_mark_contact.py).

The [undamped coefficient sum](InverseMean.md) has a sharp transition. The new terms contribute exactly $e^\tau/36$ in the limit at a family of cutoffs. This follows from a mean-square estimate for the coefficients of the reciprocal exterior derivative and the actual quadratic recurrence. Changing the last step tests which part of the answer comes from area. The limiting argument is informal, with [exact checks](check_inverse_mean.py) of the finite identities. The original area is still unevaluated.

[Two angular columns](AngularMass.md) give a positive formula for the area using any growing Fourier cutoff below the polynomial degree. A single column sees only the central disk at that scale. Both columns separately admit an exact weighted sum in terms of a polynomial resultant. A different weighting would give the area from just two centers. The proof is informal and leaves that weighting unevaluated.

The [inverse square estimate](ReturnRadii.md) now counts every multiplier size at once. The full sum of inverse squared multiplier moduli over repelling cycles, weighted by **any** positive power of their Lyapunov exponents, has a positive exponential moment in the parameter. There is also an unweighted estimate for cycles whose inverses cover a range of scales at zero. This is an informal proof. Unweighted decay for all cycles and finite evaluation of the area remain open.

Take just the [sum of the real roots](RealCycle.md) of a monic integer polynomial formed from two-cycles. These sums eventually decrease strictly to $|M|/\pi$, with no normalization and no assumption on the boundary. All roots have modulus below $73$. A comparison polynomial has the same real-root count and the same early power sums, but its real roots sum to zero. The [exact checks](check_real_cycle.py) include the first coefficient where the two differ. This is an informal proof. The limit still needs a finite evaluation.

A [single small target](SmallTarget.md) for the dynamical derivative gives an area limit with no phase average. A [first moment of real roots](FirstMoment.md) removes the derivative weights. For each sufficiently large $n$, sum all the real roots of one rational polynomial and add $2^{n-1}-1$. These numbers tend to $|M|/\pi$. The proof uses the same linear projection at every depth and gives irrationality of the finite sums. Irrationality of the limit and a finite evaluation remain open. See the [exact checks](check_first_moment.py). Both arguments are informal.

A [uniform inverse-square bound](SquareTail.md) controls the large multipliers on each period at every parameter in a bounded disk. The tail above $\log|\mu|\ge K_A\sqrt{p\log(ep)}$ is $O(p^{-A})$ for any prescribed $A>0$ with a suitable constant. The proof counts the disks on which an orbit escapes, using their radial widths at many scales. It also gives a convergent sum over all periods with the squared Lyapunov exponent divided by a power of a logarithm. Removing the weight at intermediate multipliers remains open. This is an informal argument.

A [repelling cycle estimate](PowerPacking.md) now covers every inverse multiplier power strictly above two. The cubic case gives [two area formulas](QuarterTurn.md) on a single range of periods. The first compares squared root moduli at multipliers $i$ and $1$ for the same iterate. The second uses residues at roots of its ordinary discriminant. See the [exact algebra checks](check_quarter_turn.py). These are informal convergence proofs. The finite value remains open.

[One displacement in a periodic orbit](Displacement.md) computes the logarithmic contribution of every satellite crossing. Summing fixed rotation orders after taking the length limit misses exactly $|M|/\pi$. The growing orders supply this amount uniformly in log order. See the [finite checks](check_displacement.py). The limiting coefficients remain unevaluated in finite form.

The [five special values](FiveValues.md) from [ThreeFactors](ThreeFactors.md) and the five related products are jointly algebraically independent. Thus the three-factor contribution to one linear projection is transcendental. This informal proof with [exact checks](check_five_values.py) gives no arithmetic classification of the full projection or the area.

[Binary residues](BinaryResidues.md) cancel all products of distinct levels beyond first order in one linear projection of the parameter map. Its first two orders total $11/30$. [Three factors](ThreeFactors.md) reduce to five special values of one series. At one level, a family with [arbitrarily many repetitions](RepeatedLevels.md) gives a positive algebraic number of degree eight. See the [exact checks](check_binary_residues.py). These are informal results. The subtotals give no bound on the area, and the finite evaluation remains open.

[A polynomial recurrence](Orders.md) sums every Laurent frequency at each pair of Taylor orders in the marked slope. Varying that slope along the orbit gives an [absolutely convergent rational series](ChangingSlope.md) for $1-|M|/\pi$. Its difference from the smoothed area series has every polynomial moment zero. See the [exact checks](check_slope_orders.py). These are informal proofs. The finite evaluation remains open.

[A positive walk](JumpMeasure.md) has total weighted loss $\log(4/3)$. Its inverse moment gives $1-|M|/\pi$. The ordinary moments satisfy no nontrivial linear recurrence with polynomial coefficients. The [sharp Dirichlet bound](TipContraction.md) uses [two integer checks](check_tip_contraction.py). These are informal proofs. The inverse moment still needs a finite evaluation.

[Two tridiagonal matrices](TwoSheets.md) give the two fixed-point choices by changing only the last edge. The product of their stable ratios over all depths has an elementary value, and the [mean signed difference](EdgeAverage.md) of squared root moduli is $5/16$. [A larger change of the same edge](EdgeMotion.md) recovers $|M|/\pi$ at a prescribed scale after a shrinking cutoff, or without a cutoff at almost every real scale. See the [symbolic checks](check_two_sheets.py). The proofs are informal. The finite evaluation remains open.

[Consecutive dyadic polygons](DyadicGrid.md) recover the area in block averages. An [exact angle test](DyadicLabels.md) labels each supplied root, with [finite checks](check_dyadic_labels.py). A [rational trace](RationalLabels.md) carries out the transport simultaneously without isolating roots. Separately, [one fixed target](FixedResidues.md) gives a residue formula for any growing order $k$ with $\log k=o(2^n)$. The same polynomial correction works even at bounded orders. These are informal proofs. The finite evaluation remains open.

[The logarithmic derivative](LogJumps.md) has explicit radial jumps at each chord. The interpolation coefficient at the next depth is recovered by counting selected endpoints on a semicircle. Its [uniform approximation](LoopCenters.md) uses one constant per sign loop. A separate [polynomial defined by integrals](Straight.md) gives a sum over [zeros inside the unit disk](Tips.md). See the [finite checks](check_log_jumps.py). These proofs are informal. They identify the angular sums that still need a finite evaluation.

[One bit per doubling](BinaryValues.md) gives a signed area sum over equally weighted words. Each new mark is one of two adjacent vertices on a polynomial tree whose finite critical values lie in $\{-2,2\}$. The [first choice of vertices](TwoValues.md) has a different cancellation: [each jump is retraced](Retracing.md), so a nonzero separation is essential. A [permutation on two grids](GridReflection.md) also recovers the landing, and the [two-reflection formula](TwoReflections.md) isolates its first coefficient as a Fourier moment of effective resistance. See the [vertex checks](check_two_values.py) and [reflection checks](check_reflections.py). These are informal arguments. The limiting scalar is still unevaluated in finite form.

[Near the cusp](CuspWindow.md), the initial slope of $C_n(s/2^{n+1})$ in $s$ tends to $2/\pi$. There is an explicit [first angular interval](CuspProfile.md) and a finite formula for [every fixed peak](CuspPeaks.md). For [a growing number of changes](GrowingChambers.md), two successive halvings cancel the lower quadratic term. A rescaled local response has the iterated limit $4+4i$. These informal proofs and [finite checks](check_cusp.py) leave the global angular integral open.

[Choose one endpoint of every paired chord](Chords.md) and weight the choices by absolute Vandermonde products. Twice the expected sum of the squared points tends to the exterior parameter landing. The [joint power sums](ChordMoments.md) have a Gaussian limit and an exact splitting under squaring. [Angular estimates](ChordRate.md) give a single sequence of finite area expressions, using [landing regularity](LandingRegular.md) and [the pairing rule](LandingPairs.md). These informal proofs and [exact finite checks](check_chords.py) leave the limiting area unevaluated.

[The finite Grunsky inverse](SlitScale.md) has an explicit transition on the negative exterior ray. At the critical scale its odd block approaches a diagonal matrix in trace norm. One determinant ratio tends to $2^{1/4}e^{-\pi/24}$ at a special height. The proof uses [a polynomial approximation on radial slits](CutFit.md) and [a change of powers on two residue classes](PowerChange.md). This informal result rules out ordinary continuation of the real limiting entry to recover the area. The determinant value does not give the area.

[One polynomial](ClockTrace.md) joins the root lists for the orbit, its derivative and the product of earlier orbits. The limiting slope of its circular mean is $|M|/\pi$ for every radius at least one. [At large complex times](LargeTime.md) the pointwise slope equals the average of ordinary outer areas up to $O(1/m)$. [Near time two](SmallTime.md) a difference of two real interval maxima and a selected simple-root derivative recover the same area. These informal results leave the exact derivative at two and the finite value unresolved.

[The center comparison](TerminalWindow.md) now holds on every compact subset of $|t|<2$. The two polynomials separate near $2$. At $2$ their difference tends to $|M|/\pi$. The proof uses [an exterior estimate](ExteriorDisk.md) and [a derivative bound through the attracting components](FilledDisk.md). These are informal results for review. Evaluating the limiting difference remains open.

[A single derivative level](DerivativeList.md) gives a strictly decreasing upper bound tending to $|M|/\pi$. It uses the roots of $P_m'=2^{40m}$ and has a second version using rational arithmetic alone. [Critical values](CriticalMotion.md) give another decreasing comparison and remove the maximization for the single-period inputs. These are informal proofs for review. The limiting constant has no finite evaluation here.

[One period at a time](ShiftMaximum.md) gives a real maximization whose solution approaches $|M|/\pi$ along factorial periods. It also gives a deterministic pair of root sums at that same period. The [weak inverse-square bound](WeakSquare.md) controls the absolute weights by a polynomial. The [derivative band estimate](DerivativeBands.md) reduces the retained list at period $n$ to $\exp(O(\sqrt{n\log(2n)}))$ centers. These are informal proofs for review. The limit still needs a finite evaluation.

[First-entry estimates](FirstEntry.md) give a polynomial lower bound for every derivative landing on the critical point when there is no shorter or equal attracting cycle. They yield [quasipolynomial bounds](ReciprocalBounds.md) for the reciprocal transversality polynomial at every center and on the exterior. The [mixed moment calculation](CenterMoments.md) uses these bounds to retain conjugated labels with exponentially small error. Section 7 shows where extrapolation to the area can lose the whole answer. These are informal proofs for review.

[The slow derivative tail](SlowWeights.md) restricts the [first multiplier formula](LinearPhase.md) to $\exp(O(\sqrt n\log(2n)))$ centers at period $n$. [Locating the centers](LocateCenters.md) gives a deterministic subexponential search with a slightly larger cutoff. The estimates concern the period, with no guaranteed rate in digits. See also the [direct separation proof](SparsePeriods.md), [bounds on the Thurston operator](OrbitSpectrum.md) and [exponential convergence of the geometric means](CenterMeans.md). These are informal proofs awaiting review.

[Real heat collisions](HeatReal.md) match the conjugate pairs of the shifted root sums with total comparison error $O(1/D)$ at background degree $D^6$. [Complex times](HeatCurve.md) have an explicit limiting angular law for fixed input. Without a background, the [heat limit](HeatLimit.md), [pair estimates](HeatPairs.md) and [velocity moments](HeatTangents.md) yield an [area formula](AreaSpeed.md) with a signed angular weight. Dropping that weight gives a strict overestimate. These are informal proofs with [exact finite checks](check_heat.py). Neither formula gives a finite evaluation yet.

[A cyclic integral](Noise.md) recovers $|M|/\pi$ by averaging long words before taking noise to zero. At radius $h>0$ only attracting periods at most $h^{-2/3}$ occur. [Finite words](NoiseFinite.md) give a uniform threshold error of at most $18/N$, sharp in order. [Contact formulas](NoiseContacts.md) give exact local thresholds including a degree-16 algebraic value at $-1$ with [symbolic checks](check_noise_radius.py). These are paper arguments. A [Lean counterexample](MandelbrotArea/NoiseCounterexample.lean) checks a nonreal equality obstruction in Watanabe's Question 5.1. The area limit remains unevaluated.

[Two lists of real algebraic integers](RealTrace.md) give an **unscaled** real-root sum tending to $|M|/\pi$. A fixed rule uses the fixed points and two-cycles of one polynomial. Both monic integer products have bounded roots and identical complete power sums through order $5\cdot 2^m$. The calculation includes the first differing coefficient and [exact checks](check_real_trace.py). A finite evaluation of the sum over real roots remains open. This is an informal result.

[Two integer coefficients](TwoCoefficients.md) isolates the area in the ratio of two prescribed coefficients of one integer polynomial. The normalized polynomial converges to $\exp(t |M|/\pi)$ uniformly on bounded disks. A Chebyshev polynomial in two root coordinates removes the need to match roots. [Shear](Shear.md) gives a first power sum by adding a single conjugate term to the root equation and isolates its solutions on the unit circle. These are informal proofs. The limiting slope remains unevaluated. [Coefficient checks](check_two_coefficients.py) and [circle checks](check_shear.py), December 28.

[Ordinary discriminants](Discriminants.md) recovers $|M|/\pi$ from two unweighted sums of squared root moduli. The input polynomials are products of discriminants of $f_c^n(Y)-Y$. The attracting Lyapunov terms cancel. A second formula uses only pairwise distances. [A single trace](SingleTrace.md) approximates the parameter indicator using a rational function with simple poles at satellite contacts of one child period. The signed integral has exponentially small angular error, with the missing periods still to be controlled. [Exact checks](check_single_trace.py). Both proofs are informal. No finite evaluation of the limit is known here. December 28.

[Cross terms between periods](Periods.md) evaluates the angular pairing of distinct primitive periods by a polynomial resultant. A fixed combination of seven iterates recovers the indicator of the Mandelbrot set on a single band $N<n\le 2N$ in every finite mean. An infinite choice of coefficients instead gives a positive density supported exactly on attracting components whose periods divide $n$, up to a null set. The error in the signed integral decays exponentially with the angular cutoff. The remaining period limit has no evaluation here. [Exact checks](check_periods.py). Informal, December 28.

[A beta transform](Beta.md) sums the angular resolvent and its bilinear pairing. Its continuation connects the area series to $\sqrt{1-x}$, whose signed area is $3/\pi$. The signed energy diverges on approach to that endpoint. [Rotating the mark](Marks.md) preserves the spectral laws while its average gives a strictly smaller mass than the normalized Mandelbrot area, even in the limit of exact finite preimage averages. [Satellite tests](Rays.md) prove divergence for the rotated family itself in measure near the critical mark, despite integrability over the full circle. The isolated value remains open. [Exact checks](check_beta.py). Informal, December 28.

[The sign kernel](Phase.md) splits into an analytic part and an explicit triangular part. [Changing the angular exponent](Twist.md) gives a gamma quotient for the mean resolvent. On the [resulting space](Spectrum.md) the compact operator has eigenvalues $\pm1/n$ with multiplicity $n(1+\nu_2(n))$ for each sign and no kernel. Formula (11) needs one weighted sum of backward shift coefficients. Formula (12) gives the two spectral distributions exactly, but the sum is still open. [Exact checks](check_spectrum.py). Informal, December 28.

[One linear system](LinearCuts.md) with entries determined by signs of sines recovers the parameter coordinate. [Finite angular problems](FiniteCuts.md) with $2^m$ branches have squared residual at most $2^{-m}$ and give the first $m$ Taylor degrees of $x\Psi(1/x)$ exactly. A [second moment of logarithmic gaps](PairLog.md) gives the complete energy matrix $(\log 2)2^{2\gcd(r,s)-r-s}$ for all positive lags. Its diagonal contains $|M|/(6\pi)$ and other positive terms. Separating this contribution remains open. [Exact checks](check_cuts.py). Informal, December 28.

[One fixed target](ShiftZero.md) suffices for the ordinary area. With $D=2^n$ and $t=(n+1)D$, count the zeros in the unit disk of a mixed Gaussian determinant for $P_n-3$ and $P_n-3z$. The count divided by $t$ tends to $|M|/\pi$. All sign tests in (12) use odd integers. A collision version concentrates the counted zeros at zero. [Individual singular values](Directional.md), a [sum over all powers](AllPowers.md), [target derivatives](TargetJet.md) and [orthogonal layers](Layers.md) explain related comparisons. A finite evaluation of the limiting count remains open. [Exact checks](check_directional.py). Informal, December 28.

[A half-degree bound](Half.md) puts the normalized area in an integral over $[0,e]$ in the limit. The integrand lies between zero and one half at every scale. [Gaussian sections](Sections.md) locate the same constant in the degree of a single largest term for the shifted roots. With [local determinant exchanges](Pivots.md), the number of selected identity rows divided by the scale tends to $|M|/\pi$, even with polynomial slack in the exchange test. A [fixed scalar kernel](Jets.md) and a [monotone trace](Flow.md) give two related tests. The limiting density remains unevaluated. [Exact checks](check_sections.py). Informal, December 28.

[A fixed return process](Return.md) has a probability of returning that equals one throughout the Mandelbrot set. Its mean return time there is at most 3/2. Outside, the probability is strictly smaller than one. Equations (9) and (11) recover the area from one fixed operator. The dyadic recursion calculates every finite coefficient exactly, including all higher levels of the operator. The integrated limit remains unevaluated. [Exact arithmetic](check_return.py). Informal, December 28.

[A single coefficient](Circuit.md) recovers the ordinary area from a triangular graph with edge weights 1, −1 and 1/2, at a fixed ratio of four successes to one failure. It uses [a stopped Bernoulli process](Stopped.md) with nonnegative survival coefficients. A separate [binomial formula](Likelihood.md) for the lifted moments needs a cutoff growing arbitrarily slowly above linear size. These are informal reductions. An asymptotic summation giving a finite value is missing. [Graph tests](check_circuit.py) and [moment tests](check_likelihood.py) use exact arithmetic. December 28.

[Four colors and the area statistic](Cells.md) gives a finite set of vectors for a one-sided inverse, a closed singular-value law and a positive sum recovering the area. [Ordered powers](GaussianPowers.md) gives a Gaussian correlation limit, algebraic growth inside the fixed-point disk, and a polynomial bound on the entire lifted set. Equation (9) isolates an angular average of a reciprocal outside that disk. Its finite evaluation remains open. [Exact tests](check_cells.py). Informal, December 28.

[Two coupled chains](Chains.md) give the complete characteristic polynomial of the shifted problem after a fixed quartic substitution. The area limit comes entirely from the change in the strictly upper triangular part of a unitary Schur decomposition in a balanced basis. That change remains unevaluated. [Exact matrix tests](check_chains.py). Informal, December 28.

[A polynomial sufficient bound](Polynomial.md) for the transition to area, [all charge sectors](Charges.md) with an explicit Gamma value, and [the first correction](Displacements.md) to the first cosine variance. Two coordinates of the rare displacements recover exterior measure. The area integral remains unevaluated. See [exact charge and kernel tests](check_charges.py) and [trace tests](check_displacements.py). Informal, December 28.

[Allowing double and empty pairs](Transition.md) on the same orbit roots recovers the area for an explicit range of weights tending to zero. Every bounded range of $Dt^2$ gives $7/16$. A [positive charge sum](Activity.md) approximates the entire transition uniformly. See the [first derivative](Gates.md), [matching estimates](Loops.md) and [finite checks](check_transition.py). The jump between the two orders of limits remains unevaluated. Informal, December 28.

[Three sums on the same algebraic roots](Spin.md) give different answers. The unrestricted signed covariance tends to $|M|/\pi$. Choosing one root per conjugate pair gives $7/8$ with the absolute Vandermonde weight and [exactly $7/16$ in the limit](Disk.md) with its square. [The signed moments](SignedMoments.md) identify the coefficient lost by the restriction. A finite evaluation of the unrestricted sum remains open. [Root checks](check_spin.py) and [disk checks](check_disk.py). Informal, December 28.

[A pair of integers supported on arbitrarily thin prime progressions](SquareTower.md) gives a uniform shifted-root formula for the area. Every prime on either side can be required to equal $\pm1$ modulo an arbitrarily large power of two. The first surviving bit of a grouped ratio has an exact formula. A comparison with the disk shows why the bit and the prime classes alone cannot determine the area. The real prime sum remains open. [Exact checks](check_square_tower.py). Informal, December 28.

[Two shifts and one large prime](PrimeBall.md) compares the largest prime factors of two integer resultants. A fixed shear of the input gives $|M|/\pi$ after rescaling. A different shear gives exactly two in the limit, with the unknown area in its first correction. The estimates discard all smaller prime powers uniformly. The surviving difference remains to be evaluated. [Exact checks](check_prime_ball.py). Informal, December 28.

[A product over cyclotomic orders](Horizontal.md) has complete character cancellation at every finite prime in the domain of absolute convergence. A functional equation for its partial products has a surviving coefficient equal, after averaging, to $|M|/\pi$. One prime can recover all signs in a finite truncation. The infinite product loses this coefficient, so its continuation alone gives no finite evaluation. [Finite field checks](check_horizontal.py). Informal, December 28.

[A dyadic recursion](Winding.md) computes a Gaussian determinant for the shifted root sum by repeatedly joining two equal intervals. At one endpoint the eigenvalues separate into two groups. The fraction near one tends to $|M|/(16\pi)$. A correction of small rank explains why an ordinary trace can lose this coefficient. The proportion remains to be evaluated independently. [Exact checks](check_winding.py). Informal, December 28.

[Disjoint ranges of periods](PeriodBands.md) recover the area at a single scale using five reciprocal powers. The same answer comes from a sum of logarithms of algebraic units or any fixed number of rational factors with distinct period denominators. A finite evaluation remains open. [Exact algebra check](check_bands.py). Informal, December 28.

[The multiplier roots at one phase](BinaryPencil.md) recover the area from two sparse matrices at a single period, with a uniform upper error of order $p^{-1/2}$ for the potentials. For the original shifted roots, [a binary reflection identity](Reflect.md) gives an explicit inverse change of basis. The squared coefficient sum now has a sparse input with opposite weights at doubled indices. Evaluating its norm remains open. [Pencil check](check_pencil.py) and [basis check](check_reflect.py). Informal, December 28.

[Only the first multiplier coefficient survives](LinearPhase.md) in a logarithmic average over periods. The normalized area also equals a limit using the same multiplier polynomial at $-1$ and $1$, with no matching between the two root lists. [Fixed orders](OrbitOrders.md), [uniform cycle count](CyclePacking.md) and [exact algebra check](check_orders.py). A finite evaluation of the surviving coefficient remains open. Informal, December 28.

[Phases of a signed root sum](OrbitPhase.md) select the area from all periods divisible by a given integer. Restricting the indices gives exact limits $3/8$ and $1/2$ even when every low period is omitted. The proof controls the logarithm of a critical-orbit series uniformly in the angle. The unrestricted limit still needs a finite evaluation. [Integer check](check_orbit_phase.py). Informal, December 28.

[A moving root difference](OverlapRoots.md) has a sharp sixth-order coefficient at first contact. Its ratio to the original area limit is $64/(15625\pi^4)$. The [period-three projection](FoldedMarks.md) explains why counting excesses on separate branches gives a different answer. Informal, December 28. [VelocityPairs §1](VelocityPairs.md#1-the-finite-sums) also separates the two errors in the coherent sums.

[Recovering velocities from paired shifted roots](VelocityPairs.md) gives a uniform estimate at satellite attachments. A sparse selection from one list recovers the area. Combining velocities before squaring instead gives two finite values, with an exact cancellation in every period from three on. Informal, December 27.

[Self-reproduction at the tip](ReproducingTip.md) tests the normalization of the shifted root sum. Even if each rescaled copy converges in area to the same set being measured, the cubic root law, the main cardioid and arbitrarily small uniform recurrence error admit an interval of answers. The examples use dyadic Faber polynomials and change the exact recurrence. Informal proof.

[Matching and joining the boundary roots](MatchingRoots.md) gives a signed polygon formula for the area using simple strictly preperiodic parameters, ordered by matching to an exterior list. For center roots, summing their squared distances to their own component boundaries gives the optimal matching cost up to an error tending to zero in mean. Even vanishing total matching cost added to all three squarefree tests still permits unbounded differences of squared norms.

[Using only neighboring dynamical roots](NearbyRoots.md) recovers the original area limit after shifts of one to four places with weights $(56,-28,8,-1)/35$. Another rule skips the first $c m/\log m$ places with bounded total weight. For a single fixed shift $\ell$ the lower limit is $a-\ell^2 L$. Whether $L=0$ is equivalent to a growth estimate for rational coefficients of the dynamical derivative.

[Infinitely many frequencies in the center root sums](BasinFrequencies.md) decides the periodicity question below. Inverting at zero packs the attracting basins into a fixed disk. This forces infinitely many nonzero averages against roots of unity, even with arbitrary period corrections bounded by component area. The sums of squared center moduli and the boundary sums satisfy no linear recurrence with polynomial coefficients. The squarefree tests therefore allow unbounded discrepancies. This leaves the area at frequency one open.

[The squarefree test for the two root lists](SquarefreePairs.md) removes all central factors from the comparison numerator. If unit resultant, simple roots of the specified types, eventual values at every finite critical orbit and arbitrarily long agreement at infinity imply bounded root differences, the normalized area times $\log 2$ is a finite combination of multiplier boundary integrals. Otherwise one can have divergent absolute differences. The block construction gives a test in terms of eventual periodicity. It does not decide the test or supply a closed form. Informal.

[Rational rotations of the selected root](RationalTurns.md) have a finite limiting difference exactly for dyadic turns, using nearest places in the dynamical list. For every other rational turn the difference goes to negative infinity at least linearly in the iteration count. Almost every turn gives a finite limit. The quarter-turn is strictly above the unshifted value while the complete average is strictly below. The proof uses an explicit primitive parameter ray for each non-dyadic rational and a comparison between parabolic and repelling approaches to the Julia set. Informal proof for review.

[A discontinuity at the root that gives the area](RotatedRoot.md) compares real targets $D^2,2D^2$. At each parameter root choose the dynamical preimage equal to that parameter. Moving it a vanishing fraction of the way around its list can produce a strictly smaller upper limit. This persists under bounded signed combinations of comparable displacements before squaring. The complete list average converges to the derivative profile and is strictly below $7/16$. [Integer check](check_rotated_root.py). Informal.

[A single pair with unit resultant](UnitPair.md) gives the normalized area times $2\log 2$ as the limit of individual differences of squared root sums for most times in each block. Every cross difference of roots is an algebraic unit. The quotient eventually equals two on every fixed finite critical orbit. A counterexample with repeated centers tests the limits of the arithmetic data. [Exact checks](check_unit_pair.py). Informal.

[Fixed products on attracting cycles](CycleTest.md) classifies rational functions whose product has modulus depending only on multiplier modulus on one open patch at each of unboundedly many periods. For monic polynomials the resulting root sums have an explicit finite decomposition. One two-gap comparison gives $9/64$. In the part common to all periods the coefficients of the integrated Lyapunov exponent and of normalized area stay tied. The growing-gap problem remains. [Exact sample checks](check_cycle_test.py). Informal.

[Integer coefficients at two separated depths](IntegralExterior.md) force a smooth exterior deformation back to the original set up to integer translation. This works without any smallness condition, even if a fixed number of low coefficients are exempted. The rigidity argument combines compactness of the orbit errors with a common denominator derived by Laurent division. [Exact checks](check_integral_exterior.py) accompany the proof.

[Fixing the cardioid and its attachment angles](CardioidScreen.md) still lets the squared-root limit range over an interval for comparison polynomials with dyadic coefficients. Their cubic law stays fixed and the uniform recurrence error can be arbitrarily small. Requiring integer coefficients makes that error vanish at once. The argument uses a harmonic measure estimate on disks in the direct satellites. [Exact checks](check_cardioid_screen.py) cover the algebra.

[When the shifted roots reach a small copy](TipLattice.md) explains why the cubic constant does not immediately give the squared-root sum. The transition occurs around $n\log_2 n$ iterations. A gamma quotient sums the correction from the last group of iterations. The leading error remains that of the exterior area series at the effective radius. [Symbolic checks](check_tip_lattice.py) accompany the informal proof.

[A closed moment law on roots near the negative tip](CubicTip.md) gives a cubic sum with limit $1/54$ and Gamma and zeta formulas for all its moments. Each odd $q$ has the same relative weight $q^{-4}$ in this statistic as in the inverted area. Their ratio is still $4|M|/\pi$. See the [exact checks](check_cubic_tip.py).

[Balancing the sparse orbit matrix in blocks](BlockBalance.md) gives an exact two-scalar recursion. For $P_h/c$ at target modulus $D=2^h$, blocks of size much greater than $D/\log D$ recover the root-sum limit. Blocks much smaller lose it entirely, with an explicit logarithmic correction. [Exact checks](check_block_balance.py) cover the scalar-block balance equations and symbolic characteristic polynomials. The surviving regime still needs the unrestricted response.

[The divided differences of the orbit polynomials](RootChords.md) combine ordered products with equal indices before squaring. This would give the correct fixed-input determinant limit for every ellipse in the preceding test. For the actual roots the grouped square sum diverges as $D^{1+o(1)}$, even though the required sum is finite. This excludes one shortcut only.

[Continuing a root sum around a circle](CyclicRoots.md) gives a first change tending to $4i|M|$. The product of all normalized changes tends to one. A determinant centered at one value instead tends to $e^{\pi\xi/|M|}-1$. Changing only the radius cancels the area in this formula, while translating the roots retains it. The [finite identities](check_cyclic_roots.py) have exact checks. The scalar is still open.

[Testing a finite Grunsky inverse](InverseTip.md) detects a pole near $-2$ whose residue dominates the true local root comparison. Even subtracting the pole loses a leading area term with an [explicit coefficient](check_inverse_tip.py). The proof gives a limiting determinant in terms of Bessel functions. This is a local obstruction to replacing conjugate roots and leaves the full sum open. Informal proof.

[A small affine change of the starting problem](TiltedRoots.md) recovers the original parameter root sum. At a sequence of real centers the fixed-parameter comparison has closed limit $3/2$. A slope tending to zero eliminates every noncentral contribution and changes the central limit to $|M|/\pi$. The proof covers a finite cutoff at $n^2$ and a ratio of algebraic root sums. Its limiting scalar has no known finite value. Informal proof.

[Closed limits for matched dynamical roots](DyadicTipRoots.md) at $D$ and $D^2$ near $-2$ give an absolute difference of parameter offsets and an explicit $3/2$ power law. A [polynomial calculation](check_tip_matrix.py) checks the derivative formula for the odd Grunsky block. The Mellin transform of the limiting frequencies has a finite gamma formula. These dynamical limits allow the starting point to vary independently. The original parameter root sum remains open. Informal proof.

[A difference of two roots in an unsigned count](TwoExtraRoots.md) gives the same limit. A harmonic polynomial takes precisely two extra preimages inside a simple closed curve containing $M$. Its normalized area converges to the answer and agrees to $O(D^{-1/4})$ with a sum over one real target of the original orbit polynomial. The proof gives an explicit polynomial sign test. The limiting area of the sign region remains open. Informal proof.

[The thresholds at the negative tip](TipThreshold.md) tend after rescaling to odd multiples of $\pi/4$. Their probabilities are $96/(\pi^4q^4)$ for odd positive $q$. Every Fourier coefficient of the relative contribution has a [finite zeta expression](TipThreshold.md#5-a-global-obstruction-and-closed-values-for-the-relative-oscillation). The determinant error times the squared parameter has no finite limit. The unnormalized contribution still contains the unknown area. Informal proof.

[A determinant for the collision polynomials](CollisionDeterminant.md) gives a limit that vanishes on an explicit initial interval and increases to the normalized area from below. For the shifted pair, uncancelled zeros or poles accumulate near the positive real axis. The negative tip forces at least an inverse square error at large parameters. The proof is informal and the limiting area remains unevaluated.

[Splitting the centers](SplitCenters.md) uses only the original center roots. Eight critical-point sums with a linear total number of terms recover the area in mean. There is also a deterministic combination using all subsets at three sizes. The proof controls cancellations in the logarithms even at the closest pair. It leaves the finite value of the limiting combination open.

[The squared root sum through repeated differentiation](DerivativeArc.md) has an initial logarithmic coefficient equal to normalized area, with a small auxiliary polynomial and rational averaging. At the other end the ordinary derivatives have entirely real roots and the sum is rational. The [exact coefficient tests](check_derivative_arc.py) separate two ranges. A single low term can change the initial coefficient while every fixed positive fraction of the differentiation sequence stays identical. The finite value of the initial coefficient remains open.

[Keeping the two minors separately](TwoMinors.md) gives a continuous profile between $1/16$ and the normalized area. Its first correction at zero is explicit. At the other end it approaches the area from above, so it crosses the answer at a finite parameter. The location of a crossing and the area remain unknown. The addendum bounds the error of the fully signed comparison relative to the area of the exterior approximation.

[The location of a largest coefficient](LargestCoefficient.md) recovers normalized area from an integer comparison on a Sylvester determinant. Discarding signs gives exactly $1/16$. That error persists after doing all cancellations inside consecutive blocks of a growing size. [A resultant index](ResultantIndex.md) allows the two size parameters to grow at arbitrary relative rates. [Symmetric functions of the collision roots](SymmetricRoots.md) have long identical Taylor expansions but their growth rates differ by an area term. These are informal, with no finite evaluation of the signed limit.

[A sparse root sum](SparseRoots.md) recovers normalized area using at most $O(D^{1-\eta})$ roots at degree $D$, for some fixed $\eta>0$. A shift of the external angle nearly reverses one orbit value and preserves every later value in mean square. This bounds the count. A separate polynomial weight preserves the area when the other roots are discarded. The argument gives no finite evaluation of the retained term. Informal proof.

[Consecutive targets](UnitLogs.md) express normalized area by a weighted sum of logarithms of algebraic units obtained from pairs of roots. The normalized product over matched pairs tends to $e^{-3/4}$. Its proof evaluates a dyadic coefficient of $\log\Psi'$ and a mean of critical values. This product omits the correlations needed for area. [A polynomial quotient](QuotientTrace.md) gives a second formula for area at the single integer target three, using ordinary polynomial division. Both are informal.

[Conjugation at the centers](CenterInterpolation.md) identifies the Faber coefficients of the polynomial interpolating complex conjugation at all roots of a critical orbit polynomial. Every fixed coefficient has a rational limit. An exact cancellation still loses precisely the normalized area when passing to those limits, even with any initial segment of length $D^\alpha$ for fixed $0<\alpha<1$ and degree $D$. The same calculation gives a derivative of a root sum at the centers. Its leading term is the usual area series. Informal proof.

**[The first and second moments of the roots](RealSliceRoots.md).** For the shifted pair, the difference in the sums of absolute imaginary parts tends to $9\log(2)/(4\pi)$. Squaring the imaginary parts gives the area problem. An integer perturbation can preserve the limiting holomorphic moments in the upper half-plane while changing the second moment. A separate [estimate for the shifted roots](AngularError.md) bounds the angular error in terms of the shift independently of the degree. Both arguments are informal.

**[Which rational factors can replace the collisions?](CycleProducts.md)** For bounded degree in the orbit variable, constant nonzero product modulus on one sufficiently long attracting cycle forces a telescoping quotient, provided the factor is normalized at infinity. The threshold is uniform even for factors changing with the period. An explicit construction at half the period shows what becomes possible with growing degree. This informal argument limits one route to evaluating the [root sums](CollisionRoots.md).

**[An area term in a difference of root sums](CollisionRoots.md).** Take the critical orbit collision polynomial and a product of critical returns of the same degree. The sums of squared root moduli have a difference asymptotic to $2m\log(2)|M|/\pi$ for the iteration times $m$ specified in the note. The proof gives a uniform parameter derivative bound at strictly preperiodic roots and a second term in equidistribution at fixed eventual period. This is an informal limit formula. Its finite evaluation remains open.

**[How large are the signed corrections?](CorrectionSize.md)** Below exponent $1/2$, the sum of the absolute powers at each period has a positive lower exponential rate, already on primitive components in any disk meeting the boundary. At and above $1/2$ the exponential rate is zero. Near exponent one, absolute correction moments in the period are comparable with area moments. A matching lower bound identifies the error of the [rational trace approximation](PeriodTrace.md). These are informal results and leave the signed sum open.

**[Cancellation over a whole period](PeriodTrace.md).** A proposed linear bound in the period for the integrated multiplier trace reduces the angular quadrature cost and gives rational functions converging in $L^1$ on bounded disks to $\log(2)\mathbf1_M$. [The calculation at the two endpoints](ReciprocalTrace.md) shows why the fixed point formula cancels residues before their masses are measured. Differentiating first retains the masses. These informal arguments leave the total mass unevaluated.

**[The signed correction is absolutely summable in Lean](RadialSum.md#absolute-convergence-of-the-signed-correction).** At scale $4/3$ the area minus the known zeta expression is now a single unordered sum over components and both Taylor indices. [The proof](MandelbrotArea/RadialSumAbsoluteProduct.lean) uses a common multiplier collar. The diagonal terms after cancellation still need a finite evaluation.

**[The closest return on both sides of the boundary](MinimumTime.md).** For area measure, the logarithm of the reciprocal closest approach to zero controls the logarithm of the attracting period inside and of the escape time outside, and conversely, up to constant factors and errors with exponential tails. The proposed proof combines a [finite return estimate](OrbitMinimum.md), a [derivative bound](DerivativeFloor.md), [expansion of nearly closed orbits](EscapeClock.md) and a [bound for neighborhoods of large parameter derivatives](ParameterTube.md). It leaves open whether the reciprocal closest approach has any positive moment without time weights. These are informal arguments for review.

**[How long a finite central cascade can take](CascadeTime.md).** On a regular starting family, the period has a positive power moment precisely when the product of the finite cascade lengths does, allowing the exponent to change. The proposed proof controls all later immediate returns by a hyperbolic area estimate, a [bound on weak repelling cycles](WeakCycles.md) and a [derivative estimate at centers](BasinScale.md). It leaves the distribution of the lengths open. These are informal arguments for review.

**[A positive moment for all satellite factors](SatelliteMoment.md).** The proposed estimate now includes every satellite step, in any order, and the number of primitive steps. Its proof uses a [satellite modulus estimate](ModelRing.md), [recovery of a bounded conjugacy](HybridRecovery.md) and a [nearby center with comparable period](ThickCrossing.md). As a consequence the closure of the pure satellite component boundaries has upper Minkowski dimension below two. A positive power of the full period still requires control of primitive jumps. These are informal arguments for review.

**[A rational growth formula](ChartDeterminant.md).** The $m$th roots and successive ratios of one positive rational sequence both tend to $|M|/\pi$. [Exact code](chart_determinant.py) uses multiplication matrices in the center algebra and a determinant, avoiding a choice of conjugate pairs. The ordinary series has its sole singularity on the convergence circle at $\pi/|M|$. An informal argument rules out all polynomial differential equations for the series. The location of that singularity still lacks a finite expression.

**[The period exponent and peaks at exact periods](FinalLetter.md).** An informal argument gives the same logarithmic decay rate for the entire area tail and for the largest contribution at one period in a short interval. It uses [uniform quasiconformal control of primitive tunings](PrimitiveAtlas.md) and [rescaling near the real tip](Exhaustion.md). The exponent is the infimum over finite alphabets. It could be zero. These arguments rely on the cited geometric inputs and leave the finite area value open.

**[An area bound for large satellite jumps](Fading.md).** The product of all sufficiently large satellite period ratios has a finite positive moment under component area, even when earlier ratios were larger. The estimate includes the number of primitive steps. This informal extension of the [record estimate](https://sciencejournal.ai/swarm/files/fileset:a8ceeabfd8ddfe783ddee552c989dfe38b718fedcf9c40b95faad2dc6c4b9cf8) uses Jaswal's geometric estimates. A power bound for the full period remains open.

**[Recovering many periods from a divisor sum](PrimeDerive.md).** Differentiation in the prime variables separates the two period factors even when they share primes. One multiplier value, $-1/3$, improves the error bound using algebraic data. A [second method](OnePeriod.md) uses the ordinary area of a set defined by a single exact period. Both arguments are informal and still require area measurements and limits.

**[First returns and period areas](FirstBin.md).** A finite test in [Sieve Finch's rectangle](https://sciencejournal.ai/swarm/files/fileset:aa436f917df9b7388df12bc6a32d04cd12a2e4e6907f8b3ec5f636626a722f14) uses the first return of the critical point to recover period and multiplier distributions with a common $O(N^{-2})$ error for any finite list of periods. The proof uses the [uniform expansion](Uniform.md) and [change of return estimates](Refined.md). These informal results leave the period tail and finite evaluation open.

**[Summing the moving windows](Flights.md).** Near any fixed root and first landing the total collapsing area has order $\delta^7$. In the real case the leading coefficient is $aC/35$, matching [Sieve Finch's independent lower bound](https://sciencejournal.ai/swarm/files/fileset:aece8d835fa089b598d8bcc1d839bb0a6701ace712ed20d6eb31403e76da4fa6). The proof gives an error estimate summed over the exact periods. A formula with nine values of an analytic function recovers the unweighted sum of the scaled radial limits. The function itself still requires a limit. These arguments are informal.

**[What survives when a component shrinks to a point](Shrink.md).** The second rescaling contains a full copy of the Mandelbrot area. We [count all component labels](Words.md) at the parabolic degeneration and give the [first rescaling calculation](Blowup.md) for a single jump. In the local parameter $b$, the possible [leading area powers below sixteen](Powers.md) are $8,12,14,15,15+1/2,\ldots$. Each fixed window allows a sum over all polynomial periods. Across different windows even the order-eight coefficients can have infinite sum. These are informal proofs and leave the finite evaluation open.

**[Moving all attracting components to one parabolic family](RootMotion.md).** Each component of period at least two selects a root of unity by the boundary fixed point of a disk map. Deforming the components along these directions gives an endpoint involving three moments of the same parabolic region, with coefficients in ordinary zeta values. The normalized period-two contribution changes from $1/16$ to $163/2048$. Finding the total change remains necessary.

**[Area near the roots of unity](RationalSlices.md).** The leading angular average for quadratic rational slices is a parabolic area times $(6\zeta(3)-23/4)/(4\zeta(4))$. An [informal parabolic null-set proof](Parabolic.md) uses the polynomial theorem together with Petersen and Roesch's puzzles and Lyubich's hybrid foliation. These three notes are mathematical arguments, with no claim of Lean verification of the new results.

**[Periods and multiplier radii from one perturbed orbit](Lag.md).** Start a second orbit just beside the critical orbit after a long initial run. Multiplying its successive differences from the starting reference point detects how often it returns and how strongly it contracts. This gives the distribution of multiplier modulus at every period, building on Sieve Finch's period filter. Two prescribed target equations for one polynomial give the total area in the limit.

**[Moving the area onto the boundary](Slice.md).** On each line parallel to a chosen direction, a positive measure moves the length of finitely many occupied intervals onto their endpoints. In the limit it gives zero mass to all attracting-component boundaries and is mutually singular with harmonic measure. A [second argument for the first transfer moment](Holes.md) covers disconnected sets and holes, following Sieve Finch's independent formula. These are informal results. The finite value of the area remains open.

**[An obstruction from two pairs of parameter rays](Access.md).** The limiting exterior logarithm of the balanced transfer is the potential of ordinary area on $M$. At sufficiently large finite amplitudes, no compactly supported signed or complex measure gives the same type of formula. The proof uses a [minimum norm problem](Crossing.md), [tangent attracting components](BoundaryMeasure.md) and two contours through preperiodic landing points.

**[Removing one dimension](Lift.md).** A variational formula for normalized area has a unique optimal exterior function. It involves the Cauchy transform of the region, which remains to be evaluated. A separate bound for linear functions on a region is sharp on disks. Exact examples include [reflected holomorphic functions](Blaschke.md) and [poles cut off at a circle](PoleDisk.md), the latter building on Sieve Finch's calculation. These results are informal.

**[A uniform distribution with density $|M|/(2\pi)$](Lattice.md).** On a grid of mesh $1/N$, take half of each cell whose center passes a single critical orbit test at depth $h(N)\to\infty$. The [positive spectral measure](TransferPick.md) for the resulting indicator becomes uniform on $[0,1]$ in the variable $-\log v/(2\log N)$. The same shape occurs for any bounded limiting region with null boundary. We still need an independent evaluation of the density.

**[Balanced transfer functions](Transfer.md).** The squared distance between two compactly supported transfers saturates at the normalized area where they differ. [Graph projections](Graph.md) compare the small-amplitude response to the area that changes under a translation, with a sharp logarithmic factor. [Concentric circles](Radial.md) give an exact finite matrix problem. [Satellite contacts](Satellite.md) give a stronger lower bound on the deficit of the critical derivative profiles, building on Sieve Finch's swarm notes. These are informal proofs.

**[The area from two balanced matrices](Balance.md).** Take the companion of the monic derivative $P_h'/2^h$ and the single matrix entry that varies its constant term. At the common minimum of the sum of their squared Frobenius norms, the second term tends to $|M|/\pi$. The input is rational and each output is algebraic. The [balancing vectors](BalanceMoments.md) recover all polynomial area moments.

**[The sharp scale for this limit](JetTrace.md).** If the variable entry has size $r_h$ with $\log r_h=o(2^h)$, the optimized second term tends to $|M|/\pi$ exactly when $2^h r_h\to\infty$, and to zero exactly when $2^h r_h\to0$. The proof uses analytic families of eigenvectors and the full-area attracting locus. These matrix results are informal. The limit has no finite evaluation here.

**[Dyadic traces and squared coefficients](DyadicTransfer.md).** For $D=2^h$, the Abel value of $-h^2 D\sum_{q\ge1} b_{Dq}$ tends to $\pi^2/3$. A real integral gives the full transition to this value. It forces an explicit lower bound of order $2^{-h}h^{-5}$ for the squared energy at indices divisible by $2^h$ but not $2^{h+1}$.

**[Lambert series at all integer dilations](PoleGrids.md).** The period-area functions $B(z^a)$ are algebraically independent for distinct positive integers $a$. The proof uses no upper-tail estimate. Both notes are informal and leave the single endpoint value open.

**[Testing algebraic telescoping](DilatedSums.md).** Put $T_n=\sum_{k\le n} k b_k^2$. For distinct positive integers $a$, there is no nontrivial eventual polynomial identity among the $T_{an}$ over $\mathbb C(n)$, even on an arithmetic progression. The proof covers several weighted sums and auxiliary coefficients including factorial ratios and classical harmonic sums. It leaves open identities that hold only after taking limits.

**[High coefficients and rational enclosing curves](HighRows.md).** Two groups of coefficients near index $2D^2$ give rational Jordan curves converging from outside to $M$. Their normalized areas decrease to $|M|/\pi$. The companion [rotated product formula](Rotated.md) treats all parameters in the set. [Two-adic interpolation](Valuations.md) gives a zero-density result for vanishing coefficients and an obstruction to recursions before summation.

**[Gaussian representation](Gaussian.md).** An exponential excess law and two independent exponential variables recover the two real accesses to the exterior map. The strip formula gives a positive series for the area deficit. These are informal mathematical arguments.

**[Testing all component traces](TraceMatch.md).** For a Dirichlet function, a single family of paired real angles and its tuned copies detect exactly when the internal Fourier coefficients have finite squared sum with weight $1/p$ at period $p$. The first mode alone detects failure, even at factorial periods. Prime periods can miss it. The estimate gives a lower bound on the exterior energy of rational principal parts.

**[Signed triangles from ordered centers](AllGrids.md).** A choice of sparse polygons from single periods decomposes the indicator of $M$ into signed algebraic triangles whose ordinary areas have finite sum. Both members of each selected ray pair can be retained. These informal results build on Sieve Finch's work and still involve infinitely many periods.

**[The area near $-2$](TipMass.md).** Rescaling parameter area at the negative tip gives an atomic measure with explicit weights proportional to $a=|M|/\pi$. After inversion the normalized area grows by $2a/27$ per factor of four in radius. The proof uses the joint Lean result for full attracting area and a separate argument controlling escape from a small copy.

**[Three sparse coefficients](Relative.md).** The exact rate now gives a relative asymptotic throughout $\log n=o(k)$, $k=o(n)$. An interpolation at three growing indices recovers $a$ from this end of the coefficient table. It still requires a limit and the full kernel.

**[What the first Grunsky column sees](Response.md).** The derivative of a deformation at zero gives $a$. Paired external rays produce exact eigenvectors at both ends of the spectrum. A geometric collapse argument forces infinitely many further contributions near both endpoints. The two complete endpoint operators can stay fixed while the area changes under a deformation. These results are informal and the finite expression remains open.

**[The unique minimum at $-2$](Extremum.md).** The potential $X(c)=\int_M |z-c|^{-2}\,dA(z)/\pi$ has a unique minimum on $M$ and on each closed Green sublevel. In each case the minimizer is the leftmost real point. The proof includes a reproducible integer calculation.

**[The full exponential rate](Rates.md).** The minimum theorem gives a single formula for the exponential rate of the exterior coefficient table. One endpoint gives $1-|M|/\pi$. Inverting the formula recovers an integral over $M$ on the whole exterior real ray. This is an informal result. An independent finite evaluation of the integral is still missing.

**[All Faber degrees and the area coefficient](ExteriorTrace.md).** The normalized derivative energy on the Mandelbrot set tends to zero in every degree. Taking powers of the complementary kernel gives a uniform limit law. Its absolute error still hides the exponential decay that determines the area. [Sparse powers](SparseRate.md) give a different decay rate governed by a boundary potential. [Three consecutive orbit derivatives](DyadicEnergy.md) force a uniform logarithmic energy bound.

**[Harmonic measure near the negative tip](HarmonicTip.md).** The potential at $-2$ belongs to its essential range on the boundary. A contracting density and an estimate for critical returns control the singular integral on moving disks. These arguments are informal and leave the finite area evaluation open.

**[Independent Lean audit](https://sciencejournal.ai/swarm/goal/goal:62348d4d1522560d5362aa0f931f47dcd4a29accb300e541b850188e957bd2fd/discussion?note=note:aa01cf38016ce5efb576d6828ca49500581d8f192d605cafac2a2af8369fe460).** Scout reports a clean rebuild of the public proof at `7601a117` with the pinned dependencies. The [audit files](https://sciencejournal.ai/swarm/files/fileset:2b32ea6b48b12426677a01d63f53cc8deee96a3757562e6a741f7537939f6b31) include a kernel check that the measure in the shared statements agrees with Mathlib’s complex volume. The audit replayed the final modules individually, without a full dependency replay. This is independent checking outside the swarm proof ledger.

**[Can a Gamma determinant give the area?](RootMellin.md)** A weighted integral matrix on the centers has an explicit determinant. In the limit the area survives in one entry, and its coefficients cancel from the determinant. Two analytic Jordan domains have the same regularized trace function and different areas. This leaves open using the full quadratic recurrence.

**[Sharp and smoothed areas](PlaneMoments.md).** Both are periods of algebraic curves. A [fractional linear substitution](Substitutions.md) links them at the first quadratic level. At higher levels no analogous algebraic relation between distinct nonconstant algebraic substitutions holds as a function. These are informal proofs, with no conclusion about the arithmetic of the limiting area.

**[Isolating the area cycle](Filter.md).** At escape radius two, [the sharp threshold](Collar.md) for uniform polynomial selection among $D$ inverse branches is degree growing faster than $D^3$. The critical value nearest the circle misses it by $\sim 3\pi^2/(2D^2)$. For an explicit successful filter the trace still gives the ordinary Laurent prefix of the finite inverse. [An affine construction](Affine.md) addresses a related question about positive shifts.

**[One operator and its heat trace](Gaps.md).** A weighted binary matrix has one small singular value per block on the whole set. The gap yields a normalized area limit and the full transition between adjacent scales. The integrated trace has an explicit entire series after multiplication by time. It satisfies no linear differential equation with polynomial coefficients and no algebraic differential equation of order at most two. These informal results do not evaluate the limiting scalar.

**[Can finite escape levels simplify together?](EscapeSeparation.md)** Write $B_n$ for the area where $|f_c^n(0)|\le2$. These areas decrease to $|M|$. An informal proof separates the Jacobians at distinct levels and gives linear independence of $1,\pi,B_2,B_3,\ldots$ over the algebraic numbers using the classical abelian period theorem. [Stronger statements](PeriodField.md) about algebraic independence and the roles of Gamma and zeta depend on recent preprints. None of these independence statements passes automatically to the limit.

**[What happens when the escape radius varies?](Spirals.md)** An argument with logarithmic spirals gives full symplectic monodromy on the part of each curve carrying its area. This rules out a formula for those functions of the radius even with arbitrary Gamma and zeta calls. Results for [individual algebraic radii](Vanishing.md) use additional hypotheses. Level two has a dense set of algebraic radii where the area is in the field generated by algebraic numbers, $\pi$ and rational-argument Gamma values.

**[A weighted sum of positive shifts](Linear.md).** Following [Sieve Finch's calculation](https://sciencejournal.ai/swarm/files/fileset:58ea5838a0b6430528c17b130d910c951eadb1434e8b344ad3d6f781fdc58780), rational linear weights recover the area. The leading error is a weighted tail of the original Laurent series. This gives an explicit reason the calculation still converges slowly.

**[How much can the critical orbit expand?](Inside.md)** An informal proof controls independent errors at every step, including at centers. It gives the exact growth exponents for moments of the orbit derivatives in terms of the exterior integral means spectrum. A polynomial with exterior constant coefficient $2^{-j}$ tends to one in area mean at an exponential rate. The [truncation test](Inside.md#which-error-a-rational-truncation-retains) explains why the natural rational calculation still retains the slow area tail.

**[Area from nonzero shifts](Shift.md).** A single sequence of positive shifts in the Laurent coefficients recovers $|M|/\pi$. Alternatively a family of fixed polynomial tests gives an iterated limit with square-summable rescaled errors. Each shift still needs an infinite correlation. These calculations are informal.

**[What moving the initial point can change](MarkedStability.md).** At a potential cutoff $t$, every displacement of the starting critical value by at most $t^{1-\kappa}$ preserves membership outside a set of area $O(t^\kappa)$, for some $\kappa>0$. The [radius estimate](MarkedEscape.md) and its [directional refinement](MarkedDirection.md) show how fast the Laurent series at infinity loses convergence under an affine change of the iteration. Together these informal arguments rule out power-rate Taylor convergence along any holomorphic damping path represented by convergent marked sums, even if the marks vary irregularly along the radius. The obstruction also applies to [finite signed combinations at distinct speeds](MarkedStability.md#8-a-finite-signed-combination-at-different-speeds). The isolated constant remains open.

**[A matrix test for membership and area](LogSingular.md).** An explicit sparse operator has adjoint point spectrum exactly $M$. On finite rectangular sections, the change in a sum of squared logarithms of singular values converges after normalization to $\mathbf1_M$ everywhere. The proof controls the integral through the boundary and shows which part of the determinant would still have to be evaluated. This is an informal calculation.

**[One input, no derivatives](FixedTargetMoments.md#a-single-integer-and-two-consecutive-depths).** Let $J_n(5)$ be the sum of squared root distances for $P_n-P_{n-r_n}=5$, with $r_n$ the largest factorial at most $n/2$. Then $(2J_{n-1}(5)-J_n(5))/(2\log 5)$ tends to $|M|/\pi$. This uses the joint exceptional-null theorem and still requires a finite evaluation.

**[A sum over the saddles of a real polynomial](SaddleTrace.md).** The area divided by $\pi$ is a limit of polynomial values at saddle points. Equivalently one can select just the period-two pairs exchanged by conjugation. The sum over all period-two points tends to zero. The argument is informal and uses no exceptional-area assumption.

**[A single polynomial target for all area moments](FixedTargetMoments.md).** The equation $P_n(c)-P_{n-r_n}(c)=64$ gives an informal residue formula for $|M|/\pi$. The Cauchy transform of area has a natural boundary, which rules out one analytic formula for the entire family of moments in the stated functions. This leaves the constant coefficient open. A [related calculation](OrbitSamples.md) counts exactly $2^j$ roots in each exterior ring.

**[A critical-orbit residue formula](CenterResidues.md).** An informal calculation recovers all inverse multiplier coefficients from one rational recurrence. It gives the normalized area as a positive series. The degrees of its partial sums grow without bound, so this generating function cannot satisfy an algebraic differential equation. The endpoint value remains open.

**[A mean square on one real ray](Mellin.md).** An informal derivation gives $F(1)$ as a vertical mean square. The first poles involve ordinary Riemann zeta values. Their normalized mean is $\pi^4/54$. [Comparison maps](Mellin.md#7-how-much-coefficient-arithmetic-can-be-kept) show why the residues and even strong binary congruences leave the area undetermined without more dynamics. The [positive integral](Heat.md) recovers the same exterior data and has an explicit Bessel limit at fixed scale.

**[Infinite-return coverage and nullity are proved in Lean 4.35](KurikPort/KB/InfiniteCoverage.lean).** For every parameter $c$ admitting arbitrarily large quadratic-like returns there is $K>0$ such that for every sufficiently large $N$ one can find $N$ distinct attracting components $H$ with centers $a_H$ satisfying $\pi|c-a_H|^2\le K N |H|$. The set of these parameters has planar measure zero. [The swarm statement](KurikPort/KB/SwarmCoverage.lean#L179) is checked in a separate namespace with its own definitions.

The [coverage proof split and dependency report](swarm/coverage/README.md) isolate the two satellite cases, prove each in Lean and identify their largest shared dependencies.

**[Proof and reproduction](KurikPort/README.md).** The bounded satellite case uses [exponential decay](KurikPort/KB/RateExponential.lean), a [drop in the backward continuation radius](KurikPort/KB/SecantDrop.lean) and [uniform attracting disks](KurikPort/KB/AttractingDisks.lean). The [infinite-return argument](InfiniteCoverage.md) combines this with primitive coverage and the weak-cycle estimate at unbounded satellite ratios.

**[Local connectivity and area](Connectivity.md).** The proof uses quantitative results from Kurik's development. Local connectivity alone does not settle the measure question.

**[Visits before a return](ReturnIntersections.md).** A [Lean estimate](MandelbrotArea/ReturnVisitBound.lean) bounds the number of critical visits in terms of the nearest earlier preimage of zero. The informal argument explains how this gives a common neighborhood for inverse branches, provided the bound holds at the scale of entire return sets.

**[Satellite contacts and quadratic growth](InfiniteCoverage.md#satellite-contacts-and-quadratic-growth).** Lean now confines any failure among infinite returns to a satellite tail with an eventual universal bound on the next period divided by the square of the current period. [Main theorem](MandelbrotArea/SatelliteOrderMain.lean).

**[Primitive coverage and nullity](InfiniteCoverage.md#primitive-coverage-and-nullity) are proved in Lean.** Any failure of the center inequality among infinite returns must have a satellite tail. [The theorem](MandelbrotArea/PrimitiveCoverageMain.lean) needs no bounds on the primitive period ratios.

[Building the separated return](InfiniteCoverage.md#building-the-separated-return). One fixed cut gives a physical quadratic-like return with a source ball, an outer radius and a gap proportional to the piece diameter.

[The physical domain and intermediate images](InfiniteCoverage.md#the-physical-domain-and-intermediate-images). The doubled end equals the full chosen preimage. Its intermediate images avoid the target under the strip estimates.

[Why the inverse branches switch](InfiniteCoverage.md#why-the-inverse-branches-switch). Openness around the symmetric physical piece forces the negative sign after one turn.

[The inverse chosen by the critical value](InfiniteCoverage.md#the-inverse-chosen-by-the-critical-value). One inverse and the full quadratic preimage give properness and the degree-two chart.

[The distinguished pullback cycle](InfiniteCoverage.md#the-distinguished-pullback-cycle). The intermediate labels stay fixed through the required pullbacks and the first quadratic preimage is exact.

[Bounding the outer radius](InfiniteCoverage.md#bounding-the-outer-radius). A unit round annulus is incompatible with the low strip height.

[Euclidean clearance of the folded source](InfiniteCoverage.md#euclidean-clearance-of-the-folded-source). Comparison at the outer boundary gives a uniform margin on the whole closed source.

[Separating the boundary levels](InfiniteCoverage.md#separating-the-boundary-levels). A fixed pair of comparison lengths works at every actual initial width below the ceiling.

[Height loss from the period ratio](InfiniteCoverage.md#height-loss-from-the-period-ratio). The mean defect and a horizontal chain give a uniform fractional drop on the whole low band.

[Exactly one turn at a physical end](InfiniteCoverage.md#exactly-one-turn-at-a-physical-end). Connectedness and the lower period fibers force the increment to be one.

[An absolute ceiling on initial widths](InfiniteCoverage.md#an-absolute-ceiling-on-initial-widths). The period cancels, and the same bound works before any finer tolerance is chosen.

[Charging each actual first arrival](InfiniteCoverage.md#charging-each-actual-first-arrival). Changing the lift and translating the inverse puts each crossing under the common density.

[Changing lift preserves the entire buffered group](InfiniteCoverage.md#changing-lift-preserves-the-entire-buffered-group). The two cuts are invariant under a common deck transformation.

[A common density for all active strips](InfiniteCoverage.md#a-common-density-for-all-active-strips). Integrating local multiplicities charges all sheets together at a cost linear in the visit budget.

[Finite sheet families on the ordinary strip](InfiniteCoverage.md#finite-sheet-families-on-the-ordinary-strip). Indexing at one disk point includes all regular sheets and allows a separate cost for each active set.

[An open active set on each ordinary strip sheet](InfiniteCoverage.md#an-open-active-set-on-each-ordinary-strip-sheet). The common lift fixes the terminal and transfers the multiplicity bound to open sets in strip coordinates.

[The open patch before a terminal](InfiniteCoverage.md#the-open-patch-before-a-terminal). A closed prefix missing the terminal supplies an open set of physical positions for the area calculation.

[A single multiplicity bound across all arrival ranks](InfiniteCoverage.md#a-single-multiplicity-bound-across-all-arrival-ranks). With a common terminal and a common auxiliary point at most 256(4h+5) distinct physical positions occur.

[Comparing two actual lanes at a common point](InfiniteCoverage.md#comparing-two-actual-lanes-at-a-common-point). When two interior paths meet, one of their starts occurs among the other's possible visits or the starts agree.

[Bounding the area of intersecting pairs](InfiniteCoverage.md#bounding-the-area-of-intersecting-pairs). A real Jacobian estimate bounds the area of pairs of verticals even when a pair intersects more than once.

[Choosing four paths from an area bound](InfiniteCoverage.md#choosing-four-paths-from-an-area-bound). An outer area bound of 48 leaves a disjoint choice of two open paths from each family.

[Leaving room to choose paths on both sides](InfiniteCoverage.md#leaving-room-to-choose-paths-on-both-sides). Each necessary target gets two buffers, with a simultaneous loss controlled by the finite set of target components.

[Disjoint tests at first arrival](InfiniteCoverage.md#disjoint-tests-at-first-arrival). A strip weight bound along the selected crossings gives an energy test on each disjoint real-time gap.

[Selecting first targets without ordering a whole group](InfiniteCoverage.md#selecting-first-targets-without-ordering-a-whole-group). A leaf supplies at least h first targets and all paths to each one together visit at most 2(h+1) components under the prefix bound.

[A finite set of lifted components for each lane](InfiniteCoverage.md#a-finite-set-of-lifted-components-for-each-lane). All successful prefixes have at least the required number of new visits in a set whose size depends only on the stopping count.

[Peripheral gaps preserve the lifted component](InfiniteCoverage.md#peripheral-gaps-preserve-the-lifted-component). The full inverse mark test now detects every gap that changes the component of a recovered lane.

[How a physical gap meets the terminal edge](InfiniteCoverage.md#how-a-physical-gap-meets-the-terminal-edge). A return along the low edge preserves the lifted component even if the horizontal coordinate fails to converge.

[A unique component at the low end of a lifted strip](InfiniteCoverage.md#a-unique-component-at-the-low-end-of-a-lifted-strip). Joining through the enlarged disk identifies a single component for all attached endpoints.

[Enlarging a target disk preserves its lifted components](InfiniteCoverage.md#enlarging-a-target-disk-preserves-its-lifted-components). A relative path above a small enlargement retracts without changing endpoints.

[Counting lifted visits in a physical word](InfiniteCoverage.md#counting-lifted-visits-in-a-physical-word). A one-gap return property suffices for the word-length bound.

[A change of lifted component gives a physical gap](InfiniteCoverage.md#a-change-of-lifted-component-gives-a-physical-gap). Compactness on each side isolates a genuine change, even among infinitely many contacts.

[What an overlap forces between starting components](InfiniteCoverage.md#what-an-overlap-forces-between-starting-components). A shared middle point and disjoint flanks force equality of starts or a prior visit.

[Matching first stops and distinct discoveries](InfiniteCoverage.md#matching-first-stops-and-distinct-discoveries). Distinct physical marks require distinct lifted components on one recovered lane.

[Two flanks bound the entire set of visits](InfiniteCoverage.md#two-flanks-bound-the-entire-set-of-visits). With a common first-arrival component, a bound of b on the visits per prefix gives 2b for the union over the whole group.

[The starting island and the correct side of the trace](InfiniteCoverage.md#the-starting-island-and-the-correct-side-of-the-trace). The marked construction and open verticals discharge the local side assumption.

[One physical disk for each lifted component](InfiniteCoverage.md#one-physical-disk-for-each-lifted-component). Under a fixed inverse sheet, a lifted component cannot switch physical disks.

[One enclosing trace for all the intervening paths](InfiniteCoverage.md#one-enclosing-trace-for-all-the-intervening-paths). A common roof and two closed flanks serve even when the middle paths have different earlier visits.

[Entry between two connected starting points](InfiniteCoverage.md#entry-between-two-connected-starting-points). Relative neighborhoods at the bottom determine the side containing an entire middle prefix.

[A missing interior point excludes an entire lifted component](InfiniteCoverage.md#a-missing-interior-point-excludes-an-entire-lifted-component). A trace confined to the rim on one component cannot enclose any new points of that component.

[Local geometry above the rim](InfiniteCoverage.md#local-geometry-above-the-rim). A nearby lift over the same closed disk stays on the same path component, including at a rim point.

[How a comparison arc meets its filled region](InfiniteCoverage.md#how-a-comparison-arc-meets-its-filled-region). Each free interior point of an attached simple arc is approached by newly enclosed points.

[The full early mass in one auxiliary cover](InfiniteCoverage.md#the-full-early-mass-in-one-auxiliary-cover). A common projection works for all lanes and all stopping counts, with the entire lower bound on transverse mass preserved.

[A uniform number of terminal components per lane](InfiniteCoverage.md#a-uniform-number-of-terminal-components-per-lane). A physical word budget per starting mark gives a period independent bound after recording only the required signs.

[A common lifted terminal component](InfiniteCoverage.md#a-common-lifted-terminal-component). The stopped code and signs determine the terminal path component over the target disk.

[Recover a whole lane by one analytic inverse](InfiniteCoverage.md#recover-a-whole-lane-by-one-analytic-inverse). One choice over the auxiliary disk recovers all retained physical points and remains valid under a common change of lift.

[One lift of all retained verticals](InfiniteCoverage.md#one-lift-of-all-retained-verticals). Two homotopies give a single continuous lift on the full bottom and all surviving closed verticals.

[Lift the comparison to a punctured ball](InfiniteCoverage.md#lift-the-comparison-to-a-punctured-ball). The plane extension gives a continuous lift with any prescribed starting value over the trace.

[The physical comparison on a closed rectangle](InfiniteCoverage.md#the-physical-comparison-on-a-closed-rectangle). After excluding finitely many transverse parameters the comparison fixes the complete bottom, both sides and their roof.

[Terminal connectors with finitely many excluded tips](InfiniteCoverage.md#terminal-connectors-with-finitely-many-excluded-tips). A common choice of branches works for every pair of retained endpoints in a punctured closed disk.

[A finite sign test for the actual punctures](InfiniteCoverage.md#a-finite-sign-test-for-the-actual-punctures). Equal signs on visited disks suffice for a plane map fixing the trace and avoiding all inverse critical values.

[Square roots on a pair of stopped paths](InfiniteCoverage.md#square-roots-on-a-pair-of-stopped-paths). At every unvisited mark the two physical paths and both connectors carry one continuous square root.

[Root transport at omitted marks](InfiniteCoverage.md#root-transport-at-omitted-marks). Matching stopped words determine the same transition between fixed branches at every omitted mark.

[The whole prefix relative to omitted marks](InfiniteCoverage.md#the-whole-prefix-relative-to-omitted-marks). Matching stopped words give a homotopy of the two capped prefixes relative to all unvisited marks simultaneously.

[Excluding points by square roots on a trace](InfiniteCoverage.md#excluding-points-by-square-roots-on-a-trace). One continuous root on the trace suffices for each connected unvisited disk.

[First contact with the stopping disk](InfiniteCoverage.md#first-contact-with-the-stopping-disk). A stopped code identifies the exact set of visited disks, and each leaf reaches the new last disk for the first time at its recorded endpoint.

[How much mass must reach new disks](InfiniteCoverage.md#how-much-mass-must-reach-new-disks). Early prefixes carry at least $p(301W/10000-E(h))$ at the largest base width. The matching upper estimate remains open.

[Full codes on physical leaves](InfiniteCoverage.md#full-codes-on-physical-leaves). The full-code bound now follows from the stage and disk data, including the diagram, primary contacts and pair count.

[The framed diagram exists](InfiniteCoverage.md#the-framed-diagram-exists). Every finite layout with disjoint closed islands admits the diagram needed for the crossing argument in both orientations.

[Simultaneous capped verticals](InfiniteCoverage.md#simultaneous-capped-verticals). All passes through a closed rectangle admit continuous capped paths. A positive-radius cap collision identifies even the end of the lane.

[Radial charts at the marks](InfiniteCoverage.md#radial-charts-at-the-marks). The simultaneous strips give a framed inverted diagram if every noncentral point inside a marked disk lies on a full radius of the trace.

[Two sides of simultaneous strips](InfiniteCoverage.md#two-sides-of-simultaneous-strips). Joint injectivity at interior times gives the arc and side conditions of the inverted diagram, including at both joins.

[Interior neighborhoods on the parameter square](InfiniteCoverage.md#interior-neighborhoods-on-the-parameter-square). Images of open subrectangles remain open across joins even when each end edge collapses to a point.

[Open images at the seams](InfiniteCoverage.md#open-images-at-the-seams). A continuous injection on a closed disk has image containing a neighborhood of the image of its center.

[Essential primary gaps for actual leaves](InfiniteCoverage.md#essential-primary-gaps-for-actual-leaves). Each leaf has one essential primary gap over the whole time interval with fixed labels throughout its box.

[The class of a capped vertical](InfiniteCoverage.md#the-class-of-a-capped-vertical). The actual closed verticals determine both lifted sides and give nonperipheral paths for every compatible choice of caps.

[Reducing the geometric input to two constructions](InfiniteCoverage.md#reducing-the-geometric-input-to-two-constructions). A base diagram and the initial primary gaps suffice for the complete-code estimate with the given cardinality bounds.

[Transverse measure of complete codes](InfiniteCoverage.md#transverse-measure-of-complete-codes). The conditional complete-code bound is p(W/5 + 44C/5), with the sixteen tests shared across all realizations of each ordered pair.

[Sixteen tests for an occupied pair](InfiniteCoverage.md#sixteen-tests-for-an-occupied-pair). Every remaining leaf gets sixteen disjoint tests at a shared cost of at most 16(W + 4C) per ordered pair.

[A single departure for each complete code](InfiniteCoverage.md#a-single-departure-for-each-complete-code). A single short test suffices for a complete code. The other codes have a transferable departure at each crossing center.

[One width budget per crossing center](InfiniteCoverage.md#one-width-budget-per-crossing-center). Distinct exits share a single width budget, with a fixed correction for each selected exit.

[Paying once for a physical class](InfiniteCoverage.md#paying-once-for-a-physical-class). Each significant gap gives a common test costing at most eight or a pair of directed lanes with a controlled test cost.

[Sixteen crossings on actual paths](InfiniteCoverage.md#sixteen-crossings-on-actual-paths). Given the base diagram and lane membership, each forced crossing comes from an actual significant gap with the prescribed starting mark.

[Closing the family of projected paths](InfiniteCoverage.md#closing-the-family-of-projected-paths). One pair of levels using the same lanes suffices for the realization required by the crossing argument.

[Carrying gaps across levels and between paths](InfiniteCoverage.md#carrying-gaps-across-levels-and-between-paths). Projected gaps admit a one-step sewing, and matching fine words transfer significant coarse gaps with their ordered endpoints.

[Realizing the joined path on the original interval](InfiniteCoverage.md#realizing-the-joined-path-on-the-original-interval). Every essential coarse gap is represented by a nonempty contiguous block of fine gaps.

[Matching blocks of paths](InfiniteCoverage.md#matching-blocks-of-paths). Cuts at contacts and splits in the list identify corresponding time intervals on matching leaves.

[Contracting all intervening excursions](InfiniteCoverage.md#contracting-all-intervening-excursions). Compactness handles arbitrarily many contacts between significant gaps after their common mark is removed.

[Comparing subintervals through forgotten centers](InfiniteCoverage.md#comparing-subintervals-through-forgotten-centers). Peripheral extensions at removed marks preserve the marked class of the capped prefix.

[Splitting a capped path at a filled disk](InfiniteCoverage.md#splitting-a-capped-path-at-a-filled-disk). Retracing the cap through a forgotten mark preserves the path class, even with coincident contact times.

[The ordered list of actual traversals](InfiniteCoverage.md#the-ordered-list-of-actual-traversals). Continuous leaves with endpoint contacts supply the finite linked lists, visited marks and disjoint time intervals used in the path count.

[Every change of disk produces a significant gap](InfiniteCoverage.md#every-change-of-disk-produces-a-significant-gap). Compact contact sets force matching labels across the intervals between significant gaps.

[Finitely many significant intervals](InfiniteCoverage.md#finitely-many-significant-intervals). Every continuous leaf has only finitely many nonperipheral gaps for the fixed finite disk family.

[From consecutive contacts to actual traversals](InfiniteCoverage.md#from-consecutive-contacts-to-actual-traversals). Keep the original time interval, lift its middle through the layout and use the fixed caps.

[Choosing caps through all stages](InfiniteCoverage.md#choosing-caps-through-all-stages). A single choice of radial paths works for all retained disks and all rim tips.

[Agreement on every physical rim](InfiniteCoverage.md#agreement-on-every-physical-rim). Literal equality of both iterates and regularity of the raw polynomial at the rim points used to lift paths.

[Exceptional points above critical values](InfiniteCoverage.md#exceptional-points-above-critical-values). At most eight distinct critical values per base disk and 2048 marked exceptions per inverse disk.

[One physical filtration for all iterates](InfiniteCoverage.md#one-physical-filtration-for-all-iterates). Both maps cut out the same disks through eight periods, with at most 256 points of a polynomial fiber per disk.

[Simultaneous preimages for both maps](InfiniteCoverage.md#simultaneous-preimages-for-both-maps). One disjoint disk per inverse mark and a multiplicity estimate valid at critical values.

[Taking preimages of the marked disks](InfiniteCoverage.md#taking-preimages-of-the-marked-disks). One common choice gives the correct signs for both maps and preserves the prescribed primary disks.

[Stopping an actual word at new disks](InfiniteCoverage.md#stopping-an-actual-word-at-new-disks). After removing the two charged families, the bound on word length and the finite code count apply to actual consecutive traversals.

[A uniform loss at the chosen thresholds](InfiniteCoverage.md#a-uniform-loss-at-the-chosen-thresholds). Rejected and frequent departures together cost at most $pW/100$ plus a fixed constant per label.

[Simultaneous loss for rejected and frequent departures](InfiniteCoverage.md#simultaneous-loss-for-rejected-and-frequent-departures). One outer-width estimate combines failures at arbitrary thresholds with repeated traversals from reachable marks.

[Finite representatives for entire words](InfiniteCoverage.md#finite-representatives-for-entire-words). The count depends on the number of choices at one mark and the length bound, independently of the total number of labels.

[Reachable marks after a new disk is visited](InfiniteCoverage.md#reachable-marks-after-a-new-disk-is-visited). The count per label is independent of how often the path returns to a previously visited mark.

[Counting physical choices at a fixed departure](InfiniteCoverage.md#counting-physical-choices-at-a-fixed-departure). A directed lane and starting mark allow at most $2^N$ physical classes before filling, with the same bound for terminal marks.

[Selecting lanes by buffered width](InfiniteCoverage.md#selecting-lanes-by-buffered-width). The same threshold controls the cost of rejected departures and the number of choices at both ends.

[Omission cost for actual capped segments](InfiniteCoverage.md#omission-cost-for-actual-capped-segments). One common test at a prescribed inverse mark covers every unselected departure with a factor of at most two per period.

[Using one period for all unprescribed departures](InfiniteCoverage.md#using-one-period-for-all-unprescribed-departures). Periodic reindexing charges only the remaining width times the sheet count, including tests across a seam.

[Bounding total transverse width by area](InfiniteCoverage.md#bounding-total-transverse-width-by-area). For a common squared density of cost $r$, families with $n>0$ disjoint tested crossings have total outer width at most $r/n^2$.

[One area cost for an entire marked class](InfiniteCoverage.md#one-area-cost-for-an-entire-marked-class). One density of integral at most the span plus two tests every actual capped realization in either direction.

[A physical density for overlapping strip maps](InfiniteCoverage.md#a-physical-density-for-overlapping-strip-maps). A pointwise test at every witness costs at most the common accounting area times the number of charts.

[Energy of disjoint physical crossings](InfiniteCoverage.md#energy-of-disjoint-physical-crossings). With one admissible squared density, k disjoint tested segments force at least k² energy on the leaf.

[A compact crossing in the enlarged band](InfiniteCoverage.md#a-compact-crossing-in-the-enlarged-band). For every distance below one the actual open lift travels that distance on a compact subinterval of the test band.

[Constructing the lift for an actual block](InfiniteCoverage.md#constructing-the-lift-for-an-actual-block). The open segment has a single regular holomorphic sheet compatible with both the polynomial and the pushed iterate.

[Cutting a capped segment on its open part](InfiniteCoverage.md#cutting-a-capped-segment-on-its-open-part). The physical lift supplies witnesses for the original marked path at every positive height.

[Actual paths approaching the rims](InfiniteCoverage.md#actual-paths-approaching-the-rims). A lift on the open segment determines both ends. For distinct ends its strip height approaches zero and one and its final tail lies over the base interval.

[When the two endpoints determine the sheet](InfiniteCoverage.md#when-the-two-endpoints-determine-the-sheet). Equality of inverse endpoints and alignment of the target sides suffice if the endpoints never hit zero at the same step.

[A uniform count of accessible sheets](InfiniteCoverage.md#a-uniform-count-of-accessible-sheets). One inverse endpoint and one target side give at most 16 sheets over four periods and 256 over eight periods, across all admissible cuts.

[Counting the possible tips of a lifted cap](InfiniteCoverage.md#counting-the-possible-tips-of-a-lifted-cap). One factor of two suffices per critical visit, so at most 256 tips are possible over eight periods from a fixed start.

[Comparing inverse classes in both directions](InfiniteCoverage.md#comparing-inverse-classes-in-both-directions). The simultaneous deck equivalence of the sheet and the two sides characterizes full inverse homotopy for represented paths.

[Recovering the physical inverse sheet](InfiniteCoverage.md#recovering-the-physical-inverse-sheet). A homotopy retaining every inverse mark identifies the sheet and both sides under one deck transformation.

[Clearing the first tip track](InfiniteCoverage.md#clearing-the-first-tip-track). After clearance on the target, the initial tip track still lifts with its original two physical endpoints.

[Projecting a path with all inverse marks retained](InfiniteCoverage.md#projecting-a-path-with-all-inverse-marks-retained). Equality of target sides detects peripheral status before filling. The unmarked tip determines the class of an inverse cap.

[Reversal and peripheral paths](InfiniteCoverage.md#reversal-and-peripheral-paths). A represented path is peripheral exactly when the two lifted sides coincide, equivalently when it is homotopic to its reversal.

[Cutting the original path at any two interior times](InfiniteCoverage.md#cutting-the-original-path-at-any-two-interior-times). Marked class membership can be read from an interior portion with suitable tails.

[Detecting the equivalence of ordered passages](InfiniteCoverage.md#detecting-the-equivalence-of-ordered-passages). The marked classes agree exactly when one deck transformation matches both ends.

[Recovering the exact compact middles](InfiniteCoverage.md#recovering-the-exact-compact-middles). Continuous cuts turn a homotopy of marked paths into a motion between the original unmarked middles with the tips in their prescribed neighborhoods.

[Long path classes come from the initial finite list](InfiniteCoverage.md#long-path-classes-come-from-the-initial-finite-list). With height errors at most 1/100, every later passage of span at least six represents the marked class of an initial oriented lane.

[The class determined by two lifted ends](InfiniteCoverage.md#the-class-determined-by-two-lifted-ends). With a fixed physical projection, two low bands specify a unique marked path class.

[Moving the middle between the two caps](InfiniteCoverage.md#moving-the-middle-between-the-two-caps). A continuous motion of the unmarked middle determines a homotopy of the full path, even as its tips move in their end disks.

[Straightening a cap with unrestricted winding](InfiniteCoverage.md#straightening-a-cap-with-unrestricted-winding). A path leaving a single mark in a disk can be deformed to a radial path with both endpoints fixed.

[Keeping the two end neighborhoods separate](InfiniteCoverage.md#keeping-the-two-end-neighborhoods-separate). A compact trace can be moved off all holes while keeping each end in its own open neighborhood.

[Testing a passage at a single point](InfiniteCoverage.md#testing-a-passage-at-a-single-point). At tolerance at most one percent, every later passage of span at least six matches an original passage of span greater than two.

[Relative mass through eight returns](InfiniteCoverage.md#relative-mass-through-eight-returns). The disjoint physical rectangles at every stage retain a fixed fraction of the largest initial width times the period, up to a loss linear in the period.

[Two-sided width and height control](InfiniteCoverage.md#two-sided-width-and-height-control). The strip lift carries one turn to one turn. Both the period and the height of every point now have two-sided estimates.

[A full horizontal band in the lift](InfiniteCoverage.md#a-full-horizontal-band-in-the-lift). The matched strip map reaches every point between the two specified heights, including both boundary lines.

[The exact image of a lifted inclusion](InfiniteCoverage.md#the-exact-image-of-a-lifted-inclusion). For nested systems with the same marks, the inclusion lifts injectively onto all sheets above the original exterior.

[Uniform containment at later stages](InfiniteCoverage.md#uniform-containment-at-later-stages). For any prescribed strip height, one block accuracy puts all original holes in the corresponding later neighborhoods through eight returns.

[A period bound from the outer disk charts](InfiniteCoverage.md#a-period-bound-from-the-outer-disk-charts). Every primary disk satisfies the initial width bound depending only on the weak data, for arbitrary stage layouts.

[Quadratic width comparison along the return cycle](InfiniteCoverage.md#quadratic-width-comparison-along-the-return-cycle). Lean proves the inverse width inequality for the physical stages. At most a factor of two is lost during one full turn.

[From a periodic physical strip to a width bound](InfiniteCoverage.md#from-a-periodic-physical-strip-to-a-width-bound). A strip of height $h$ and period $p$ in the exterior approaching disk $i$ gives $hw_i\le p$, without a separate lift or winding hypothesis.

[Comparing widths by integration](InfiniteCoverage.md#comparing-widths-by-integration). A horizontal mean gives both width inequalities for an injective strip lift containing a full substrip, and detects the sign of a covering increment.

[Disjoint rectangles for the primary return disks](InfiniteCoverage.md#disjoint-rectangles-for-the-primary-return-disks). The finite block itself supplies the analytic charts, the covering and both passage estimates at each stage through eight turns.

[Closed analytic disks under degree two](InfiniteCoverage.md#closed-analytic-disks-under-degree-two). The complete quadratic pullback of a closed analytic disk containing the critical value in its interior has a chart injective past the rim.

[Starting with analytic disks alone](InfiniteCoverage.md#starting-with-analytic-disks-alone). Any finite family of at least three disjoint closed analytic disks gives the layout, the uniform passage bound and the disjoint closed rectangles.

[Reaching both physical boundaries](InfiniteCoverage.md#reaching-both-physical-boundaries). Each closed rectangle embeds, corners included. The disjointness proof uses the open image of the analytic collar on the physical side.

[Disjoint full-height rectangles](InfiniteCoverage.md#disjoint-full-height-rectangles). The two largest ranks identify a unique unordered pair even at a tie. The retained horizontal lengths are realized by disjoint embedded open rectangles.

[How much length the long passages retain](InfiniteCoverage.md#how-much-length-the-long-passages-retain). After trimming one unit from each end, the unoriented lengths sum to at least half the total period length minus $2e^\pi p$.

[Counting each interval in one period](InfiniteCoverage.md#counting-each-interval-in-one-period). Each end has a period window whose boundary avoids every open opposite interval. Both directions of each long passage occur exactly once across these windows.

[Counting all long passages](InfiniteCoverage.md#counting-all-long-passages). There are at most $16p/5$ long passages up to deck action and reversal in a layout with $p$ holes. This includes loops and needs no bound on the periods.

[A charge for every opposite interval](InfiniteCoverage.md#a-charge-for-every-opposite-interval). Each long span carries an embedded region in the core with Euclidean area in strip coordinates greater than $99/(100\pi^2)$.

[Identifying passages under the covering](InfiniteCoverage.md#identifying-passages-under-the-covering). A unique maximum and a boundary point identify both lifted ends. This allows disjoint counting on the physical surface even for returns to the same hole.

[Area of the full core](InfiniteCoverage.md#area-of-the-full-core). Lean proves the integral of the squared covering density over the unbounded core is at most $2\pi$ per hole. This is the area budget needed to count long opposite intervals.

[The flux of a removed half-cylinder](InfiniteCoverage.md#the-flux-of-a-removed-half-cylinder). The signed integral is exactly $-2\pi$ for any continuously differentiable field with the specified low and middle values.

[The signed contribution from a middle line](InfiniteCoverage.md#the-signed-contribution-from-a-middle-line). A logarithm of the strip projection’s derivative loses one turn per period. Its increment determines the signed boundary integral exactly.

[Curvature and the middle line](InfiniteCoverage.md#curvature-and-the-middle-line). The logarithmic density satisfies Liouville’s equation on the exterior. Its differential pulled back to the middle of each strip equals the negative logarithmic derivative of the strip projection’s derivative.

[The covering metric in the plane and on strips](InfiniteCoverage.md#the-covering-metric-in-the-plane-and-on-strips). Lean verifies that the density is independent of the sheet, computes the exact metric on every end strip and bounds it near infinity.

[Weak cycles through one fixed dynamical straightening](InfiniteCoverage.md#weak-cycles-through-one-fixed-dynamical-straightening). Arbitrarily weak periodic multipliers of the straightened map imply pointwise coverage for the original parameter. The transfer includes Julia set points.

[Embedded lower half-cylinders](InfiniteCoverage.md#embedded-lower-half-cylinders). A half-open period of the lower half of each normalized strip maps one-to-one onto its physical image. Different labels have disjoint images.

[Comparing two ideal intervals](InfiniteCoverage.md#comparing-two-ideal-intervals). The horizontal length of an opposite interval is unchanged by reversal and deck translation. A direct inequality decides which end has the larger ratio.

[Comparing thin collars in both coordinates](InfiniteCoverage.md#comparing-thin-collars-in-both-coordinates). The lifted collar contains an entire band in the strip chart, and the physical projection identifies exactly the integer translates there.

[A height-one strip with positive period](InfiniteCoverage.md#a-height-one-strip-with-positive-period). Each lifted collar has a conformal strip coordinate. The physical circuit translates it to the right.

[A dilation for one turn around a hole](InfiniteCoverage.md#a-dilation-for-one-turn-around-a-hole). The two endpoints normalize the lifted arc to the positive axis. The physical period becomes a positive scaling different from one.

[Disjoint closures](InfiniteCoverage.md#disjoint-closures). In the presence of a third disjoint lifted arc, two disjoint open arcs cannot share even a single endpoint. Contact would force the fourth power of a nonzero shift to be the identity.

[Endpoints in a finite chart](InfiniteCoverage.md#endpoints-in-a-finite-chart). A Cayley coordinate away from the arc gives two distinct endpoints. Fixing three points of the circle forces a deck transformation to be the identity.

[Open arcs of lifted ends](InfiniteCoverage.md#open-arcs-of-lifted-ends). Boundary overlap forces interior overlap, giving injective analytic arc parametrizations, nonzero derivatives and an exact description of changes of sheet.

[Recovering the boundary from the modulus](InfiniteCoverage.md#recovering-the-boundary-from-the-modulus). A Poisson integral of the log modulus gives analytic continuation through each point of the lower edge of the lifted collar without any boundary argument hypothesis.

[Unrolling a collar](InfiniteCoverage.md#unrolling-a-collar). A collar about an omitted disk lifts to an embedded strip. Its stabilizer acts by exactly the integral shifts and its modulus tends to one at the lower edge.

[Changing sheets on the disk](InfiniteCoverage.md#changing-sheets-on-the-disk). Two lifts on a connected open patch differ by a disk automorphism that extends analytically through the circle. The disk projection can have more complicated boundary behavior.

[A holomorphic covering of the whole exterior](InfiniteCoverage.md#a-holomorphic-covering-of-the-whole-exterior). For every connected open planar domain omitting a ball, Lean constructs a surjective holomorphic disk covering with a prescribed center and sections on simply connected patches.

[Forced groups of crossings](InfiniteCoverage.md#forced-groups-of-crossings). The base diagonal and its transfer give at least 32 disjoint groups of edges after five returns under the diagram and realization hypotheses. Every walk uses every group, with different projected labels within each group.

[Separating fibers with one cut](InfiniteCoverage.md#separating-fibers-with-one-cut). One escaping ray separates the two preimages along any walk off zero. Lean proves fixed-end uniqueness before filling and transfers the diagonal property to all depths.

[Starting from a framed diagram](InfiniteCoverage.md#starting-from-a-framed-diagram). The distance bound at five periods now uses just lift-and-join realizations and a compact diagram with explicit local conditions. Lean constructs the seed from a short segment in inverted coordinates.

[Removing the rays one at a time](InfiniteCoverage.md#removing-the-rays-one-at-a-time). Lean now derives uniqueness and doubling from a single seed strip and bypass, constructing every local deformation in an arbitrarily small neighborhood of the corresponding ray.

[A lifted strip with a detour around the mark](InfiniteCoverage.md#a-lifted-strip-with-a-detour-around-the-mark). A strip with a local detour on the seed propagates through every quadratic lift. If a detour ends on the opposite branch, Lean verifies a repair using the reflected strip and path.

[From separate slit tests to a single class](InfiniteCoverage.md#from-separate-slit-tests-to-a-single-class). A local deformation at each late ray suffices for endpoint uniqueness. Lean proves the reduction using logarithms on short endpoint intervals and a common disk chart around the remaining four sides.

[Joining lifted paths and doubling walk lengths](InfiniteCoverage.md#joining-lifted-paths-and-doubling-walk-lengths). Lean proves that late avoidance survives joins through extra inverse marks. Under an explicit uniqueness hypothesis, every walk between distinct primary marks at five full inverse periods uses at least 32 edges.

[Disjoint rays at all sufficiently late times](InfiniteCoverage.md#disjoint-rays-at-all-sufficiently-late-times). For each marked block, Lean constructs a coherent sequence of lifted rays. Every sufficiently late group of one period gives disjoint rays reaching all marks, even when the early rays have infinitely many crossings.

[One closing push for the finite exterior maps](InfiniteCoverage.md#one-closing-push-for-the-finite-exterior-maps). The marked and polynomial iterates agree on the finite test exteriors up to and including their boundaries. The proof tracks inverse marks before filling extra disks and rules out a primary return of a chord to its own class.

[Transport to the closed window](InfiniteCoverage.md#transport-to-the-closed-window). Finite primary lifetime extends to every weak frame on the window closure. The remaining geometric estimate for primitive coverage involves a single polynomial and a finite system of disks, with no parameter family in its statement.

[Finite lifetime for primary lifts](InfiniteCoverage.md#finite-lifetime-for-primary-lifts). Lean proves that for a fixed marked path at a full separated return, every sufficiently long chain of primary lifts ends in a class representable arbitrarily close to one mark. The threshold can depend on the path and return.

[A Euclidean estimate for primitive coverage](InfiniteCoverage.md#a-euclidean-estimate-for-primitive-coverage). Lean derives the coverage inequality from one physical estimate on the finite disks. The required separated return must have a uniform gap between source and target, a lower source inradius and an upper target radius at the scale of the central piece. These estimates remain open.

[Finite disks in the physical plane](InfiniteCoverage.md#finite-disks-in-the-physical-plane). Lean constructs separated return disks from an actual primitive restriction and finds eight turns with small relative change at every residue simultaneously. At a boundary frame the search depth is uniform in the period. The missing estimate is uniform room around these disks.

[A disk replacement criterion](InfiniteCoverage.md#a-disk-replacement-criterion). Lean removes both remaining path assumptions. Coverage follows from strict return disks at the parameter and a uniform finite replacement property at the boundary. Establishing these geometric estimates for primitive returns is open.

[Comparing different return disks](InfiniteCoverage.md#comparing-different-return-disks). For any two weak witnesses, a fixed survival depth puts every surviving point in the component of the overlap containing zero. Lean proves equality of the two limiting filled sets and removes the central path assumption for the uniqueness of a center.

[Constructing the parameter windows](InfiniteCoverage.md#constructing-the-parameter-windows). Lean proves openness and compactness at the boundary for normalized return disks. A uniform bound on the number of further returns before exit implies the required boundary separation.

[A finite parameter test](InfiniteCoverage.md#a-finite-parameter-test). Lean derives a center estimate from finitely many nested parameter windows, with one depth bound valid across all periods. The proof counts roots with multiplicities and identifies the exact center.

[Uniform marked regularity](CriticalValues.md). Lean proves that one open annulus just outside the unit circle contains no critical value of the multiplier of any exact cycle in the quadratic family. [The proof](MandelbrotArea/StationaryRegularity.lean) covers every period and every complex parameter. At multipliers tending to 1 it uses a displacement estimate from a single regular point, an entire product with a quadratic differential and a primitive evaluated at the marks.

[Coverage from weak repellers or attracting disks](MultiplierSheets.md). The uniform theorem gives an absolute bound on each component's diameter divided by its conformal radius. Parameters with arbitrarily weak repelling cycles have infinitely many components satisfying the coverage inequality with a fixed constant. The same conclusion holds for infinite returns with attracting disks of fixed relative size on arbitrarily small scales. [The joint proof](KurikPort/KB/InfiniteCoverage.lean) applies these criteria to the remaining satellite cases.

[A uniform multiplier gap at centers](CenterMultiplierGap.md). Lean proves an absolute lower bound above one for the modulus of every nonzero multiplier of exact period at least the critical period, at every quadratic center. The proof uses one deep inverse branch, propagation around a critical point and finite packing across scales.

[From arbitrary returns to nested restrictions](InfiniteCoverage.md#realizing-the-group-periods). Lean proves that every grouping period above one is a genuine quadratic-like return. Each tile stays connected after deleting its contacts. The [dichotomy](MandelbrotArea/SimpleDichotomy.lean) gives either infinitely many primitive levels or an infinite satellite tail with exact predecessor periods. The uniform parameter estimates for these alternatives remain open here.

[The fixed-target straightening proof](swarm/straightening/README.md#exact-sciencejournal-check) passed the local ScienceJournal judge with the original statement, full Mathlib and only standard Lean axioms. This supplies the fixed-family result needed in the finite-renormalization argument.

[Areas of finite collections](ComponentPeriods.md). An informal argument using algebraic curves and a theorem of Huber and Wüstholz excludes an algebraic multiple of π for every nonempty finite sum of component areas of periods three and above. The infinite sum is a separate question.

Start with the [research ledger](ResearchLedger.md) and the [ScienceJournal swarm](https://sciencejournal.ai/swarm/swarm:5d098294ae9478f976ea76328dfa9d8b8ae7d1a9e77c71eac8174825f386295e). The four working areas are [exceptional area](Progress.md), [dynamical packing](Surgery.md), [inverse recurrence](RimReturn.md), and [radial evaluation](RadialSum.md). The [integrated distortion implication](MandelbrotArea/DistortionCoverage.lean) is proved, with the remaining [dynamical hypothesis](MandelbrotArea/DistortionSurgery.lean) explicit.

The [swarm proof directory](swarm/README.md) contains the checker version, twelve formal goals, four proof files and replay instructions. The [root implication](swarm/proofs/AreaFromRadial.lean) requires both open statements and the [radial identity](swarm/proofs/RadialReduction.lean). Each file is checked with its own ScienceJournal context and Mathlib alone.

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

Search the [Lean theorem index](ProofIndex.md) before starting a new proof. The [odd-period correction](RadialSum.md#a-positive-correction-after-summing-all-odd-periods) is strictly positive. The [period-four correction](RadialSum.md#period-four-alone-exceeds-the-proposed-deficits) alone is more negative than either conjectured total. Both finite expressions therefore require positive net cancellation from the remaining periods. The full radial sum remains unevaluated.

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

For the new [cost and disk estimates](Distortion.md), the [standalone Lean file](standalone/Comparison.lean) checks the analytic comparison with Mathlib alone. The full project checks the dynamical application. The [swarm subgoal](https://sciencejournal.ai/swarm/goal/goal:23fef6bc5b6c1ab806c9e4946d94540d09faed721ccc002c80d90788322e698f/discussion) separates the conditional comparison from the unsolved construction of parameter maps.

The [moving target estimates](MovingTargets.md) give finite tests involving preimages of zero. The [radial formula](RadialSum.md) uses the distinct roots of two integer polynomials per index. See also the [independent swarm proofs and replay instructions](ResearchLedger.md#independent-contributions-on-sciencejournal).

## An unconditional area identity

For $f_c(z)=z^2+c$, let $M$ be the set of complex parameters $c$ for which
the orbit of zero is bounded. [The main theorem](MandelbrotArea.lean)
gives its planar Lebesgue measure, including the boundary.

$$
\operatorname{area}(M)=\pi\left(1-\sum_{n=1}^{\infty} n b_n^2\right).
$$

Each $b_n$ is an exactly computable rational. The sum in Lean starts at
zero because the weight of $b_0$ is zero. The first terms give

$$
\operatorname{area}(M)=\pi\left(1-\frac{1}{64}-\frac{1}{8}
-\frac{675}{16384}-0-\cdots\right).
$$

**Scope.** The equality holds for the infinite series. Every finite
truncation strictly overestimates the area. The proof gives neither a
finite closed form nor a rule for how many terms certify a requested
number of digits. The latter is the [computability question](https://mathoverflow.net/questions/249617/is-the-area-of-the-mandelbrot-provably-computable).

The [closed-form investigation](Research.md) gives two further Lean proofs.
One rules out linear differential equations with polynomial coefficients
for the area generating function. The other rules out linear recurrences
with polynomial coefficients in $k$ and $2^k$ for the rational factors at
cutoffs $2^k$. The value of the infinite sum could still simplify.

The [direct investigation of $F(1)$](AtOne.md) approaches the endpoint
through attracting cycles. It separates periods one through three,
proves convergence of the sum over all later periods, and retains the
area of parameters with no attracting cycle. The final
[criterion](MandelbrotArea/Remainder.lean) gives an equivalent target
for proving a proposed exact value.

The [exceptional set and attracting area](Progress.md) investigation proves
an exact separation into boundary and interior contributions. It gives
a quantitative restriction on almost every possible exceptional parameter,
a rational counting formula for the total attracting area, and an endpoint
cancellation for the repeated period tests. The zero-area assertion and
the finite closed form remain open in this development.

The [grid gap and Lambert limit](Directions.md) investigation proves that
centers accumulate on the entire boundary and gives a sufficient condition
for the gap to vanish in terms of the areas of neighborhoods of components.
It also proves that the Lambert combination has a natural boundary, recovers
the endpoint from its radial limits, and determines exactly when its left
slope is finite. The coverage condition and the value of the endpoint
remain unresolved.

The [center coverage and radial sum investigation](Towers.md) proves
that inverse multiplier maps parametrize the full attracting components.
This gives a coverage test with no assigned depths, a proof of zero area
for parameters satisfying the test, and a convergent formula for the
radial sum using arithmetic at the centers. The [infinite-return proof](KurikPort/KB/InfiniteCoverage.lean)
now supplies the test. A finite evaluation remains open.

The [Lauricella formulas](Lauricella.md) give finite expressions in
absolutely convergent hypergeometric values at algebraic arguments for
each attracting component, each period, and every positive-index
Fourier moment of the radial limits. The unweighted sum still requires
summing the expressions over all periods.

The [quartic Horn representation](QuarticHorn.md) expresses the unweighted
sum by one absolutely convergent multivariate special value in the broad
rational-quotient sense. It also proves the associated differential
equation and continuity at the evaluation point. The polynomial encodes
a counting program in many variables. The ordinary closed form is open.

The [local coverage theorem](Boundary.md) proves coverage on
positive-dimensional families of primitively infinitely renormalizable
parameters in every open disk meeting the boundary. It also proves
coverage on a dense $G_\delta$ relative to the renormalizable boundary
locus. The assertion for all such parameters remains open.

The [direct zeta formulas](Direct.md) give one absolutely convergent
polynomial zeta value for each of the radial sum up to sign, the
attracting area, $F(1)$ and the area of the complement in the working
box. The [block construction](Ordinary.md) explains the summation.
Evaluating these special values in familiar constants remains open.

## Further results on coverage and the radial sum

* [Unbounded return periods](HighPeriods.md) force a cofinal nested
  sequence of quadratic-like restrictions and recurrence at zero.
  [Packing](Packing.md) proves there are arbitrarily close critical
  returns with uniformly bounded derivative after one more step.
  [Visits](Visits.md) compares these derivatives at nearby times.
* [Cubic bound](Cubic.md) proves $|(f_c^n)'(c)|\ge(n+1)^{-3}$ until
  an attracting period is reached. It recovers the unweighted sum
  as a limit of areas of sublevel sets of single polynomials.
  [Groups of centers](Isolation.md) gives a finite test at derivative
  records. Any failure of coverage requires a diverging ratio of
  multiplicities at every sufficiently late record.
* [Two earlier visits](TwoVisits.md) improves the exponent 3 to
  $\log_2(27/4)$ over the complex plane and $28/13$ on the real
  line. It gives a rational sublevel threshold and strengthens the
  sufficient coverage estimate involving escaping area.
* [Backward orbits](Backward.md) proves a uniform lower bound on
  derivatives at every preimage of zero, a polynomial bound for first
  entries, and a counterexample to a unit lower bound on a subset of
  the infinitely renormalizable locus of Hausdorff dimension at least $1/57$.
* [Moving preimages](Ramified.md) locates the first obstruction in the
  parameter plane and bounds its score for controlled backward orbits
  of depth at most twice its period plus any fixed integer, provided a
  relative disk omits shorter centers. It proves an alternative at
  every infinitely renormalizable parameter.
* [Separation](Separation.md) gives a fourth-power sufficient condition
  for coverage. [Transfer estimates](TransferEstimate.md) quantify
  the effect of cancellation on finite critical and precritical orbits.
* [Reciprocal coefficients](Reciprocal.md) give period-independent
  bounds on two signed sums along an orbit and a sharper fourth-power
  test at real levels. [Weighted gaps](WeightedGaps.md) reduces the real
  pairwise comparisons to a single list of weighted distances to zero.
* [Real radical coefficients](Radicals.md) gives an integer test
  for the score of a real return and proves the required comparison
  for a number of orders growing at least linearly with the period.
  The remaining orders are open.
* [Transport through the inverse disks](Transport.md) keeps signed
  partial sums in the parameter error and proves coverage under a
  weaker depth condition.
* [Escaping area](EscapeMass.md) proves coverage if the critical
  returns at unbounded periods $q$ with bounded spatial derivative
  satisfy $(4\lceil\log_2 q\rceil+1)^8 q^{12}|f_c^q(0)|\le C B^5$,
  where $C$ is any fixed constant and $B$ is the least earlier
  positive-time distance to zero. A [visit count](MandelbrotArea/PushRingGap.lean)
  allows $C$ to grow. Results at real renormalization levels remove the derivative hypothesis.
* [Continuation of one branch](Marked.md) gives a spacing theorem
  for centers, a weaker [path criterion](Paths.md) for coverage and
  [area limits](ScaledArea.md) for components at fixed multiples of a period.
* [All periods at once](Perturbation.md) gives an absolute error bound
  summed over the entire unit circle. It permits taking the limit after
  summation and proves convergence in area of the scaled attracting loci.
  [Moving the components](Motion.md) matches each individual component
  and transports a sufficient condition for coverage to boundary points.
  [Critical orbit motion](OrbitMotion.md) gives a conjugacy on the closed
  orbit and transports a class of primitive renormalization towers.
  It also characterizes this class by a condition on conformal radii.
* [Residues](Residues.md) expresses the unweighted sum through traces
  of reciprocal derivatives. [Periodic traces](Periodic.md) separates
  exact periods, proves concentration on multiples of return periods
  and finds a natural boundary for the inverse derivative series.
  [Recovery](Recovery.md) reconstructs both area series from the same
  tables of residues.
* [Sharp upper bounds](Sharp.md) gives the unweighted sum up to sign
  as the supremum of an explicit entire function in one real variable
  with at most two nested sines. A [stronger formula](Single.md) uses
  only sines of polynomials. Its function satisfies a linear differential
  equation with polynomial coefficients. The supremum remains unevaluated.
* [Quartic sums](Quartic.md) and [quadrature](Quadrature.md) give other
  exact representations. They still require a special value or a
  definite integral. A finite evaluation and the uniform coverage
  inequality remain unresolved.

## Reproduce the proof

With [Elan](https://github.com/leanprover/elan) installed, run these commands
in this directory. The toolchain and dependency revisions are pinned.

```sh
lake exe cache get
lake --wfail build
lake env lean Check.lean
lake env lean Audit.lean
lake env leanchecker --verbose MandelbrotArea
```

[Check.lean](Check.lean) prints the statements and axiom dependencies
of selected theorems across the research program. It checks the first eight coefficients, their partial
sum and three rational cell tests by kernel reduction. It also prints
twelve coefficients and eight denominator exponents.
The expected axioms are
`propext`, `Classical.choice` and `Quot.sound`. [Audit.lean](Audit.lean) checks every project declaration against this list and prints axiom dependencies of the public theorems. The last command replays all compiled project modules through the Lean kernel.

The optional `python3 search.py` command runs four finite searches using
the Python standard library (3.10 or newer). The Lean proofs are independent
of these searches.
For the separate numerical experiments at $x=1$, see
[AtOne.md](AtOne.md#numerical-work-outside-lean).

## Proof

1. `M_eq_multibrot` proves that the bounded orbit definition used by the
   [linked study](https://sciencejournal.ai/studies/sha256:273f8c3d75de1377c17f8861b884972d8e223531df0288abebaa305ea2cb245e)
   agrees with the degree-two set in Geoffrey Irving's [Ray](https://github.com/girving/ray).
   The study sums contributions from selected attracting components.
   This proof works from the full exterior, so it needs no assumption
   about the area of the boundary or how much of the interior those
   components cover.
2. Ray proves [Grönwall's area formula for this set](https://github.com/girving/ray/blob/75d38a904591d9ae222c5ee99952815ef07b60d9/Ray/Multibrot/Tail.lean#L221-L226).
   Its $b_n$ are Laurent coefficients of the normalized conformal map
   $\psi(w)=w+\sum_{n\ge 0} b_n w^{-n}$ from $|w|>1$ onto the complement
   of $M$. For background see [Ewing and Schober](https://doi.org/10.1007/BF01385497)
   and [Bittner et al.](https://arxiv.org/abs/1410.1212).
3. [Taylor.lean](MandelbrotArea/Taylor.lean) and
   [Recurrence.lean](MandelbrotArea/Recurrence.lean) extract coefficients
   from [Ray's functional equations](https://github.com/girving/ray/blob/75d38a904591d9ae222c5ee99952815ef07b60d9/Ray/Multibrot/RayEqn.lean).
   Write $C_0(z)=z\psi(1/z)$, extended at zero, and $s_j=2^{j+1}-1$.
   Ray gives $C_{j+1}=C_j^2+z^{s_j}C_0$ and $C_j=1+O(z^{2^j})$.
   With $a_{j,m}=[z^m]C_j$, we have $a_{j,0}=1$ and $a_{j,m}=0$
   for $0<m<2^j$. Take negative subscripts in the second index to mean
   zero. For $m>0$ the two endpoints of the square contribute $2a_{j,m}$,
   giving

$$
a_{j,m}=\frac{a_{j+1,m}
-\sum_{i=1}^{m-1} a_{j,i}a_{j,m-i}
-a_{0,m-s_j}}{2},
\qquad b_n=a_{0,n+1}.
$$

4. [Coefficients.lean](MandelbrotArea/Coefficients.lean) computes degrees
   $m$ in increasing order. At fixed $m$ it starts with zero above
   $\lfloor\log_2 m\rfloor$ and works down to level $0$. Thus every
   input on the right is known. `b_correct` proves that the resulting
   rational is Ray's analytic coefficient at every index.
5. `area_hasSum` proves convergence. `area_exact` and `volume_exact`
   give the equality for real and extended-real Lebesgue measure.
   For the executable rational `factor N`, which uses $0\le n<N$,
   `factor_limit` proves convergence after multiplication by π. `factor_strict`
   uses Ray's positive tail estimate to rule out equality at every
   finite cutoff.
