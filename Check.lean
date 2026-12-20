module

import MandelbrotArea
import MandelbrotArea.Obstruction
import MandelbrotArea.Dyadic
import MandelbrotArea.Remainder
import MandelbrotArea.Targets
import MandelbrotArea.Link
import MandelbrotArea.Synthesis
import MandelbrotArea.DistortionSurgery
import MandelbrotArea.DistortionRim
import MandelbrotArea.SurgeryFractional
import MandelbrotArea.RimReturnCoverage
import MandelbrotArea.RadialSumRemote
import MandelbrotArea.SurgeryRootFloorWideSpeed
import MandelbrotArea.SurgeryRootFloorWideProducts
import MandelbrotArea.SurgeryRootFloorWideSeparation
import MandelbrotArea.SurgeryRootFloorClosestDrop
import MandelbrotArea.SurgeryRootFloorIsolatedDrop
import MandelbrotArea.SurgeryRootFloorDropDisk
import MandelbrotArea.SurgeryRootFloorDropReturn
import MandelbrotArea.SurgeryRootFloorDropObstruction
import MandelbrotArea.RadialSumWeightedBandRefinement
import MandelbrotArea.SurgeryRootFloorCubicChain
import MandelbrotArea.SurgeryRootFloorRecordDisk
import MandelbrotArea.SurgeryRootFloorRecordDrop
import MandelbrotArea.SurgeryRootFloorRecordSlope
import MandelbrotArea.SurgeryRootFloorRecordComponent
import MandelbrotArea.SurgeryRootFloorSublevelBound
import MandelbrotArea.SurgeryRootFloorMovingDisk
import MandelbrotArea.SurgeryRootFloorDiskSpeed
import MandelbrotArea.SurgeryRootFloorLogarithmicGain
import MandelbrotArea.SurgeryRootFloorDropTransfer
import MandelbrotArea.SurgeryRootFloorDropCoverage
import MandelbrotArea.SurgeryRootFloorShortenMass
import MandelbrotArea.SurgeryRootFloorSecondMass
import MandelbrotArea.SurgeryRootFloorEitherMass
import MandelbrotArea.SurgeryRootFloorMovingSum
import MandelbrotArea.SurgeryRootFloorSublevelZero
import MandelbrotArea.SurgeryRootFloorSpatialSum
import MandelbrotArea.SurgeryRootFloorMovingError
import MandelbrotArea.SurgeryRootFloorInverseScale
import MandelbrotArea.SurgeryRootFloorFindCenter
import MandelbrotArea.SurgeryRootFloorClearGain
import MandelbrotArea.SurgeryRootFloorEarlierRoot
import MandelbrotArea.SurgeryRootFloorSpatialCoverage
import MandelbrotArea.SurgeryRootFloorEntryMass
import MandelbrotArea.SurgeryRootFloorEntryPrice
import MandelbrotArea.SurgeryRootFloorScaledDerivative
import MandelbrotArea.SurgeryRootFloorShiftedRatio
import MandelbrotArea.SurgeryRootFloorMatchedRatios
import MandelbrotArea.SurgeryRootFloorTailError
import MandelbrotArea.SurgeryRootFloorMatchedMass
import MandelbrotArea.SurgeryRootFloorTransported
import MandelbrotArea.SurgeryRootFloorBeforePeak
import MandelbrotArea.SurgeryRootFloorLocalWindow
import MandelbrotArea.SurgeryRootFloorMassWindow
import MandelbrotArea.SurgeryRootFloorResume
import MandelbrotArea.SurgeryRootFloorFinalLinear
import MandelbrotArea.SurgeryRootFloorLateLift
import MandelbrotArea.SurgeryRootFloorLatePeak
import MandelbrotArea.SurgeryRootFloorFirstNear
import MandelbrotArea.SurgeryRootFloorLocalized
import MandelbrotArea.SurgeryRootFloorAnnularTotal
import MandelbrotArea.SurgeryRootFloorSeparateLift
import MandelbrotArea.SurgeryRootFloorClusterGap
import MandelbrotArea.SurgeryRootFloorBranchWindow
import MandelbrotArea.SurgeryRootFloorGapCost
import MandelbrotArea.SurgeryRootFloorDelayMass
import MandelbrotArea.SurgeryRootFloorAfterClear
import MandelbrotArea.SurgeryRootFloorFirstEntry
import MandelbrotArea.SurgeryRootFloorMarkedPeak
import MandelbrotArea.SurgeryRootFloorSmall
import MandelbrotArea.SurgeryRootFloorPeak
import MandelbrotArea.SurgeryRootFloorSlow
import MandelbrotArea.SurgeryRootFloorShortStep
import MandelbrotArea.SurgeryRootFloorDerivativeLift
import MandelbrotArea.SurgeryRootFloorPolydisk
import MandelbrotArea.SurgeryRootFloorBend
import MandelbrotArea.SurgeryRootFloorChain
import MandelbrotArea.SurgeryRootFloorSwing
import MandelbrotArea.SurgeryRootFloorFamily
import MandelbrotArea.SurgeryRootFloorBendDisk
import MandelbrotArea.SurgeryRootFloorSignedChange
import MandelbrotArea.SurgeryRootFloorPhaseChange
import MandelbrotArea.SurgeryRootFloorSample
import MandelbrotArea.SurgeryRootFloorOccupation
import MandelbrotArea.SurgeryRootFloorMoment
import MandelbrotArea.SurgeryRootFloorBelow
import MandelbrotArea.SurgeryRootFloorCoverage
import MandelbrotArea.SurgeryRootFloorParameterFloor
import MandelbrotArea.SurgeryRootFloorUpperValue
import MandelbrotArea.SurgeryRootFloorShieldDisk
import MandelbrotArea.SurgeryRootFloorPairedSquare
import MandelbrotArea.SurgeryRootFloorPairedDerivatives
import MandelbrotArea.SurgeryRootFloorPairedSums
import MandelbrotArea.SurgeryRootFloorSeparation
import MandelbrotArea.SurgeryRootFloorLongSample
import MandelbrotArea.SurgeryRootFloorLastVisit
import MandelbrotArea.SurgeryRootFloorShare
import MandelbrotArea.SurgeryRootFloorUniqueTail
import MandelbrotArea.SurgeryRootFloorPostcritical
import MandelbrotArea.SurgeryRootFloorBackward
import MandelbrotArea.SurgeryRootFloorDescent
import MandelbrotArea.SurgeryRootFloorEndpoint
import MandelbrotArea.SurgeryRootFloorPrices
import MandelbrotArea.SurgeryRootFloorCompare
import MandelbrotArea.SurgeryRootFloorPolynomial
import MandelbrotArea.SurgeryRootFloorAnnularLift
import MandelbrotArea.SurgeryRootFloorAnnularStep
import MandelbrotArea.SurgeryRootFloorSpeedGap
import MandelbrotArea.SurgeryRootFloorFirstLarge
import MandelbrotArea.SurgeryRootFloorMass
import MandelbrotArea.SurgeryRootFloorUniformTotal
import MandelbrotArea.SurgeryRootFloorCircle
import MandelbrotArea.SurgeryRootFloorSimultaneous
import MandelbrotArea.SurgeryRootFloorActual
import MandelbrotArea.SurgeryRootFloorDirection
import MandelbrotArea.SurgeryRootFloorRetain
import MandelbrotArea.SurgeryRootFloorVariation
import MandelbrotArea.SurgeryRootFloorTwoBounds
import MandelbrotArea.SurgeryRootFloorLinearStep
import MandelbrotArea.SurgeryRootFloorAccumulated
import MandelbrotArea.SurgeryRootFloorCancellation
import MandelbrotArea.SurgeryRootFloorLogarithm
import MandelbrotArea.RadialSumWeightedBandExpanded
import MandelbrotArea.RimReturnPlaneSeparatorWanderingCoverage
import MandelbrotArea.RimReturnPlaneSeparatorSparseCoverage
import MandelbrotArea.RadialSumWeightedBandNearby
import MandelbrotArea.RimReturnPlaneSeparatorStable
import MandelbrotArea.RimReturnPlaneSeparatorListDrop
import MandelbrotArea.RimReturnPlaneSeparatorWindowCoverage
import MandelbrotArea.RadialSumInventoryExtended
import MandelbrotArea.RadialSumWeightedBandExtended
import MandelbrotArea.RimReturnPlaneSeparatorQuietCoverage
import MandelbrotArea.RadialSumInventory
import MandelbrotArea.RadialSumWeightedBandInventory
import MandelbrotArea.RimReturnPlaneSeparatorScaleSparse
import MandelbrotArea.RimReturnPlaneSeparatorBoth
import MandelbrotArea.RimReturnPlaneSeparatorModulus
import MandelbrotArea.RimReturnPlaneSeparatorRate
import MandelbrotArea.RimReturnPlaneSeparatorCoverage
import MandelbrotArea.RadialSumWeightedBandDescendants
import MandelbrotArea.RimReturnPlaneMotionRateGap
import MandelbrotArea.RimReturnPlaneMotionNeutralSlope
import MandelbrotArea.RimReturnPlaneMotionUniversal
import MandelbrotArea.RadialSumWeightedBandTest
import MandelbrotArea.RimReturnPlaneMotionVelocity
import MandelbrotArea.RimReturnPlaneMotionNormal
import MandelbrotArea.RimReturnPlaneMotionMoving
import MandelbrotArea.RimReturnPlaneOrderedEverywhere
import MandelbrotArea.RimReturnPlaneOrderedPositions
import MandelbrotArea.RimReturnPlaneOrderedCritical
import MandelbrotArea.RimReturnPlaneOrderedCoverage
import MandelbrotArea.PassageTest
import MandelbrotArea.RimReturnPlaneContinuationDensity
import MandelbrotArea.RimReturnPlaneSurvivorDichotomy
import MandelbrotArea.RimReturnPlaneDeliveryCoverage
import MandelbrotArea.RimReturnPlanePolarCoverage
import MandelbrotArea.RimReturnPlaneReachCoverage
import MandelbrotArea.RadialSumWeightedZeroCandidates
import MandelbrotArea.RimReturnPlaneDuoInterior
import MandelbrotArea.RadialSumWeightedBandVerified
import MandelbrotArea.RimReturnPlaneDuoDomain
import MandelbrotArea.RimReturnPlaneFlightLoose
import MandelbrotArea.RimReturnPlaneDuoImpossible
import MandelbrotArea.RimReturnPlaneDuoPattern
import MandelbrotArea.RimReturnPlaneFlightPassage
import MandelbrotArea.RadialSumWeightedUnique
import MandelbrotArea.RimReturnPlaneFlightDimension
import MandelbrotArea.RimReturnPlaneExchangeCoverage
import MandelbrotArea.RimReturnPlaneTaylorCoverage
import MandelbrotArea.RimReturnPlaneBranchFinite
import MandelbrotArea.RimReturnPlanePunctureFinite
import MandelbrotArea.RadialSumCandidateTableRemainder
import MandelbrotArea.RimReturnPlaneFinite
import MandelbrotArea.QuadHighPower
import MandelbrotArea.RadialSumCandidateGridAdaptivePropagation
import MandelbrotArea.RadialSumCandidateOddGlobal
import MandelbrotArea.RadialSumCandidateOrbitQuadratic
import MandelbrotArea.RadialSumCandidateOrbitSign
import MandelbrotArea.RadialSumCutWholeJacobian
import MandelbrotArea.RimReturnChartWeight
import MandelbrotArea.RimReturnExteriorFrequency
import MandelbrotArea.RimReturnGapNearRegular
import MandelbrotArea.RimReturnTimingCoverage
import MandelbrotArea.SurgeryFlightResponseDual
import MandelbrotArea.RadialSumCutArcContact
import MandelbrotArea.QuadMomentSubpower
import MandelbrotArea.QuadFlightSample
import MandelbrotArea.SurgeryGainLagReturn
import MandelbrotArea.SurgeryGainLagFall
import MandelbrotArea.SurgeryRootFloorRecord
import MandelbrotArea.SurgeryVariableDiskCrowd
import MandelbrotArea.RimReturnGapNearTest
import MandelbrotArea.RadialSumCuspFinitePart
import MandelbrotArea.RadialSumCutCore
import MandelbrotArea.PrincipalNestCascade
import MandelbrotArea.RimReturnGapPowerDiaCrowd
import MandelbrotArea.RimReturnGapPowerDiaTest
import MandelbrotArea.QuadWindowSource
import MandelbrotArea.SurgeryLastDiskCoverage
import MandelbrotArea.RimReturnGapPowerDiaEncounter
import MandelbrotArea.RimReturnGapPowerDiaFork
import MandelbrotArea.RadialSumCuspRadical
import MandelbrotArea.RadialSumCuspSeries
import MandelbrotArea.RadialSumCuspBlowup
import MandelbrotArea.PrincipalNestHolomorphicWinding
import MandelbrotArea.QuadRatioControl
import MandelbrotArea.SurgeryInitialTubeGain
import MandelbrotArea.SurgeryEarlySplitFar
import MandelbrotArea.SurgeryEarlySplitMatched
import MandelbrotArea.RimReturnGapPowerArcWide
import MandelbrotArea.RimReturnGapPowerContactWide
import MandelbrotArea.RadialSumSaddleTransform
import MandelbrotArea.RadialSumCompareAverage
import MandelbrotArea.RadialSumEndFinite
import MandelbrotArea.QuadBandBoundary
import MandelbrotArea.PrincipalNestWinding
import MandelbrotArea.RimReturnGapSweepFinite
import MandelbrotArea.RimReturnGapPowerMatched
import MandelbrotArea.RimReturnGapPowerFlatEarly
import MandelbrotArea.SurgeryProductFlatScaled
import MandelbrotArea.SurgeryWideFlatScaled
import MandelbrotArea.RadialSumBandExponential
import MandelbrotArea.RadialSumDiskMinimum
import MandelbrotArea.RadialSumHyperLimit
import MandelbrotArea.RadialSumInnerLimit
import MandelbrotArea.LocalCubicLapTwice
import MandelbrotArea.SurgeryProductLeapAlternative
import MandelbrotArea.RimReturnGapSweepHole
import MandelbrotArea.RimReturnGapSweepSingle
import MandelbrotArea.RadialSumForwardLimit
import MandelbrotArea.RadialSumJumpSignal
import MandelbrotArea.RimReturnGapFactorUniform
import MandelbrotArea.LocalCubicRateCoverage
import MandelbrotArea.SurgeryProductPathGains
import MandelbrotArea.SurgeryHalfProductGain
import MandelbrotArea.SurgeryProductCopyAlternative
import MandelbrotArea.RimReturnGapExtendSupply
import MandelbrotArea.RimReturnGapRigidLimit
import MandelbrotArea.RadialSumDeformCauchy
import MandelbrotArea.RadialSumForwardSharp
import MandelbrotArea.PrincipalNestInjectivity
import MandelbrotArea.LocalCubicTargetCoverage
import MandelbrotArea.RimReturnGapTimeSupply
import MandelbrotArea.RadialSumDeformBand
import MandelbrotArea.PrincipalNestLift
import MandelbrotArea.RadialSumDeformNull
import MandelbrotArea.SurgeryWholeProductCritical
import MandelbrotArea.SurgeryMovingProductGain
import MandelbrotArea.LocalCubicAbundance
import MandelbrotArea.RescaleSuffixTubeWindow
import MandelbrotArea.RimReturnGapMomentWindow
import MandelbrotArea.SurgeryPrefixPackingCoverage
import MandelbrotArea.RadialSumRotationLaurent
import MandelbrotArea.ModulusShrinkage
import MandelbrotArea.BranchedModulus
import MandelbrotArea.Parapuzzle
import MandelbrotArea.SurgeryShiftBridgeCore
import MandelbrotArea.SurgeryShiftBridgeRoom
import MandelbrotArea.RescaleRetreatFamilies
import MandelbrotArea.RimReturnGapChronologyGains
import MandelbrotArea.RimReturnGapDebitSum
import MandelbrotArea.SurgeryBlocksBounded
import MandelbrotArea.SurgeryWindowsCoverage
import MandelbrotArea.SurgeryTwiceCoverage
import MandelbrotArea.RadialSumChebyshevEndpoint
import MandelbrotArea.RadialSumRotationGroup
import MandelbrotArea.RescaleClusterTest
import MandelbrotArea.RimReturnGapFoldTail
import MandelbrotArea.SurgeryOneBranchInjection
import MandelbrotArea.SurgerySingleDeepPairCoverage
import MandelbrotArea.RadialSumProductMoments
import MandelbrotArea.RescaleBarrierContact
import MandelbrotArea.RimReturnGapHullTest
import MandelbrotArea.SurgeryFiniteSheetCrowd
import MandelbrotArea.RadialSumLogCommonPairEnergy
import MandelbrotArea.RescaleMotionRigidity
import MandelbrotArea.SurgeryPressureMultiples
import MandelbrotArea.RimReturnGapRingPassage
import MandelbrotArea.RadialSumRealPoleSummed
import MandelbrotArea.RadialSumProjectFinite
import MandelbrotArea.RescaleRootTime
import MandelbrotArea.RimReturnGapCoupledPeriod
import MandelbrotArea.SurgeryRayProductCoverage
import MandelbrotArea.RadialSumLogLaurentQuotient
import MandelbrotArea.RadialSumLogInvertedParametric
import MandelbrotArea.RadialSumProjectRows
import MandelbrotArea.RadialSumSplitEnergy
import MandelbrotArea.SurgeryParabolaCoverage
import MandelbrotArea.RescaleLongWindow
import MandelbrotArea.RescaleWeightedWindow
import MandelbrotArea.RescaleAbsoluteVisits
import MandelbrotArea.RescaleGuidedBlock
import MandelbrotArea.RimReturnGapNested
import MandelbrotArea.RimReturnGapLocalCoverage
import MandelbrotArea.SurgeryAngularObstruction
import MandelbrotArea.SurgeryEnergyMode
import MandelbrotArea.SurgeryEdgeContact
import MandelbrotArea.SurgeryCompanionAlternative
import MandelbrotArea.RadialSumLogPostParametric
import MandelbrotArea.RadialSumLogPotentialTipProduct
import MandelbrotArea.RadialSumSplitPowers
import MandelbrotArea.RescaleRecordWindow
import MandelbrotArea.RimReturnGapControl
import MandelbrotArea.SurgeryLayerObstruction
import MandelbrotArea.RadialSumLogCubicValue
import MandelbrotArea.RescaleRestore
import MandelbrotArea.RimReturnGapPairs
import MandelbrotArea.SurgeryShieldPeriod
import MandelbrotArea.RadialSumLogGapChannel
import MandelbrotArea.RadialSumLogVarianceLinear
import MandelbrotArea.RescaleHalfMany
import MandelbrotArea.RescaleQuiet
import MandelbrotArea.RimReturnGapSelf
import MandelbrotArea.SurgeryFlowPeriod
import MandelbrotArea.SurgeryCaptureTail
import MandelbrotArea.RadialSumLogPsi
import MandelbrotArea.RescaleCritical
import MandelbrotArea.RescaleSplit
import MandelbrotArea.RescaleSparse
import MandelbrotArea.RimReturnGapReturn
import MandelbrotArea.SurgeryHorizonCoverage
import MandelbrotArea.RadialSumPairHypergeometric
import MandelbrotArea.RadialSumPairComplete
import MandelbrotArea.RadialSumPairCritical
import MandelbrotArea.RescaleRatio
import MandelbrotArea.RimReturnBarrier
import MandelbrotArea.RimReturnBoundary
import MandelbrotArea.SurgeryApproachDichotomy
import MandelbrotArea.SurgeryApproachArea
import MandelbrotArea.SurgeryCrowdWindow
import MandelbrotArea.RadialSumPairMethod
import MandelbrotArea.RadialSumPairPolynomial
import MandelbrotArea.RadialSumTipVariance
import MandelbrotArea.RayMotion
import MandelbrotArea.PrincipalNest
import MandelbrotArea.RescaleProduct
import MandelbrotArea.RimReturnCrosses
import MandelbrotArea.RimReturnOverlap
import MandelbrotArea.SurgeryBarrierCoverage
import MandelbrotArea.SurgeryCircuitAway
import MandelbrotArea.SurgeryCircuitMultiplier
import MandelbrotArea.RadialSumLags
import MandelbrotArea.RadialSumTipTrace
import MandelbrotArea.HolomorphicMotion
import MandelbrotArea.Quasiconformal
import MandelbrotArea.YoccozPuzzle
import MandelbrotArea.FatouCore
import MandelbrotArea.RadialSumMoments
import MandelbrotArea.DistortionWhole
import MandelbrotArea.FatouUniform
import MandelbrotArea.RimReturnEarly
import MandelbrotArea.RimReturnStop
import MandelbrotArea.RadialSumCorrected
import MandelbrotArea.SurgeryPassages
import MandelbrotArea.DistortionGain
import MandelbrotArea.SurgeryPolynomial
import MandelbrotArea.RimReturnProduct
import MandelbrotArea.RimReturnStripPhase
import MandelbrotArea.RadialSumControl
import MandelbrotArea.RadialSumDiscount
meta import MandelbrotArea.Coefficients
meta import MandelbrotArea.Arithmetic

open MandelbrotArea

/- Verified comparisons, return data and remaining hypotheses. -/
#check Periods.Distortion.Regular.area
#check Periods.Distortion.Payment.threshold
#check Periods.Distortion.Payment.area_threshold
#check Periods.Distortion.logarithmic
#check Periods.Distortion.decay
#check Periods.Distortion.decay_radius
#check Periods.Distortion.small_cost
#check Periods.Distortion.critical_rim
#check Periods.Distortion.charged_coverage
#check Periods.Distortion.gap
#check Periods.Surgery.available
#check Periods.Surgery.allowances
#check Periods.Surgery.fractional
#check Periods.Ramified.Landing.FullPull.failure_cases
#check Periods.Ramified.Landing.FullPull.coverage_of_level_gap
#check Periods.RadialSum.prime
#check Periods.RadialSum.sample_cancellation
#check Periods.RadialSum.unweighted_roots
#check Periods.RadialSum.algebraic
#check Periods.Surgery.RootFloor.wide_speed
#check Periods.Surgery.RootFloor.wide_products
#check Periods.Surgery.RootFloor.wide_failure
#check Periods.Surgery.RootFloor.wide_separation
#check Periods.Surgery.RootFloor.closest_drop
#check Periods.Surgery.RootFloor.root_input
#check Periods.Surgery.RootFloor.isolated_drop
#check Periods.Surgery.RootFloor.drop_disk
#check Periods.Surgery.RootFloor.drop_return
#check Periods.Surgery.RootFloor.power_drop
#check Periods.Surgery.RootFloor.drop_obstruction
#check Periods.RadialSum.Weighted.Band.refinement_test
#check Periods.RadialSum.Weighted.Band.refinement_candidates
#check Periods.Surgery.RootFloor.cubic_chain
#check Periods.Surgery.RootFloor.record_disk
#check Periods.Surgery.RootFloor.record_drop
#check Periods.Surgery.RootFloor.record_slope
#check Periods.Surgery.RootFloor.record_component
#check Periods.Surgery.RootFloor.record_coverage
#check Periods.Surgery.RootFloor.low_drop_coverage
#check Periods.Surgery.RootFloor.sublevel_bound
#check Periods.Surgery.RootFloor.moving_disk
#check Periods.Surgery.RootFloor.disk_speed
#check Periods.Surgery.RootFloor.disk_inside
#check Periods.Surgery.RootFloor.slope_combine
#check Periods.Surgery.RootFloor.logarithmic_gain
#check Periods.Surgery.RootFloor.drop_transfer
#check Periods.Surgery.RootFloor.drop_coverage
#check Periods.Surgery.RootFloor.drop_limit
#check Periods.Surgery.RootFloor.shorten_mass
#check Periods.Surgery.RootFloor.second_mass
#check Periods.Surgery.RootFloor.either_mass
#check Periods.Surgery.RootFloor.first_mass
#check Periods.Surgery.RootFloor.moving_sum
#check Periods.Surgery.RootFloor.sublevel_zero
#check Periods.Surgery.RootFloor.spatial_sum
#check Periods.Surgery.RootFloor.moving_error
#check Periods.Surgery.RootFloor.inverse_scale
#check Periods.Surgery.RootFloor.find_center
#check Periods.Surgery.RootFloor.center_gain
#check Periods.Surgery.RootFloor.clear_gain
#check Periods.Surgery.RootFloor.earlier_root
#check Periods.Surgery.RootFloor.spatial_coverage
#check Periods.Surgery.RootFloor.spatial_limit
#check Periods.Surgery.RootFloor.entry_mass
#check Periods.Surgery.RootFloor.entry_price
#check Periods.Surgery.RootFloor.entry_count
#check Periods.Surgery.RootFloor.scaled_deriv
#check Periods.Surgery.RootFloor.quotient_error
#check Periods.Surgery.RootFloor.ratio_shift
#check Periods.Surgery.RootFloor.shifted_ratio
#check Periods.Surgery.RootFloor.matched_ratios
#check Periods.Surgery.RootFloor.tail_sum
#check Periods.Surgery.RootFloor.tail_norm
#check Periods.Surgery.RootFloor.tail_error
#check Periods.Surgery.RootFloor.matched_mass
#check Periods.Surgery.RootFloor.transported
#check Periods.Surgery.RootFloor.before_mass
#check Periods.Surgery.RootFloor.before_peak
#check Periods.Surgery.RootFloor.local_window
#check Periods.Surgery.RootFloor.mass_window
#check Periods.Surgery.RootFloor.peak_window
#check Periods.Surgery.RootFloor.resume
#check Periods.Surgery.RootFloor.final_linear
#check Periods.Surgery.RootFloor.late_reciprocal
#check Periods.Surgery.RootFloor.late_lift
#check Periods.Surgery.RootFloor.late_budget
#check Periods.Surgery.RootFloor.late_peak
#check Periods.Surgery.RootFloor.first_near
#check Periods.Surgery.RootFloor.localized
#check Periods.Surgery.RootFloor.annular_total
#check Periods.Surgery.RootFloor.separate_lift
#check Periods.Surgery.RootFloor.cluster_gap
#check Periods.Surgery.RootFloor.weights_parts
#check Periods.Surgery.RootFloor.branch_window
#check Periods.Surgery.RootFloor.gap_cost
#check Periods.Surgery.RootFloor.delay_mass
#check Periods.Surgery.RootFloor.after_clear
#check Periods.Surgery.RootFloor.first_entry
#check Periods.Surgery.RootFloor.entry_floor
#check Periods.Surgery.RootFloor.marked_peak
#check Periods.Surgery.RootFloor.earlier_count
#check Periods.Surgery.RootFloor.precritical_small
#check Periods.Surgery.RootFloor.precritical_floor
#check Periods.Surgery.RootFloor.peak
#check Periods.Surgery.RootFloor.escape_distance
#check Periods.Surgery.RootFloor.countable_distance
#check Periods.Surgery.RootFloor.short_step
#check Periods.Surgery.RootFloor.derivative_next
#check Periods.Surgery.RootFloor.factor_loss
#check Periods.Surgery.RootFloor.derivative_lift
#check Periods.Surgery.RootFloor.derivative_near
#check Periods.Surgery.RootFloor.polydisk
#check Periods.Surgery.RootFloor.bend_step
#check Periods.Surgery.RootFloor.inverse_motion
#check Periods.Surgery.RootFloor.partial_motion
#check Periods.Surgery.RootFloor.bend_bound
#check Periods.Surgery.RootFloor.swing_bound
#check Periods.Surgery.RootFloor.family_change
#check Periods.Surgery.RootFloor.bend_disk
#check Periods.Surgery.RootFloor.signed_change
#check Periods.Surgery.RootFloor.sample_change
#check Periods.Surgery.RootFloor.phase_change
#check Periods.Surgery.RootFloor.sample
#check Periods.Surgery.RootFloor.Sample.mass
#check Periods.Surgery.RootFloor.Sample.occupation
#check Periods.Surgery.RootFloor.RootBound.mass
#check Periods.Surgery.RootFloor.RootBound.moment
#check Periods.Surgery.RootFloor.RootBound.high
#check Periods.Surgery.RootFloor.RootBound.deep
#check Periods.Surgery.RootFloor.Below.root
#check Periods.Surgery.RootFloor.single
#check Periods.Surgery.RootFloor.coverage
#check Periods.Surgery.RootFloor.parameter_floor
#check Periods.Surgery.RootFloor.half_disk
#check Periods.Surgery.RootFloor.upper_value
#check Periods.Surgery.RootFloor.shield_disk
#check Periods.Surgery.RootFloor.near_square
#check Periods.Surgery.RootFloor.paired_square
#check Periods.Surgery.RootFloor.paired_derivatives
#check Periods.Surgery.RootFloor.reaction
#check Periods.Surgery.RootFloor.paired_sums
#check Periods.Surgery.RootFloor.response_coverage
#check Periods.Surgery.RootFloor.segment_mass
#check Periods.Surgery.RootFloor.separation
#check Periods.Surgery.RootFloor.divergent
#check Periods.Surgery.RootFloor.long_sample
#check Periods.Surgery.RootFloor.terminal
#check Periods.Surgery.RootFloor.Sample.complete
#check Periods.Surgery.RootFloor.small_share
#check Periods.Surgery.RootFloor.near_value
#check Periods.Surgery.RootFloor.critical_in_orbit
#check Periods.Surgery.RootFloor.unique_tail
#check Periods.Surgery.RootFloor.unique_next
#check Periods.Surgery.RootFloor.Light.forward
#check Periods.Surgery.RootFloor.postcritical
#check Periods.Surgery.RootFloor.Light.backward
#check Periods.Surgery.RootFloor.Light.pull
#check Periods.Surgery.RootFloor.orbit_relation
#check Periods.Surgery.RootFloor.descend
#check Periods.Surgery.RootFloor.advance
#check Periods.Surgery.RootFloor.endpoint
#check Periods.Surgery.RootFloor.orbit_endpoint
#check Periods.Surgery.RootFloor.transport
#check Periods.Surgery.RootFloor.precritical
#check Periods.Surgery.RootFloor.distance_compare
#check Periods.Surgery.RootFloor.polynomial_compare
#check Periods.Surgery.RootFloor.low_compare
#check Periods.Surgery.RootFloor.branch_lift
#check Periods.Surgery.RootFloor.branch_gap
#check Periods.Surgery.RootFloor.branch_prefix
#check Periods.Surgery.RootFloor.branch_factor
#check Periods.Surgery.RootFloor.speed_gap
#check Periods.Surgery.RootFloor.initial_control
#check Periods.Surgery.RootFloor.first_large
#check Periods.Surgery.RootFloor.parts
#check Periods.Surgery.RootFloor.combine
#check Periods.Surgery.RootFloor.uniform_total
#check Periods.Surgery.RootFloor.separate_values
#check Periods.Surgery.RootFloor.simultaneous
#check Periods.Surgery.RootFloor.lift_weight
#check Periods.Surgery.RootFloor.center_weight
#check Periods.Surgery.RootFloor.weight_compare
#check Periods.Surgery.RootFloor.direction
#check Periods.Surgery.RootFloor.little
#check Periods.Surgery.RootFloor.toward
#check Periods.Surgery.RootFloor.retain
#check Periods.Surgery.RootFloor.local_variation
#check Periods.Surgery.RootFloor.partial_piece
#check Periods.Surgery.RootFloor.two_bounds
#check Periods.Surgery.RootFloor.linear_step
#check Periods.Surgery.RootFloor.accumulated
#check Periods.Surgery.RootFloor.cancellation
#check Periods.Surgery.RootFloor.logarithmic_compare
#check Periods.Surgery.RootFloor.noncancellation
#check Periods.RadialSum.Weighted.Band.expanded_test
#check Periods.RadialSum.Weighted.Band.expanded_candidates
#check Periods.Renorm.Envelope.DiameterGrowth.span_bound
#check Periods.Renorm.Envelope.DiameterGrowth.tangent
#check Periods.Renorm.Envelope.DiameterGrowth.coarse
#check Periods.Renorm.Envelope.DiameterGrowth.fine
#check Periods.Renorm.Envelope.DiameterGrowth.frequency
#check Periods.Renorm.Envelope.DiameterGrowth.product
#check Periods.Renorm.Envelope.DiameterGrowth.full_turn
#check Periods.Renorm.Envelope.DiameterGrowth.cycle
#check Periods.Renorm.Envelope.DiameterGrowth.iterate_cycles
#check Periods.Renorm.Envelope.DiameterGrowth.finite_test
#check Periods.Renorm.Envelope.DiameterGrowth.slow
#check Periods.Renorm.Envelope.DiameterGrowth.from_mean
#check Periods.Renorm.Envelope.DiameterGrowth.projection
#check Periods.Renorm.Envelope.DiameterGrowth.successive
#check Periods.Renorm.Envelope.DiameterGrowth.spread
#check Periods.Renorm.Envelope.DiameterGrowth.blocks
#check Periods.Renorm.Envelope.DiameterGrowth.multiply
#check Periods.Renorm.Envelope.DiameterGrowth.powers
#check Periods.Renorm.Envelope.DiameterGrowth.infrequent
#check Periods.Renorm.Envelope.DiameterGrowth.remove_class
#check Periods.Renorm.Envelope.DiameterGrowth.two_classes
#check Periods.Renorm.Envelope.DiameterGrowth.Many.refine
#check Periods.Renorm.Envelope.DiameterGrowth.BranchTile.fork
#check Periods.Renorm.Envelope.DiameterGrowth.BranchTile.separate
#check Periods.Renorm.Envelope.DiameterGrowth.nested_size
#check Periods.Renorm.Envelope.DiameterGrowth.BranchTile.survives
#check Periods.Renorm.Envelope.DiameterGrowth.core_aperiodic
#check Periods.Renorm.Envelope.DiameterGrowth.BranchTile.wandering
#check Periods.Renorm.Envelope.DiameterGrowth.family_at
#check Periods.Renorm.Envelope.DiameterGrowth.alternative
#check Periods.Renorm.Envelope.DiameterGrowth.same_label
#check Periods.Renorm.Envelope.DiameterGrowth.full_wrap
#check Periods.Renorm.Envelope.DiameterGrowth.BranchTile.component
#check Periods.Renorm.Envelope.DiameterGrowth.uncountable
#check Periods.Renorm.Envelope.DiameterGrowth.countable_slow
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.tile_clearance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.large_fraction
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.tile_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.share_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.most_large
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.many_wandering
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.countable_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.terminal_lift
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.last_root
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.long_zeros
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.after_drop
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.collapse
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.remaining_time
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.first_clearance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.later_clearance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.either_clearance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.either_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.small_steps
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.pass_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.signed_passes
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.exclude_blocks
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.block
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.budget
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.growing
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.upper_slope
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Repeated.distance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.repeated
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fixed_repeated
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weighted_near_base
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_near_base
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.last_near_base
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.before_drop
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_weak
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.align
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.earlier_drop
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Earlier.short_pair
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.sparse_coverage
#check Periods.RadialSum.Weighted.Band.nearby_test
#check Periods.RadialSum.Weighted.Band.nearby_candidates
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.blocked_orbit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_cost
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.omitted_origin
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_stretch
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.slope_compare
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.near_origin
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.orbit_floor
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.output_slope
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.upper_compare
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_window
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.compare_visits
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_near
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_alive
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.phase_cap
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fraction_portion
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.controlled_drop
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_copy
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.either_copy
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.copy_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.stable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.NearWeak.self
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.NearWeak.mono
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.trace_near
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fixed_near
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.move_match
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.square_close
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weighted_near
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_near
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.initial_floor
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.transfer_shield
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Quiet.shrink
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.last_near
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.reserve
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.cap_passes
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.common_drop
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.test_count
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.entry
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.list_drop
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.list_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.log_upper
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.trade
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.product
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.slope_floor
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.last_comparable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.size
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.travel
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.price
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.smaller
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.full_travel
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.free
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.expensive_trace
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.root_growth
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weak_window
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.window
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.window_coverage
#check Periods.RadialSum.InventoryExtended.checks
#check Periods.RadialSum.InventoryExtended.correct
#check Periods.RadialSum.InventoryExtended.exact_card
#check Periods.RadialSum.InventoryExtended.block_card
#check Periods.RadialSum.InventoryExtended.total_count
#check Periods.RadialSum.Weighted.Band.extended_test
#check Periods.RadialSum.Weighted.Band.extended_candidates
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.shared
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.family
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.exterior
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.neutral_rate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.variation
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.phase_flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.roots
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.separate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.room
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.signs
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.guarded
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.shifted
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.rate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.quiet
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fixed_mark
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weighted_quiet
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_quiet
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.last_quiet
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.quiet_coverage
#check Periods.RadialSum.Inventory.checks
#check Periods.RadialSum.Inventory.correct
#check Periods.RadialSum.Inventory.exact_card
#check Periods.RadialSum.Inventory.block_card
#check Periods.RadialSum.Inventory.total_count
#check Periods.RadialSum.Weighted.Band.inventory_test
#check Periods.RadialSum.Weighted.Band.inventory_candidates
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.first_disk
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_cluster
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_branch
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.log_record
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.peak
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.peak_before
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.drop_or_peak
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.remote
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Peak.mono
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fast_peak
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.peak_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.power_separation
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.vacant
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.vacant_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.eventual_band
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.band_far
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.band_power
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.bad.occupied
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.after_occupied
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.member
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.bounded_count
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.count_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.tally_le
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.tally_step
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.slow_tally
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.sparse
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.sparse_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.pulls_close
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.trace_root
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.delay
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Turn.nonzero
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.scaled_turn
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.safe_radius
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.first_spec
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.common_time
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.forward
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.forward_scale
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.preceding
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.protection
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.spacing
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.spaced
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.coalesce
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.stay
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.root_forces
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_root
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.large_mass
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.mass_geometric
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.forward_growth
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.two_sided
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.forward_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.regular
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inside_ball
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.replace_limit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.select_zero
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.balanced_floor
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.turn
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Turn.repeat_fixed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Turn.repeat_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.choose_turn
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.buffer
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.root_near
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.root_repels
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Buffer.lift
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weak_zeros
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.comparable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.follow
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.shadow
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_velocity
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.uniform_flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.portions
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.active
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.margins
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.access
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.distance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.uniform
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.fraction_floor
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.hit_size
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.room
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.alive
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.graft
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.ancestor
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.weak
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.slice
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.sum_windows
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.SumWindow.shortest
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.backward
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.short_drop
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.logarithmic
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.early_strong
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.subexponential
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.rate_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.interval_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.target_near
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.nearby_root
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.boundary_zeros
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.compact_zeros
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.path_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.price
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.active
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.traces_close
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.logs
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.path_of_traces
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.road
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.access
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.distance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.uniform
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.larger
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.cut
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.windows
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.recurring
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.windows_coverage
#check Periods.RadialSum.Weighted.Band.descendant_test
#check Periods.RadialSum.Weighted.Band.descendant_candidates
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.keep_close_core
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.clear_extra
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.deep_zeros
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.full_family
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.no_contraction_inside
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.exterior_slope
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.exterior_derivative
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.limit_rate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.rate_gap_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.mobile_zeros
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.no_contraction
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.power_disk
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.neutral_power
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.neutral_rate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.neutral_rate_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_ceiling
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.model_limit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.slope_limit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.neutral_slope
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.bounded_landing
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.tame_all
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.moving_landing_all
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.long_price
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.long_free
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.long_lift
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.level_free
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.run_pull
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.keep_close
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.near_pull
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.close_pair
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.approach_flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.step_control
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.nearby_hits
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.short_approach
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.interior_ring
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.exit_clear
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.first_exit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.common_exits
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.replace_endpoint
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.common_approach
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.always_approach
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.revisit_flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.revisit_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.strong_velocity_flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.strong_velocity_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.retain_distance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.second_distance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.gain_coverage
#check Periods.RadialSum.Weighted.Band.exact_four
#check Periods.RadialSum.Weighted.Band.four_error
#check Periods.RadialSum.Weighted.Band.floor_from_four
#check Periods.RadialSum.Weighted.Band.four_test
#check Periods.RadialSum.Weighted.Band.four_candidates
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.sustained
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.intercept
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stable_tube
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stable_cost
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.first_at_meeting
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.meeting_score
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.sample_price
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.affordable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.sample_limit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.circle_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.relative_limit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.expanding_flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.expanding_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.velocity_flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.velocity_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.moved_separation
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.lag_omits
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.relative_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.relative_box
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.normal_lag
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.visible
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.precritical_distance
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_analytic
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_shift
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_base
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.preserve
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.preserve_many
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.parameter_lags
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.distance_lower
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.parameter_window
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.parameter_multiple
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.target
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.compare_target
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.simultaneous
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.landing_zero
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.phase_step
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Landing.move
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.landable_zero
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.target_neighborhood
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.target_plane
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.keep_hole
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.many_landings
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stretch_of_slope
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Stretch.injective
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stretch_of_injective
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.univalent_lag
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Stretch.back
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Stretch.pull
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.bring_inside
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stretch_lag
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.land_fixed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.tame
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.comparable_of_disk
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.slow_at_lag
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.retain
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.mobile_of_slow
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.moving_landing
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.chart_net
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.duration_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.join_prior
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.turn
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.backward_step
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.backward_run
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Capped.chart
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.safe_run
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.no_fast
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.scarcity_all
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.everywhere
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.one_point
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.opposite_times
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.reversible_open
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.no_residual
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.residual_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.displaced_loss
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.offset
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.disjoint_future
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.account_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.account_step
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.lift_displaced
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.forward_mark
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.all_points
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.residual_continuum
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.uniform_repetition
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.test_point_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.root_inside
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.last_root
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.last_future
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.same_prior
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.move_last
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.last_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.return_cap
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.local_separate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.anchors_countable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.exceptions_countable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.no_early
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.count_between
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.scarcity
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.constrained
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.frequency_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.forced_visits
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.position_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.prefix_floor
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_focus
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_obstruction
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_lifts
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_continuum
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_trails
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.stop_root
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trail.stop
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.transfer_visit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.many.actual_count
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.actual_trails
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.block_cap
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.narrow
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.retrace_of_cap
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.actual_repetition
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.critical_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.packing
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.independent
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.sufficient
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.countable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.uniform
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Works.lift
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Works.first
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.descent
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.continuum_trails
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.inverse_ceiling
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.derivative_band
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.coverage
#check Passage.contact
#check Passage.strip
#check Passage.jump
#check Passage.laurent
#check Passage.progression
#check Passage.factor_difference
#check Passage.area_upper
#check Passage.gap_frequently
#check Passage.no_cubic_decay
#check Passage.third_moment
#check Passage.radial_test
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.forward
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.opposite
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.transfer
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.no_identity
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.difference
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.apart_identity
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.separate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.finite
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.no_barrier
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.continuum
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.heavy_of_cost
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.heavy_inverse
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.simultaneous
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.obstruction
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.density
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.sample
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.necessary_data
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.PathBarrier.backtrack
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.priced
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.setup
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.fixed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.interior_obstruction
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.shield
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.price
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.cut
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.through
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.crowded_of
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.crowded.many_lags
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.PathBarrier.dichotomy
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.level.subset
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.level.measurable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.level.rounds_of
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.sparse_inverse
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.zero
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.skip
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.add
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.thin
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.thin
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.nonsingular
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.omitted
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.hole
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.rim
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter.mem
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter.apart
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.painted
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.sparse.paint
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.of_total
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.inverse
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.interior_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.start
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.center
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.inside
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.cut
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.misses
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.up
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.by_gaps
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter.post
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter.both
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.survives
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.lives.reindex
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.lives.mono
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.boundary_blocked
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Barrier
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Barrier.weaken
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.necessary
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate.stays
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate.missed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate.lower
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate.recurrent
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate_exists
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.limiting
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.outside
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.remains.mono
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.paths
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.PathBarrier
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.PathBarrier.weaken
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.account
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.count
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Law.incompatible
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.obstruction_data
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.landed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.obstruction
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.segment_subset
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.extend
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.interior_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.track
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.transport
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.pull
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.hit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.lift
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.size
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.Flow.weaken
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.start_spread
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.Flow.spread
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.Test
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.conflict
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.timed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.destination
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.motion
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.small_image
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.Flow
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.necessary
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.firstOut.eq
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.depart
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.transfer
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.route
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.shell
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.control
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.mass
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.point_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.repeat_avoid
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.forbidden
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.one
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.no_loop
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.local_count
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.includes
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.mask_analytic
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.pair
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.add
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.sub
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.scalar
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.sum
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.scalar
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.column
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.center
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.first
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.second
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.controlled_before
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.far
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.avoids
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.positive
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.compare
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.maximum
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Trace.interior
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.protect
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.isolate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.compact_control
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.no_protected
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.peak
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.peaks
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.obstruct
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.estimate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Bound.eq
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.prefix_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Law.collision
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Law.speed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Law.cluster
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.interior_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.lands.subset
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.opened
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.lands.fast
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.obstruction
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.short_contact
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.frontier_excluded
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.partial_limit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.Wall.reindex
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.wall_of_visible
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.witness
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.force
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.access_of_no_wall
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.necessary
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.interior_necessary
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.Wall.lag
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.expands
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.outermost
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.collar_compact
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.collar_mem
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.filled_if
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.repelling
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.filled.move
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.shifted_reach
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.entry
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.shrink
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.inverse
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.compare
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.narrow
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.nearby
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.ordered.links
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.central_scale
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.central
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.quad_small
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.from_zero
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.fold
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.visits_near
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.early
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.isolated_ordered
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.all_isolated
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.all_repelling
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.Wall.not_thin
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.thin_ball
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.collect
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.no_wall
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.lag_deriv
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.necessary_neutral
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.collision_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.interior_neutral
#check Periods.RadialSum.Weighted.Zeros.measured
#check Periods.RadialSum.Weighted.Zeros.layer3
#check Periods.RadialSum.Weighted.Zeros.layer4
#check Periods.RadialSum.Weighted.Zeros.layer5
#check Periods.RadialSum.Weighted.Zeros.layer6
#check Periods.RadialSum.Weighted.Zeros.layer7
#check Periods.RadialSum.Weighted.Zeros.layer8
#check Periods.RadialSum.Weighted.Zeros.corrections
#check Periods.RadialSum.Weighted.Zeros.negative_sum
#check Periods.RadialSum.Weighted.Zeros.common_mass
#check Periods.RadialSum.Weighted.Zeros.dominant
#check Periods.RadialSum.Weighted.Zeros.Solution.unique
#check Periods.RadialSum.Weighted.Zeros.at_most_two
#check Periods.RadialSum.Weighted.Zeros.simple
#check Periods.RadialSum.Weighted.Zeros.agrees
#check Periods.RadialSum.Weighted.Zeros.two_simple
#check Periods.RadialSum.Weighted.Zeros.no_local_fraction
#check Periods.RadialSum.Weighted.Zeros.no_polynomial
#check Periods.RadialSum.Weighted.Zeros.formula
#check Periods.RadialSum.Weighted.Zeros.high
#check Periods.RadialSum.Weighted.Zeros.low
#check Periods.RadialSum.Weighted.Zeros.concentrated
#check Periods.RadialSum.Weighted.Zeros.proposed
#check Periods.RadialSum.Weighted.Zeros.exclude
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.lift_point
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.small_disk
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.univalent_return
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.derivative_floor
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.branch
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.sharp_compare
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.monotone
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.escape
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.annulus
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.retarget
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.fixed_spacing
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.short_shallow
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.shallow_shadow
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_fine
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.deep_inside
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Fine.after
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Fine.deep
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.focus
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Focused.annuli
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.isolated
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_focus
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_deep
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_not_closed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.lift_lag
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.transfer_disk
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.extra_disks
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.lag_clear
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.longer
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.trial_clear
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.shield_of_disk
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.forced_depth
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.forced_exit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.instability
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.limit_unstable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Unstable.no_linearization
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Unstable.multiplier
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Unstable.univalent
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.lag_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.analytic_limit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Focused.indices
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.forward
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Focused.limit
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.LocalReturn.restrict_deep
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_action
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.relative_shift
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.repeat_gap
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.shifted
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.reduction
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.subsequent
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.subsequent_count
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.spacing
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.horizon
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.select
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.trial_horizon
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.same_domain
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.extend
#check Periods.RadialSum.Candidate.Grid.Blocks.Fast.accepted
#check Periods.RadialSum.Candidate.Grid.Blocks.Fast.run_sound
#check Periods.RadialSum.Candidate.Grid.Blocks.Fast.unite
#check Periods.RadialSum.Weighted.Band.certify
#check Periods.RadialSum.Weighted.Band.account
#check Periods.RadialSum.Weighted.Band.divisible
#check Periods.RadialSum.Weighted.Band.layer
#check Periods.RadialSum.Weighted.Band.first_pair
#check Periods.RadialSum.Weighted.Band.complement
#check Periods.RadialSum.Weighted.Band.verified
#check Periods.RadialSum.Weighted.Band.attracting_floor
#check Periods.RadialSum.Weighted.Band.positive_before_four
#check Periods.RadialSum.Weighted.Band.negative_once
#check Periods.RadialSum.Weighted.Band.negative_four
#check Periods.RadialSum.Weighted.Band.positive_eight
#check Periods.RadialSum.Weighted.Band.positive_remainder
#check Periods.RadialSum.Weighted.Band.both_proposals
#check Periods.RadialSum.Weighted.Band.obstruction
#check Periods.RadialSum.Weighted.Band.no_short_denominator
#check Periods.RadialSum.Weighted.Band.no_two_ratios
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.compact_window
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.frontier_uncovered
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.regions_access
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.regions_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_regions
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.loose_separated
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.uncovered_closed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ends.trim
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.ends_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_ends
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.follows
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.common_lag
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.impossible
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.no_two
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.no_pattern
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.first_floor
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.pole_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.local_part
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.zero_cost
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.uniform_cost
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.earlier
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.cross
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.detect_pair
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.charge_gap
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.incompatible
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.separate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Hit.extract
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Successive.stable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.exclude
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.shells_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.disconnected_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.omits_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Marked.reduce
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.marked_shells
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.marked_disconnected
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.isolated_count
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Alone.focus
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.pattern_test
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.pattern_shells
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.pattern_disconnected
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Access.mono
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Via.access
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.cut_open
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.surround
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.detours
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.bypass
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.exterior_connected
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.add_countable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.encircle
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.post_closed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.clear_compact
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.flat_exclusion
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.separate_outside
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.blocked_contact
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.blocked_countable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.regular_extension
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.thin_frontier
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.near_eventually
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.near_subset
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.disconnected_exclusion
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.near_access
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.disconnected_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_disconnected
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Region.contacts
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Region.blocked_finite
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Region.propagate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Encloses.extend
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.region
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.remove
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.encloses
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.initial_eventually
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.initial_subset
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.regular
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.access
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.initial_countable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.shells_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_shells
#check Periods.RadialSum.Weighted.contacts
#check Periods.RadialSum.Weighted.slopes
#check Periods.RadialSum.Weighted.balances
#check Periods.RadialSum.Weighted.modified
#check Periods.RadialSum.Weighted.weighted_radial
#check Periods.RadialSum.Weighted.compatible_iff
#check Periods.RadialSum.Weighted.dyadic
#check Periods.RadialSum.Weighted.radial_formula
#check Periods.RadialSum.Weighted.pieces_step
#check Periods.RadialSum.Weighted.inflow
#check Periods.RadialSum.Weighted.coefficient
#check Periods.RadialSum.Weighted.change_continuous
#check Periods.RadialSum.Weighted.twice_area
#check Periods.RadialSum.Weighted.eight_area
#check Periods.RadialSum.Weighted.second_upper
#check Periods.RadialSum.Weighted.first_two
#check Periods.RadialSum.Weighted.necessary
#check Periods.RadialSum.Weighted.nonlinear
#check Periods.RadialSum.Weighted.affine_lower
#check Periods.RadialSum.Weighted.strict_secant
#check Periods.RadialSum.Weighted.margin
#check Periods.RadialSum.Weighted.remains_negative
#check Periods.RadialSum.Weighted.unique_zero
#check Periods.RadialSum.Weighted.either_unique
#check Periods.RadialSum.Weighted.zero_radial
#check Periods.RadialSum.Weighted.comparison_iff
#check Periods.RadialSum.Weighted.unique_comparison
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.crosses_via
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.unobstructed_via
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.estimate_via
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.estimate_eq_via
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.prefix_estimate_via
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.collision_via
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.speed_via
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.cluster_via
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.separate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.initial
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.unlimited
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.no_identity
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.finite
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.finite_contacts
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.distances
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.short
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.promote
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.estimate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.hull
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.no_flat
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.all_times
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.gradual
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.rings
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.local_count
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.InteriorTrial.reduce
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.post_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.inside_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.extended_base
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.offset
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.complete
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.tail_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.tail_inside
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.eventually_via
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.trial_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.sparse_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.obstruction
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.screen
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.depth_rank
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.depth_countable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.shallow_countable
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Screen.project
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.radial_size
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.deep_length
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.clear_radius
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.of_null
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.eventual_gap
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.select
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.omits_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.length_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_length
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_dimension
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.LocalScale.quiet
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.local_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.interval
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.visible
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.boundary
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.compact_avoid
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.blocked
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.band
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.crosses
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.unobstructed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.estimate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.estimate_eq
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.velocity_estimate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.prefix_estimate
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.weighted_charge
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.kernel_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.omit_analytic
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.detect
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.collision
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.floors
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.speed
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.cluster
#check Periods.Surgery.FlightPressure.Chart.Plane.Exchange.coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.envelope
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.estimate
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.remainder
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.post
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.matrix
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.simple
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.double
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.velocity_estimate
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.charge_lower
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.detect
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.circle
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.collision
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.speed
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.cluster
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.terminal
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.power_floor
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.power_energy
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.power_cluster
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.coverage
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.direct_value
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.dense_value
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.slope_bound
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.tangent
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.weighted_deriv
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.analytic_quotient
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.maximum
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.separation
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.uniform
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.derivative
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.control
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.spreads
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.forward
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.singular
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.forced_critical
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.values
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.six
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.exclude
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.zero
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.estimate
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.LimitPosts.regular_bound
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.LimitPosts.rank
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.LimitPosts.weak_step
#check Periods.Surgery.FlightPressure.Chart.Plane.post_rank
#check Periods.Surgery.FlightPressure.Chart.Plane.post_countable
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.explosion
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Law.impossible
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.continuation
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.direct_zero
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.dense_zero
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.domain_count
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.marked
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.zero
#check Periods.Surgery.FlightPressure.Chart.Plane.Punctured.estimate
#check Periods.RadialSum.Candidate.Grid.Blocks.high_packet
#check Periods.RadialSum.Candidate.Grid.Blocks.low_packet
#check Periods.RadialSum.Candidate.Grid.Blocks.low_sound
#check Periods.RadialSum.Candidate.Parity.odd_certified
#check Periods.RadialSum.Candidate.Parity.odd_total_positive
#check Periods.RadialSum.Candidate.Parity.even_window
#check Periods.RadialSum.Candidate.Parity.even_odd_target
#check Periods.RadialSum.Candidate.Parity.even_rational_target
#check Periods.RadialSum.Candidate.Four.Table.upper
#check Periods.RadialSum.Candidate.Four.Table.fourth_deficit
#check Periods.RadialSum.Candidate.Four.Table.other_if_window
#check Periods.RadialSum.Candidate.Four.Table.tail_if_shift
#check Periods.RadialSum.Candidate.Four.Table.profile_tail_if_odd
#check Periods.Surgery.FlightPressure.Chart.visit_bound
#check Periods.Surgery.FlightPressure.Chart.all_visits
#check Periods.Surgery.FlightPressure.Chart.Plane.Barrier.zeros
#check Periods.Surgery.FlightPressure.Chart.Plane.Flow.plane
#check Periods.Surgery.FlightPressure.Chart.Plane.sheet_fills
#check Periods.Surgery.FlightPressure.Chart.Plane.sheet_clear
#check Periods.Surgery.FlightPressure.Chart.Plane.direct_zero
#check Periods.Surgery.FlightPressure.Chart.Plane.dense_zero
#check Periods.Surgery.FlightPressure.Chart.Plane.exclude
#check Periods.Surgery.FlightPressure.Chart.Plane.estimate
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.Jet.exclude
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.control
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.bounds
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.exact_period
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.coverage
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.small
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.vanishing
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.floor
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.power
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.bounds
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.exact_period
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.threshold
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.coverage
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.shallow
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.Free.isolate
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.Free.depth
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.Free.Depth.frequency
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.Free.Depth.sequence
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.gain_cover
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.regular
#check Periods.Ramified.Landing.FullPull.Timing.fast
#check Periods.Ramified.Landing.FullPull.Timing.coverage
#check Periods.Ramified.Landing.FullPull.Exterior.uniform
#check Periods.Ramified.Landing.FullPull.Exterior.extended
#check Periods.Ramified.Landing.FullPull.Exterior.Sweep.sweep
#check Periods.Ramified.Landing.FullPull.Exterior.Sweep.shell
#check Periods.Ramified.Landing.FullPull.Exterior.Sweep.exclude
#check Periods.Surgery.VariableDisk.block
#check Periods.Surgery.VariableDisk.descent
#check Periods.Surgery.VariableDisk.low_gate
#check Periods.Surgery.VariableDisk.fast_gate
#check Periods.Surgery.TerminalPacking.distance
#check Periods.Surgery.TerminalPacking.visits
#check Periods.Surgery.TerminalPacking.energy
#check Periods.Surgery.TerminalPacking.exact_period
#check Periods.Surgery.TerminalPacking.coverage
#check Periods.Surgery.TerminalPacking.low_coverage
#check Periods.Surgery.TerminalPacking.shielded_energy
#check Periods.Surgery.TerminalPacking.shielded_tail
#check Periods.Surgery.MassClock.coverage
#check Periods.Surgery.FlightPressure.saturate
#check Periods.Surgery.FlightPressure.coefficients
#check Periods.Surgery.FlightPressure.Chart.Return.vanish
#check Periods.Surgery.FlightPressure.Chart.dispatch_disk
#check Periods.Surgery.FlightResponse.dual
#check Periods.RadialSum.Candidate.value
#check Periods.RadialSum.Candidate.area_bounds
#check Periods.RadialSum.Candidate.criterion
#check Periods.RadialSum.Candidate.unique_shift
#check Periods.RadialSum.Candidate.Swarm.valid
#check Periods.RadialSum.Candidate.Swarm.form_value
#check Periods.RadialSum.Candidate.Parity.valid
#check Periods.RadialSum.Candidate.Parity.form_criterion
#check Periods.RadialSum.Candidate.Parity.fits_iff
#check Periods.RadialSum.Candidate.Parity.incompatible
#check Periods.RadialSum.Candidate.Parity.no_profile
#check Periods.RadialSum.Candidate.Parity.no_odd_sum
#check Periods.RadialSum.Candidate.Parity.discrepancy_odd
#check Periods.RadialSum.Candidate.Parity.even_if_shift
#check Periods.RadialSum.Candidate.Orbit.Five.changes
#check Periods.RadialSum.Candidate.Orbit.Quadratic.area
#check Periods.RadialSum.Candidate.Grid.Adaptive.squared
#check Periods.RadialSum.TracePair.Cut.Tube.unweighted
#check Periods.RadialSum.TracePair.Cut.Whole.energy
#check Periods.RadialSum.TracePair.Cut.ArcArea.initial
#check Periods.RadialSum.TracePair.Cut.ArcArea.remainder
#check Periods.RadialSum.TracePair.Cut.ArcArea.first
#check Periods.RadialSum.TracePair.Cut.ArcArea.second
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.dominates_at
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.Tower.estimate
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.witness
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.tower
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.sample
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.full
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.bounds
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.separated
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.isolate
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.deep
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.interpolate
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.saving
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.gain_test
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.coverage
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.obstruction
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.bounds
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.exponential
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.subpower
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.floor
#check Periods.Surgery.GainLag.variation
#check Periods.Surgery.GainLag.towards_zero
#check Periods.Surgery.GainLag.tagged
#check Periods.Surgery.GainLag.away_null
#check Periods.Surgery.GainLag.fall
#check Periods.Surgery.RootFloor.bound
#check Periods.Surgery.RootFloor.cross
#check Periods.Surgery.RootFloor.initial
#check Periods.Surgery.RootFloor.close
#check Periods.Surgery.VariableDisk.no_disk
#check Periods.Surgery.VariableDisk.count
#check Periods.Surgery.VariableDisk.mass
#check Periods.Surgery.VariableDisk.low_mass
#check Periods.Surgery.VariableDisk.far
#check Periods.Surgery.VariableDisk.crowd
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.shielded
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.short
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.strong_mass
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.concentration
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.coverage
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.weighted
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.marked_weighted
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.adapted
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.atomic
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.cluster
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.atomic_coverage
#check Periods.RadialSum.TracePair.Cusp.decay
#check Periods.RadialSum.TracePair.Cusp.subtract
#check Periods.RadialSum.TracePair.Cusp.finite_part
#check Periods.RadialSum.TracePair.Cut.disk_area
#check Periods.RadialSum.TracePair.Cut.branch_sum
#check Periods.RadialSum.TracePair.Cut.signal_start
#check Periods.RadialSum.TracePair.Cut.signal_end
#check Periods.RadialSum.TracePair.Cut.error_bounds
#check Periods.RadialSum.TracePair.Cut.uniform
#check Periods.RadialSum.TracePair.Cut.inner_limit
#check Periods.RadialSum.TracePair.Cut.outer_limit
#check Periods.RadialSum.TracePair.Cut.increment
#check Periods.Parapuzzle.cascade_returnTime_gt
#check Periods.Parapuzzle.cv_modulus_add_prev_le_two_mul_succ_oddWinding
#check Periods.Parapuzzle.cascade_univalent_cv_modulus_le
#check Periods.Parapuzzle.cascade_top_modulus_add_prev_le_two_mul_succ
#check Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_cv_aspect_ratio
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.uniform
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.residues
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.catalogue
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.family
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.cumulative
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.weak_rows
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.gain_rows
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.crowd
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.crowd_coverage
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.Schedule.test
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.inverse
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.branch
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.nonattracting
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.component
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.common
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.patch
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.score_bound
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.exact_period
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.coverage
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.core_derivative
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.core_inj
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.inner_disk
#check Periods.Surgery.LastDisk.bound
#check Periods.Surgery.LastDisk.quiet
#check Periods.Surgery.LastDisk.divergence
#check Periods.Surgery.LastDisk.coverage
#check Periods.Surgery.PeakTube.forced_large
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.encounter
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.middle
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.fork
#check Periods.RadialSum.TracePair.Cusp.critical
#check Periods.RadialSum.TracePair.Cusp.series
#check Periods.RadialSum.TracePair.Cusp.summable_iff
#check Periods.RadialSum.TracePair.Cusp.blowup
#check Periods.RadialSum.TracePair.Cusp.combined_limit
#check Periods.RadialSum.TracePair.Cusp.relative
#check Periods.RadialSum.TracePair.Cusp.cardioid_limit
#check Periods.RadialSum.TracePair.Cusp.evaluate
#check Periods.RadialSum.TracePair.Cusp.parametric
#check Periods.RadialSum.TracePair.Cusp.radical
#check Periods.Parapuzzle.integral_holomorphic_comp_curve_eq_zero
#check Periods.Parapuzzle.loopWind_comp_of_holomorphic_injOn
#check Periods.Parapuzzle.loopWind_invFunOn_iter_quad_eq
#check Periods.Parapuzzle.two_mul_outer_add_prev_annulus_le_two_mul_succ_oddWinding_closed
#check Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_oddWinding_modulus
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Budget.subtract
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.signal
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.detect
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.compare
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.dominates
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Prefix.allowance
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Prefix.budget
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Prefix.partner
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Prefix.earlier
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Ratio.cost
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Ratio.partner
#check Periods.Renorm.Visits.QuadTransfer.Bands.Test.Ratio.ratios
#check Periods.Surgery.EarlySplit.pair
#check Periods.Surgery.EarlySplit.far
#check Periods.Surgery.EarlySplit.matched
#check Periods.Surgery.InitialTube.early
#check Periods.Surgery.InitialTube.coverage
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.cubic
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.wide
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.encounter
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.alternative
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.gain
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.gain_paths
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.gain_spans
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.weak_spans
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.spans_coverage
#check Periods.RadialSum.TracePair.Endpoint.series_one
#check Periods.RadialSum.TracePair.Endpoint.model_average
#check Periods.RadialSum.TracePair.Endpoint.boundary
#check Periods.RadialSum.TracePair.Endpoint.evaluation
#check Periods.RadialSum.TracePair.Endpoint.finite
#check Periods.RadialSum.TracePair.Compare.relative
#check Periods.RadialSum.TracePair.Compare.transform_limit
#check Periods.RadialSum.TracePair.Compare.fixed_limit
#check Periods.RadialSum.TracePair.Compare.approaching
#check Periods.RadialSum.TracePair.Saddle.actual_rate
#check Periods.RadialSum.TracePair.Saddle.actual_log_rate
#check Periods.Renorm.Visits.QuadTransfer.construct
#check Periods.Renorm.Visits.QuadTransfer.Chain.variation
#check Periods.Renorm.Visits.QuadTransfer.Chain.origin
#check Periods.Renorm.Visits.QuadTransfer.Chain.transport
#check Periods.Renorm.Visits.QuadTransfer.Chain.constant_term
#check Periods.Renorm.Visits.QuadTransfer.Cutoff.Tube.budget
#check Periods.Renorm.Visits.QuadTransfer.Cutoff.comparison
#check Periods.Renorm.Visits.QuadTransfer.Bands.signal
#check Periods.Renorm.Visits.QuadTransfer.Bands.growth
#check Periods.Renorm.Visits.QuadTransfer.Bands.bounded_growth
#check Periods.Renorm.Visits.QuadTransfer.Bands.stationary_growth
#check Periods.Renorm.Visits.QuadTransfer.Bands.Weight.even
#check Periods.Renorm.Visits.QuadTransfer.Bands.Weight.bounded
#check Periods.Renorm.Visits.QuadTransfer.Bands.Weight.fast
#check Periods.Renorm.Visits.QuadTransfer.Bands.Weight.proximity_test
#check Periods.Renorm.Visits.QuadTransfer.Bands.Weight.boundary
#check Periods.Parapuzzle.image_iter_quad_yoccozPiece
#check Periods.Parapuzzle.exists_enclosingCurve_quad_zero_wind_no_enclosing_lift
#check Periods.Parapuzzle.curveModulus_quad_oddWindingCurves_le_two_mul
#check Periods.Parapuzzle.two_mul_outer_add_prev_annulus_le_two_mul_succ_of_odd_winding
#check Periods.RadialSum.TracePair.Band.inner_limit
#check Periods.RadialSum.TracePair.Band.exponential_limit
#check Periods.RadialSum.TracePair.Disk.minimum_limit
#check Periods.RadialSum.TracePair.Disk.obstruction
#check Periods.RadialSum.TracePair.Disk.decay
#check Periods.RadialSum.TracePair.Hyper.transform_limit
#check Periods.RadialSum.TracePair.Hyper.approximation
#check Periods.Surgery.ProductFlat.scaled
#check Periods.Surgery.WideFlat.root_free
#check Periods.Surgery.WideFlat.initial
#check Periods.Surgery.WideFlat.weak
#check Periods.Surgery.WideFlat.scaled
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.finite
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.inverse
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.matched
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Flat.local_floor
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Flat.root_or_hit
#check Periods.RadialSum.TracePair.Inner.core_bound
#check Periods.RadialSum.TracePair.Inner.core_limit
#check Periods.RadialSum.TracePair.Inner.normalized_limit
#check Periods.RadialSum.TracePair.Inner.sample_limit
#check Periods.Renorm.Visits.LocalCubic.Laps.move
#check Periods.Renorm.Visits.LocalCubic.Laps.laps
#check Periods.Renorm.Visits.LocalCubic.Laps.close
#check Periods.Renorm.Visits.LocalCubic.Laps.first
#check Periods.Renorm.Visits.LocalCubic.Laps.residue
#check Periods.Renorm.Visits.LocalCubic.Laps.count
#check Periods.Renorm.Visits.LocalCubic.Laps.two
#check Periods.Renorm.Visits.LocalCubic.Laps.no_pair
#check Periods.Renorm.Visits.LocalCubic.Laps.advance
#check Periods.Renorm.Visits.LocalCubic.Laps.injective
#check Periods.Renorm.Visits.LocalCubic.Laps.chart
#check Periods.Renorm.Visits.LocalCubic.Laps.transport
#check Periods.Renorm.Visits.LocalCubic.Laps.period_weight
#check Periods.Renorm.Visits.LocalCubic.Laps.pull_bound
#check Periods.Renorm.Visits.LocalCubic.Laps.distortion
#check Periods.Renorm.Visits.LocalCubic.Laps.round
#check Periods.Renorm.Visits.LocalCubic.Laps.omit_root
#check Periods.Renorm.Visits.LocalCubic.Laps.avoid
#check Periods.Renorm.Visits.LocalCubic.Laps.all_laps
#check Periods.Renorm.Visits.LocalCubic.Laps.separation
#check Periods.Renorm.Visits.LocalCubic.Laps.shielded
#check Periods.Renorm.Visits.LocalCubic.Laps.values
#check Periods.Renorm.Visits.LocalCubic.Laps.orbit
#check Periods.Renorm.Visits.LocalCubic.Laps.orbit_laps
#check Periods.Renorm.Visits.LocalCubic.Laps.power
#check Periods.Renorm.Visits.LocalCubic.Laps.depth
#check Periods.Renorm.Visits.LocalCubic.Laps.core
#check Periods.Renorm.Visits.LocalCubic.Laps.nearby
#check Periods.Renorm.Visits.LocalCubic.Laps.detect
#check Periods.Renorm.Visits.LocalCubic.Laps.distance
#check Periods.Renorm.Visits.LocalCubic.Laps.full
#check Periods.Renorm.Visits.LocalCubic.Laps.twice
#check Periods.Surgery.ProductLeap.inverse
#check Periods.Surgery.ProductLeap.branch
#check Periods.Surgery.ProductLeap.step
#check Periods.Surgery.ProductLeap.scan
#check Periods.Surgery.ProductLeap.record
#check Periods.Surgery.ProductLeap.transfer
#check Periods.Surgery.ProductLeap.alternative
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.Base
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.no_disk
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.empty
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.large
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.single
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.coverage
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.count
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.hole
#check Periods.RadialSum.TracePair.Forward.inner_limit
#check Periods.RadialSum.TracePair.Jump.marked_sum
#check Periods.RadialSum.TracePair.Jump.exact_jump
#check Periods.RadialSum.TracePair.Jump.log_over_total
#check Periods.RadialSum.TracePair.Jump.ordinary_total
#check Periods.RadialSum.TracePair.Jump.log_over_exact
#check Periods.RadialSum.TracePair.Jump.ordinary_limit
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.entry
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.thin
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.absent
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.select
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.guided
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.uniform
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.twelve
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.synchronized
#check Periods.Renorm.Visits.LocalCubic.Rate.pick
#check Periods.Renorm.Visits.LocalCubic.Rate.Safe.disk
#check Periods.Renorm.Visits.LocalCubic.Rate.equal_segment
#check Periods.Renorm.Visits.LocalCubic.Rate.segment_bound
#check Periods.Renorm.Visits.LocalCubic.Rate.neighbors
#check Periods.Renorm.Visits.LocalCubic.Rate.gap
#check Periods.Renorm.Visits.LocalCubic.Rate.corrected
#check Periods.Renorm.Visits.LocalCubic.Rate.lower
#check Periods.Renorm.Visits.LocalCubic.Rate.returns
#check Periods.Renorm.Visits.LocalCubic.Rate.parameter
#check Periods.Renorm.Visits.LocalCubic.Rate.floor
#check Periods.Renorm.Visits.LocalCubic.Rate.fraction
#check Periods.Renorm.Visits.LocalCubic.Rate.inner_inj
#check Periods.Renorm.Visits.LocalCubic.Rate.phase_inner
#check Periods.Renorm.Visits.LocalCubic.Rate.repeat_phase
#check Periods.Renorm.Visits.LocalCubic.Rate.laps
#check Periods.Renorm.Visits.LocalCubic.Rate.revisit
#check Periods.Renorm.Visits.LocalCubic.Rate.accumulated
#check Periods.Renorm.Visits.LocalCubic.Rate.contraction
#check Periods.Renorm.Visits.LocalCubic.Rate.away
#check Periods.Renorm.Visits.LocalCubic.Rate.Away.safe
#check Periods.Renorm.Visits.LocalCubic.Rate.Away.lower
#check Periods.Renorm.Visits.LocalCubic.Rate.Delayed.lower
#check Periods.Renorm.Visits.LocalCubic.Rate.delayed
#check Periods.Renorm.Visits.LocalCubic.Rate.walk
#check Periods.Renorm.Visits.LocalCubic.Rate.ratio
#check Periods.Renorm.Visits.LocalCubic.Rate.remainder
#check Periods.Renorm.Visits.LocalCubic.Rate.ceiling
#check Periods.Renorm.Visits.LocalCubic.Rate.enclosure
#check Periods.Renorm.Visits.LocalCubic.Rate.excluded
#check Periods.Renorm.Visits.LocalCubic.Rate.coverage
#check Periods.Surgery.ProductPath.obstruction
#check Periods.Surgery.ProductPath.advance
#check Periods.Surgery.HalfProduct.obstruction
#check Periods.Surgery.HalfProduct.coverage
#check Periods.Surgery.OptimalProduct.obstruction
#check Periods.Surgery.OptimalProduct.alternative
#check Periods.Surgery.ProductCopy.alternative
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.weak
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.uniform_on_disk
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.alternative
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.expand
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.circle
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.descend_interval
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.not_net
#check Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.supply
#check Periods.RadialSum.TracePair.Deform.resolvent_limit
#check Periods.RadialSum.TracePair.Deform.exterior_limit
#check Periods.RadialSum.TracePair.Forward.reciprocal_trace
#check Periods.RadialSum.TracePair.Forward.short_wall
#check Periods.RadialSum.TracePair.Forward.row_wall
#check Periods.RadialSum.TracePair.Forward.autocorrelation
#check Periods.RadialSum.TracePair.Forward.sharp_support
#check Periods.RadialSum.TracePair.Forward.strict_negative
#check Periods.Parapuzzle.external_neg
#check Periods.Parapuzzle.neg_mem_yoccozCut
#check Periods.Parapuzzle.isConnected_compl_yoccozPiece
#check Periods.Parapuzzle.exists_continuousOn_exp_lift
#check Periods.Parapuzzle.loopWind_eq_of_isPreconnected
#check Periods.Parapuzzle.odd_loopWind_zero_of_antipodal
#check Periods.Parapuzzle.injOn_quad_yoccozPiece_of_zero_not_mem
#check Periods.Parapuzzle.injOn_iter_quad_image_yoccozPrincipalSubpiece
#check Periods.Parapuzzle.exists_hasDerivAt_exp_lift_periodic
#check Periods.Parapuzzle.exists_antipodal_double_lift_quad
#check Periods.Parapuzzle.two_mul_outer_add_image_inner_le_two_mul_succ_of_odd_winding
#check Periods.Parapuzzle.loopWind_circleCurve
#check Periods.Parapuzzle.pos_curveModulus_yoccozOuterSubannulus_of_diam_le
#check Periods.Renorm.Visits.LocalCubic.Target.separate
#check Periods.Renorm.Visits.LocalCubic.Target.approach
#check Periods.Renorm.Visits.LocalCubic.Target.Loss.long
#check Periods.Renorm.Visits.LocalCubic.Target.Loss.ratio
#check Periods.Renorm.Visits.LocalCubic.Target.Loss.impossible
#check Periods.Renorm.Visits.LocalCubic.Target.weighted
#check Periods.Renorm.Visits.LocalCubic.Target.point
#check Periods.Renorm.Visits.LocalCubic.Target.by_count
#check Periods.Renorm.Visits.LocalCubic.Target.localized
#check Periods.Renorm.Visits.LocalCubic.Target.Grouping.blocks
#check Periods.Renorm.Visits.LocalCubic.Target.Grouping.pair
#check Periods.Renorm.Visits.LocalCubic.Target.select
#check Periods.Renorm.Visits.LocalCubic.Target.region
#check Periods.Renorm.Visits.LocalCubic.Target.large_count
#check Periods.Renorm.Visits.LocalCubic.Target.count_bound
#check Periods.Renorm.Visits.LocalCubic.Target.Region.pair
#check Periods.Renorm.Visits.LocalCubic.Target.Region.inverse
#check Periods.Renorm.Visits.LocalCubic.Target.multiplier
#check Periods.Renorm.Visits.LocalCubic.Target.Region.segment
#check Periods.Renorm.Visits.LocalCubic.Target.period
#check Periods.Renorm.Visits.LocalCubic.Target.motion_bound
#check Periods.Renorm.Visits.LocalCubic.Target.flat
#check Periods.Renorm.Visits.LocalCubic.Target.Flat.at_center
#check Periods.Renorm.Visits.LocalCubic.Target.weak_flat
#check Periods.Renorm.Visits.LocalCubic.Target.gain_disk
#check Periods.Renorm.Visits.LocalCubic.Target.alternative
#check Periods.Renorm.Visits.LocalCubic.Target.Flat.iterates
#check Periods.Renorm.Visits.LocalCubic.Target.runs
#check Periods.Renorm.Visits.LocalCubic.Target.coverage
#check Periods.Renorm.Visits.LocalCubic.Target.one_step
#check Periods.Surgery.LocalProduct.obstruction
#check Periods.Surgery.LocalProduct.coverage
#check Periods.Surgery.ResidualProduct.obstruction
#check Periods.Surgery.ResidualProduct.timing
#check Periods.Surgery.ResidualProduct.coverage
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.count
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.fixed
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.Often.iff
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.Often.of_many
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.branches
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.budget
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.landing
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.spacing
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.comparable
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.supply
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.no_supply
#check Periods.Ramified.Landing.FullPull.Gap.TimeGap.all_last
#check Periods.RadialSum.TracePair.Deform.prime_positive
#check Periods.RadialSum.TracePair.Deform.full_gap
#check Periods.RadialSum.TracePair.Deform.no_short_response
#check Periods.RadialSum.TracePair.Deform.scaled_eq
#check Periods.RadialSum.TracePair.Deform.edge_nonzero
#check Periods.RadialSum.TracePair.Deform.scaled_limit
#check Periods.RadialSum.TracePair.Deform.index_moments
#check Periods.RadialSum.TracePair.Deform.finite_response
#check Periods.RadialSum.TracePair.Deform.first_limit
#check Periods.RadialSum.TracePair.Deform.band_limit
#check Periods.RadialSum.TracePair.Deform.every_offset
#check Periods.Parapuzzle.measurable_indicator_comp_invFunOn
#check Periods.Parapuzzle.curveModulus_quad_le_two_mul_of_double_lift
#check Periods.Parapuzzle.curveModulus_iter_quad_le_two_mul_of_double_lift
#check Periods.Parapuzzle.zero_not_mem_iter_yoccozPrincipalPiece
#check Periods.Parapuzzle.grotzsch_yoccozPrincipalAnnulus_split
#check Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_modulus
#check Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_outer_subannulus_modulus
#check Periods.Parapuzzle.two_mul_outer_add_image_inner_le_two_mul_succ
#check Periods.Parapuzzle.hasDerivAt_invFunOn_of_open_holomorphic_inj
#check Periods.Parapuzzle.curveModulus_iter_quad_le_two_mul_of_open_inj
#check Periods.Parapuzzle.two_mul_outer_add_image_inner_le_two_mul_succ_of_open_inj
#check Periods.Parapuzzle.stdModulus_sq_le_two_mul_curveModulus_roundAnnulus
#check Periods.Parapuzzle.pos_curveModulus_pullback_quad_of_ball_containment
#check Periods.Parapuzzle.pos_curveModulus_yoccozPrincipalAnnulus_of_diam_le
#check Periods.RadialSum.TracePair.Deform.all_moments
#check Periods.RadialSum.TracePair.Deform.rational_response
#check Periods.RadialSum.TracePair.Deform.analytic_response
#check Periods.RadialSum.TracePair.Deform.response_one
#check Periods.RadialSum.TracePair.Deform.axis_evaluation
#check Periods.RadialSum.TracePair.Deform.prime_error
#check Periods.RadialSum.TracePair.Deform.selected_tendsto
#check Periods.RadialSum.TracePair.Deform.moment_gap
#check Periods.RadialSum.TracePair.Deform.axis_limit
#check Periods.RadialSum.TracePair.Deform.no_short_moments
#check Periods.Surgery.WholeProduct.obstruction
#check Periods.Surgery.WholeProduct.coverage
#check Periods.Surgery.WholeProduct.critical_obstruction
#check Periods.Surgery.WholeProduct.critical_coverage
#check Periods.Surgery.AdaptiveProduct.marked
#check Periods.Surgery.AdaptiveProduct.obstruction
#check Periods.Surgery.AdaptiveProduct.coverage
#check Periods.Surgery.MovingProduct.obstruction
#check Periods.Surgery.MovingProduct.coverage
#check Periods.Renorm.Visits.LocalCubic.neighbors
#check Periods.Renorm.Visits.LocalCubic.gap
#check Periods.Renorm.Visits.LocalCubic.room
#check Periods.Renorm.Visits.LocalCubic.Failure.length
#check Periods.Renorm.Visits.LocalCubic.Failure.factor
#check Periods.Renorm.Visits.LocalCubic.Failure.short_bound
#check Periods.Renorm.Visits.LocalCubic.Failure.impossible
#check Periods.Renorm.Visits.LocalCubic.corrected
#check Periods.Renorm.Visits.LocalCubic.lower
#check Periods.Renorm.Visits.LocalCubic.returns
#check Periods.Renorm.Visits.LocalCubic.early
#check Periods.Renorm.Visits.LocalCubic.fraction
#check Periods.Renorm.Visits.LocalCubic.initial
#check Periods.Renorm.Visits.LocalCubic.retained
#check Periods.Renorm.Visits.LocalCubic.window
#check Periods.Renorm.Visits.LocalCubic.repeated
#check Periods.Renorm.Visits.LocalCubic.weak
#check Periods.Renorm.Visits.LocalCubic.gains
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.pinch
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.core
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.trap
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.escape
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.low_disks
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.low_both
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.relative
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.alternative
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.radial
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.log_bound
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.control
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.speed_bound
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.injective
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.through
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.uniform
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.reached
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.both
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.least
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.range
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.common
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.weak
#check Periods.Renorm.Visits.Rescaling.Span.SuffixTube.gains
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.located
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.Hit.order
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.Hit.separates
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.injective
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.Hit.rate
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.sweep
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.weak
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.spacing
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.square
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.window
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.coverage
#check Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.Hit.transfer
#check Periods.Ramified.Landing.FullPull.Gap.ReverseMoment.contact
#check Periods.Ramified.Landing.FullPull.Gap.ReverseMoment.fits
#check Periods.Ramified.Landing.FullPull.Gap.ReverseMoment.angle
#check Periods.Ramified.Landing.FullPull.Gap.ReverseMoment.window
#check Periods.Surgery.InnerBridge.slope
#check Periods.Surgery.InnerBridge.many
#check Periods.Surgery.InnerBridge.coverage
#check Periods.Surgery.PrefixPacking.uniform
#check Periods.Surgery.PrefixPacking.fibers
#check Periods.Surgery.PrefixPacking.count
#check Periods.Surgery.PrefixPacking.shift
#check Periods.Surgery.PrefixPacking.fast
#check Periods.Surgery.PrefixPacking.obstruction
#check Periods.Surgery.PrefixPacking.coverage
#check Periods.RadialSum.TracePair.Rotation.row_degree
#check Periods.RadialSum.TracePair.Rotation.sequence_degree
#check Periods.RadialSum.TracePair.Rotation.finite_sum
#check Periods.RadialSum.TracePair.Rotation.determined
#check Periods.RadialSum.TracePair.Rotation.inverse_evaluation
#check Periods.RadialSum.TracePair.Rotation.inverse_rational
#check Periods.RadialSum.TracePair.Rotation.positive_evaluation
#check Periods.RadialSum.TracePair.Rotation.positive_rational
#check Periods.RadialSum.TracePair.Rotation.all_moments
#check Periods.RadialSum.TracePair.Rotation.rational_moment
#check Periods.RadialSum.TracePair.Rotation.selected_area
#check Periods.RadialSum.TracePair.Rotation.selected_unweighted
#check Periods.Parapuzzle.four_mul_diam_sq_mul_curveModulus_le_volume
#check Periods.Parapuzzle.volume_mul_curveModulus_le_pi_div_four_mul_volume
#check Periods.Parapuzzle.iInter_closure_eq_singleton_of_tendsto_curveModulus
#check Periods.Parapuzzle.iInter_closure_yoccozPrincipalPiece_eq_singleton_of_noncentral
#check Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_noncentral_modulus
#check Periods.Parapuzzle.volume_eq_zero_of_parapuzzle_modulus_and_density
#check Periods.Parapuzzle.stdModulus_le_curveModulus_enclosing
#check Periods.Parapuzzle.curveModulus_le_deg_mul_of_holomorphic_pullback
#check Periods.Parapuzzle.curveModulus_le_two_mul_of_double_lift
#check Periods.Parapuzzle.curveModulus_quad_le_two_mul
#check Periods.Parapuzzle.curveModulus_quad_iter_le_pow_mul
#check Periods.Parapuzzle.curveModulus_roundAnnulus_eq_stdModulus
#check Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_noncentral
#check Periods.Parapuzzle.parapuzzlePiece_laminar
#check Periods.Parapuzzle.shrinks_of_iInter_closure_eq_singleton
#check Periods.Parapuzzle.volume_eq_zero_of_uniform_parapuzzle_density
#check Periods.Surgery.ShiftBridge.bridge
#check Periods.Surgery.ShiftBridge.ReturnAt.core
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.pair
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.fast
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.transfer
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.forced
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.spread
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.covers
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.onto
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.select
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.disks
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.word
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.orbit
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.separated
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.fixed_pair
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.fixed
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.one_step
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.iterate
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.protect
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.shield_later
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.cap_window
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.Criterion.multiples
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.multiples
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.coverage
#check Periods.Renorm.Visits.Rescaling.Span.Crowd.large
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.movement
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.reached
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.offset
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.control
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.small
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.multiples
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.coverage
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.advance
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.delay
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.advance_set
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.cutoff
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.shrinking
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.prior
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.prior_ir
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.prior_coverage
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.count
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.counts
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.count_coverage
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.terminal
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.both
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.simultaneous
#check Periods.Renorm.Visits.Rescaling.Span.Retreat.families
#check Periods.Ramified.Landing.FullPull.Gap.Chronology.debit
#check Periods.Ramified.Landing.FullPull.Gap.Chronology.late
#check Periods.Ramified.Landing.FullPull.Gap.Chronology.truncated
#check Periods.Ramified.Landing.FullPull.Gap.Chronology.before
#check Periods.Ramified.Landing.FullPull.Gap.Chronology.local_sum
#check Periods.Ramified.Landing.FullPull.Gap.Chronology.last
#check Periods.Ramified.Landing.FullPull.Gap.Chronology.last_coverage
#check Periods.Ramified.Landing.FullPull.Gap.Chronology.relative
#check Periods.Ramified.Landing.FullPull.Gap.Chronology.relative_coverage
#check Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.Spacing.radius
#check Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.Spacing.interval
#check Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.Spacing.pair
#check Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.Spacing.merge
#check Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.collapse
#check Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.one
#check Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.chart
#check Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.one_sum
#check Periods.Surgery.Blocks.control
#check Periods.Surgery.Blocks.derivative
#check Periods.Surgery.Blocks.forced
#check Periods.Surgery.Blocks.bounded
#check Periods.Surgery.Windows.select
#check Periods.Surgery.Windows.contacts
#check Periods.Surgery.Windows.many
#check Periods.Surgery.Windows.coverage
#check Periods.Surgery.Windows.old
#check Periods.Surgery.Twice.gap
#check Periods.Surgery.Twice.old
#check Periods.Surgery.Twice.coverage
#check Periods.RadialSum.TracePair.Chebyshev.power
#check Periods.RadialSum.TracePair.Chebyshev.fast
#check Periods.RadialSum.TracePair.Chebyshev.formula
#check Periods.RadialSum.TracePair.Chebyshev.divisor_bound
#check Periods.RadialSum.TracePair.Chebyshev.rates
#check Periods.RadialSum.TracePair.Chebyshev.first_endpoint
#check Periods.RadialSum.TracePair.Chebyshev.product
#check Periods.RadialSum.TracePair.Chebyshev.sum_logs
#check Periods.RadialSum.TracePair.Chebyshev.all
#check Periods.RadialSum.TracePair.Chebyshev.roots_product
#check Periods.RadialSum.TracePair.Chebyshev.first_product
#check Periods.RadialSum.TracePair.Rotation.atom
#check Periods.RadialSum.TracePair.Rotation.rigid
#check Periods.RadialSum.TracePair.Rotation.kernel_axis
#check Periods.RadialSum.TracePair.Rotation.absolute
#check Periods.RadialSum.TracePair.Rotation.group_area
#check Periods.RadialSum.TracePair.Rotation.group_unweighted
#check Periods.RadialSum.TracePair.Rotation.inverse_series
#check Periods.RadialSum.TracePair.Rotation.row_toggle
#check Periods.RadialSum.TracePair.Rotation.cancel
#check Periods.RadialSum.TracePair.Rotation.finite
#check Periods.RadialSum.TracePair.Rotation.group_sum
#check Periods.RadialSum.TracePair.Rotation.inverse_support
#check Periods.RadialSum.TracePair.Rotation.finitely_many
#check Periods.RadialSum.TracePair.Rotation.inverse_square
#check Periods.Renorm.Visits.Rescaling.Span.Factor.terminal
#check Periods.Renorm.Visits.Rescaling.Span.Factor.choose
#check Periods.Renorm.Visits.Rescaling.Span.Factor.remove
#check Periods.Renorm.Visits.Rescaling.Span.Factor.across
#check Periods.Renorm.Visits.Rescaling.Span.Factor.prefix_bound
#check Periods.Renorm.Visits.Rescaling.Span.Factor.multiple
#check Periods.Renorm.Visits.Rescaling.Span.Factor.contact
#check Periods.Renorm.Visits.Rescaling.Span.Factor.excluded
#check Periods.Renorm.Visits.Rescaling.Span.Factor.coverage
#check Periods.Renorm.Visits.Rescaling.Span.Passage.price
#check Periods.Renorm.Visits.Rescaling.Span.Passage.initial
#check Periods.Renorm.Visits.Rescaling.Span.Passage.transport
#check Periods.Renorm.Visits.Rescaling.Span.Passage.prepend
#check Periods.Renorm.Visits.Rescaling.Span.Passage.chain
#check Periods.Renorm.Visits.Rescaling.Span.Passage.enlarge
#check Periods.Renorm.Visits.Rescaling.Span.Passage.shorter
#check Periods.Renorm.Visits.Rescaling.Span.Passage.short_mesh
#check Periods.Renorm.Visits.Rescaling.Span.Passage.projections
#check Periods.Renorm.Visits.Rescaling.Span.ClusterPath.shell
#check Periods.Renorm.Visits.Rescaling.Span.ClusterPath.crossing
#check Periods.Renorm.Visits.Rescaling.Span.ClusterPath.far
#check Periods.Renorm.Visits.Rescaling.Span.ClusterPath.earlier
#check Periods.Renorm.Visits.Rescaling.Span.ClusterPath.roots
#check Periods.Renorm.Visits.Rescaling.Span.ClusterPath.surrounds
#check Periods.Renorm.Visits.Rescaling.Span.ClusterPath.exit_path
#check Periods.Renorm.Visits.Rescaling.Span.ClusterPath.nearest
#check Periods.Renorm.Visits.Rescaling.Span.ClusterPath.coverage
#check Periods.Ramified.Landing.FullPull.Gap.Subperiod.reflection
#check Periods.Ramified.Landing.FullPull.Gap.Subperiod.short
#check Periods.Ramified.Landing.FullPull.Gap.Subperiod.witness
#check Periods.Ramified.Landing.FullPull.Gap.Subperiod.window
#check Periods.Ramified.Landing.FullPull.Gap.Subperiod.coverage
#check Periods.Ramified.Landing.FullPull.Gap.Subperiod.exponential
#check Periods.Ramified.Landing.FullPull.Gap.Subperiod.exponential_coverage
#check Periods.Ramified.Landing.FullPull.Gap.Subperiod.radii
#check Periods.Ramified.Landing.FullPull.Gap.Subperiod.radii_coverage
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.Domain.fold
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.reflected
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.powered
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.uniform
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.forced
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.mixed
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.cost
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.growth
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.coverage
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.burden
#check Periods.Ramified.Landing.FullPull.Gap.FoldScale.tail_coverage
#check Periods.Surgery.OneBranch.injection
#check Periods.Surgery.OneBranch.prescribed
#check Periods.Surgery.OneBranch.test
#check Periods.Surgery.SingleDeep.pair
#check Periods.Surgery.SingleDeep.pair_coverage
#check Periods.RadialSum.TracePair.Moving.power_eq
#check Periods.RadialSum.TracePair.Moving.eliminant_near
#check Periods.RadialSum.TracePair.Moving.degree
#check Periods.RadialSum.TracePair.Moving.finite_exceptions
#check Periods.RadialSum.TracePair.Moving.mark_deriv
#check Periods.RadialSum.TracePair.Moving.first_deriv
#check Periods.RadialSum.TracePair.Moving.form_eq
#check Periods.RadialSum.TracePair.Moving.flux_mean
#check Periods.RadialSum.TracePair.Moving.period_integral
#check Periods.RadialSum.TracePair.Moving.unweighted
#check Periods.RadialSum.TracePair.Exterior.multiplier
#check Periods.RadialSum.TracePair.Exterior.sharp
#check Periods.RadialSum.TracePair.Exterior.term_bound
#check Periods.RadialSum.TracePair.Exterior.at_two
#check Periods.RadialSum.TracePair.Exterior.formula
#check Periods.RadialSum.TracePair.Exterior.expansion
#check Periods.RadialSum.TracePair.Exterior.square_mean
#check Periods.RadialSum.TracePair.Product.homothety
#check Periods.RadialSum.TracePair.Product.finite
#check Periods.RadialSum.TracePair.Product.measure
#check Periods.RadialSum.TracePair.Product.unweighted
#check Periods.RadialSum.TracePair.Product.stabilizes
#check Periods.RadialSum.TracePair.Product.moment_formula
#check Periods.Renorm.Visits.Rescaling.Span.Branch.radius
#check Periods.Renorm.Visits.Rescaling.Span.Circuit.exact_period
#check Periods.Renorm.Visits.Rescaling.Span.Circuit.deep
#check Periods.Renorm.Visits.Rescaling.Span.Circuit.excluded
#check Periods.Renorm.Visits.Rescaling.Span.Circuit.enlarge
#check Periods.Renorm.Visits.Rescaling.Span.Circuit.shorter
#check Periods.Renorm.Visits.Rescaling.Span.Circuit.short_mesh
#check Periods.Renorm.Visits.Rescaling.Span.Circuit.multiples
#check Periods.Renorm.Visits.Rescaling.Span.Barrier.reach
#check Periods.Renorm.Visits.Rescaling.Span.Barrier.stable
#check Periods.Renorm.Visits.Rescaling.Span.Barrier.remainder
#check Periods.Renorm.Visits.Rescaling.Span.Barrier.contact
#check Periods.Ramified.Landing.FullPull.Gap.PhaseFlat.quiet
#check Periods.Ramified.Landing.FullPull.Gap.PhaseFlat.interior
#check Periods.Ramified.Landing.FullPull.Gap.PhaseTube.ordering
#check Periods.Ramified.Landing.FullPull.Gap.PhaseTube.derivative
#check Periods.Ramified.Landing.FullPull.Gap.PhaseTube.injective
#check Periods.Ramified.Landing.FullPull.Gap.PhaseTube.isolated
#check Periods.Ramified.Landing.FullPull.Gap.PhaseTube.shielded_slope
#check Periods.Ramified.Landing.FullPull.Gap.PhaseTube.quiet
#check Periods.Ramified.Landing.FullPull.Gap.PhaseTube.coverage
#check Periods.Ramified.Landing.FullPull.Gap.PhaseHull.all_earlier
#check Periods.Ramified.Landing.FullPull.Gap.PhaseHull.inside
#check Periods.Ramified.Landing.FullPull.Gap.PhaseHull.window
#check Periods.Ramified.Landing.FullPull.Gap.PhaseHull.projections
#check Periods.Ramified.Landing.FullPull.Gap.PhaseHull.coverage
#check Periods.Surgery.Younger.contact
#check Periods.Surgery.Younger.coverage
#check Periods.Surgery.Cascade.family
#check Periods.Surgery.Cascade.injective
#check Periods.Surgery.Cascade.single_period
#check Periods.Surgery.Cascade.two
#check Periods.Surgery.FiniteSheet.coverage
#check Periods.Surgery.FiniteSheet.crowd
#check Periods.RadialSum.LogMean.Common.powers
#check Periods.RadialSum.LogMean.Common.exact_rows
#check Periods.RadialSum.LogMean.Common.row_bound
#check Periods.RadialSum.LogMean.Common.response
#check Periods.RadialSum.LogMean.Common.arithmetic
#check Periods.RadialSum.LogMean.Common.rational_endpoint
#check Periods.RadialSum.LogMean.Common.reciprocal
#check Periods.RadialSum.LogMean.Common.square
#check Periods.RadialSum.LogMean.Common.rotations
#check Periods.RadialSum.LogMean.Common.rotation_rational
#check Periods.RadialSum.LogMean.Common.contacts
#check Periods.RadialSum.LogMean.Common.incoming_sum
#check Periods.RadialSum.LogMean.Common.rational_incoming
#check Periods.RadialSum.LogMean.Common.reciprocal_incoming
#check Periods.RadialSum.LogMean.Common.weight_limit
#check Periods.RadialSum.LogMean.Common.damped_limit
#check Periods.RadialSum.LogMean.Common.reciprocal_limit
#check Periods.RadialSum.LogMean.Common.reciprocal_obstruction
#check Periods.RadialSum.LogMean.Common.energy_sum
#check Periods.RadialSum.LogMean.Common.energy_rational
#check Periods.RadialSum.LogMean.Common.dirichlet
#check Periods.RadialSum.LogMean.Common.reciprocal_norm
#check Periods.Renorm.Visits.Rescaling.Span.Signed.Isolated.predict
#check Periods.Renorm.Visits.Rescaling.Span.Signed.Budget.derivative
#check Periods.Renorm.Visits.Rescaling.Span.Signed.samples
#check Periods.Renorm.Visits.Rescaling.Span.Powers.multiples
#check Periods.Renorm.Visits.Rescaling.Span.Powers.approximate
#check Periods.Renorm.Visits.Rescaling.Span.Powers.boundary
#check Periods.Renorm.Visits.Rescaling.Span.Motion.encloses
#check Periods.Renorm.Visits.Rescaling.Span.Motion.capture
#check Periods.Renorm.Visits.Rescaling.Span.Motion.interior
#check Periods.Renorm.Visits.Rescaling.Span.Motion.away
#check Periods.Renorm.Visits.Rescaling.Span.Motion.rigidity
#check Periods.RadialSum.TracePair.Project.unweighted_residues
#check Periods.RadialSum.TracePair.Project.selected_residue
#check Periods.RadialSum.TracePair.Offset.all_higher
#check Periods.RadialSum.TracePair.Offset.endpoint
#check Periods.RadialSum.TracePair.Offset.adjacent_endpoint
#check Periods.RadialSum.TracePair.RealPole.summed
#check Periods.RadialSum.TracePair.RealPole.weighted
#check Periods.Ramified.Landing.FullPull.Gap.RootRing.injective
#check Periods.Ramified.Landing.FullPull.Gap.RootRing.Rate.terminal
#check Periods.Ramified.Landing.FullPull.Gap.RootRing.Exterior.cut
#check Periods.Ramified.Landing.FullPull.Gap.RootRing.short_or_large
#check Periods.Ramified.Landing.FullPull.Gap.RootRing.ordered
#check Periods.Ramified.Landing.FullPull.Gap.RootRing.Suffix.uniform
#check Periods.Surgery.TwoScale.coverage
#check Periods.Surgery.TwoScale.obstruction
#check Periods.Surgery.Pressure.Test.estimate
#check Periods.Surgery.Pressure.dilution
#check Periods.Surgery.Pressure.multiples
#check Periods.Surgery.Pressure.multiple_coverage
#check Periods.RadialSum.TracePair.Project.finite
#check Periods.Renorm.Visits.Rescaling.Span.Tracks.disk
#check Periods.Renorm.Visits.Rescaling.Span.Nearest.tracked
#check Periods.Renorm.Visits.Rescaling.Span.Nearest.dynamic
#check Periods.Renorm.Visits.Rescaling.Span.split_jacobian
#check Periods.Renorm.Visits.Rescaling.Span.initial_comparison
#check Periods.Renorm.Visits.Rescaling.Span.matched_avoid
#check Periods.Renorm.Visits.Rescaling.Span.avoided_samples
#check Periods.Renorm.Visits.Rescaling.Span.terminal_floor
#check Periods.Renorm.Visits.Rescaling.Span.reciprocal_slope
#check Periods.Renorm.Visits.Rescaling.Span.free_slope
#check Periods.Renorm.Visits.Rescaling.Span.Nearest.free_dynamic
#check Periods.Renorm.Visits.Rescaling.Span.free_crossed
#check Periods.Renorm.Visits.Rescaling.Span.free_unbounded
#check Periods.Renorm.Visits.Rescaling.Span.free_coverage
#check Periods.Renorm.Visits.Rescaling.Span.free_drop
#check Periods.Renorm.Visits.Rescaling.Span.shadow_product
#check Periods.Renorm.Visits.Rescaling.Span.free_window
#check Periods.Renorm.Visits.Rescaling.Span.product_samples
#check Periods.Renorm.Visits.Rescaling.Span.product_test
#check Periods.Renorm.Visits.Rescaling.Span.root_time
#check Periods.Renorm.Visits.Rescaling.Span.critical_time
#check Periods.Renorm.Visits.Rescaling.Span.logarithmic_samples
#check Periods.Ramified.Landing.FullPull.Gap.Rotor.parabolic
#check Periods.Ramified.Landing.FullPull.Gap.Coupled.period
#check Periods.Surgery.RayProduct.local_estimate
#check Periods.Surgery.RayProduct.coverage
#check Periods.Surgery.RayProduct.growing
#check Periods.RadialSum.LogMean.Post.Inverted.all_reciprocals
#check Periods.RadialSum.LogMean.Post.Laurent.all_negative_powers
#check Periods.RadialSum.LogMean.Post.Laurent.quotient
#check Periods.RadialSum.TracePair.Split.unweighted
#check Periods.RadialSum.TracePair.Project.amount_eq
#check Periods.RadialSum.TracePair.Project.total
#check Periods.RadialSum.TracePair.Project.unweighted
#check Periods.Surgery.Parabola.nearest_area
#check Periods.Surgery.Parabola.coverage
#check Periods.Renorm.Visits.Rescaling.VisitsAtScale.absolute
#check Periods.Renorm.Visits.Rescaling.VisitsAtScale.simultaneous
#check Periods.Renorm.Visits.Rescaling.Growth.clear_nearby
#check Periods.Renorm.Visits.Rescaling.Growth.weighted_floor
#check Periods.Renorm.Visits.Rescaling.Growth.cubic_extend
#check Periods.Renorm.Visits.Rescaling.Growth.cubic_inj
#check Periods.Renorm.Visits.Rescaling.Growth.weighted_contact
#check Periods.Renorm.Visits.Rescaling.Growth.weighted_coverage
#check Periods.Renorm.Visits.Rescaling.Growth.weighted_window
#check Periods.Renorm.Visits.Rescaling.Growth.weighted_window_coverage
#check Periods.Renorm.Visits.Rescaling.Span.split
#check Periods.Renorm.Visits.Rescaling.Span.block
#check Periods.Renorm.Visits.Rescaling.Span.drop
#check Periods.Renorm.Visits.Rescaling.Span.before
#check Periods.Renorm.Visits.Rescaling.Span.logarithmic
#check Periods.Renorm.Visits.Rescaling.Span.shielded_samples
#check Periods.Renorm.Visits.Rescaling.Span.length
#check Periods.Renorm.Visits.Rescaling.Span.slow_windows
#check Periods.Renorm.Visits.Rescaling.Span.long_coverage
#check Periods.Ramified.Landing.FullPull.Gap.nested
#check Periods.Ramified.Landing.FullPull.Gap.Local.select
#check Periods.Ramified.Landing.FullPull.Gap.Local.relative
#check Periods.Surgery.Edge.location
#check Periods.Surgery.Edge.chain
#check Periods.Surgery.Companion.alternative
#check Periods.Surgery.Angular.obstruction
#check Periods.Surgery.Energy.mode_chart
#check Periods.RadialSum.LogMean.Post.all_displacements
#check Periods.RadialSum.LogMean.Post.all_ratios
#check Periods.RadialSum.LogMean.Post.Potential.all_tip_ratios
#check Periods.RadialSum.TracePair.Split.real_iff
#check Periods.RadialSum.TracePair.Split.distinguish
#check Periods.RadialSum.TracePair.Split.powers_eq
#check Periods.Renorm.Visits.Rescaling.Growth.coherent_lifts
#check Periods.Renorm.Visits.Rescaling.Growth.contact_path
#check Periods.Renorm.Visits.Rescaling.Growth.along
#check Periods.Renorm.Visits.Rescaling.Growth.tube_floor
#check Periods.Renorm.Visits.Rescaling.Growth.tube_inj
#check Periods.Renorm.Visits.Rescaling.Growth.clear_at_record
#check Periods.Renorm.Visits.Rescaling.Growth.record_contact
#check Periods.Renorm.Visits.Rescaling.shifted_coverage
#check Periods.Renorm.Visits.Rescaling.Margins.lower_after_gain
#check Periods.Renorm.Visits.Rescaling.Margins.backward
#check Periods.Renorm.Visits.Rescaling.record_window
#check Periods.Renorm.Visits.Rescaling.window_coverage
#check Periods.Ramified.Landing.FullPull.Gap.guided_samples
#check Periods.Ramified.Landing.FullPull.Gap.Guided.opening
#check Periods.Ramified.Landing.FullPull.Gap.Guided.root_area
#check Periods.Ramified.Landing.FullPull.Gap.controlled
#check Periods.Surgery.Double.location
#check Periods.Surgery.Double.contact
#check Periods.Surgery.Layer.signed
#check Periods.Surgery.Layer.obstruction
#check Periods.RadialSum.LogMean.Cubic.area
#check Periods.RadialSum.LogMean.Cubic.unweighted
#check Periods.Renorm.Visits.Rescaling.Growth.Normalized.slope
#check Periods.Renorm.Visits.Rescaling.Growth.extend
#check Periods.Renorm.Visits.Rescaling.Growth.Grid.rectangle
#check Periods.Renorm.Visits.Rescaling.Growth.corridor
#check Periods.Renorm.Visits.Rescaling.Growth.path
#check Periods.Renorm.Visits.Rescaling.Growth.connected
#check Periods.Ramified.Landing.FullPull.Gap.at_record
#check Periods.Ramified.Landing.FullPull.Gap.uniform
#check Periods.Ramified.Landing.FullPull.Gap.not_missing
#check Periods.Ramified.Landing.FullPull.Gap.uniform_pairs
#check Periods.Ramified.Landing.FullPull.Gap.pairs
#check Periods.Ramified.Landing.FullPull.Gap.coverage_of_no_pairs
#check Periods.Surgery.Shield.period_bound
#check Periods.Surgery.Shield.absolute
#check Periods.RadialSum.LogMean.Gap.laurent_sum
#check Periods.RadialSum.LogMean.Variance.unweighted
#check Periods.Renorm.Visits.Rescaling.Two.accelerates
#check Periods.Renorm.Visits.Rescaling.acceleration
#check Periods.Renorm.Visits.Rescaling.quiet
#check Periods.Renorm.Visits.Rescaling.block_coverage
#check Periods.Renorm.Visits.Rescaling.TwoMinima.deep
#check Periods.Renorm.Visits.Rescaling.middle_times
#check Periods.Renorm.Visits.Rescaling.half_coverage
#check Periods.Renorm.Visits.Rescaling.entry_piece
#check Periods.Renorm.Visits.Rescaling.final_visits
#check Periods.Renorm.Visits.Rescaling.final_visits_coverage
#check Periods.Ramified.Landing.FullPull.Gap.rapid
#check Periods.Surgery.Flow.period_bound
#check Periods.Surgery.Capture.tail
#check Periods.RadialSum.LogMean.unweighted_sum
#check Periods.RadialSum.LogMean.double_sum
#check Periods.RadialSum.LogMean.lens_unweighted_sum
#check Periods.Renorm.Visits.Rescaling.critical_trace
#check Periods.Renorm.Visits.Rescaling.divides
#check Periods.Renorm.Visits.Rescaling.repeated_coverage
#check Periods.Renorm.Visits.Rescaling.disk_clear
#check Periods.Renorm.Visits.Rescaling.two_minima
#check Periods.Renorm.Visits.Rescaling.TwoMinima.first
#check Periods.Renorm.Visits.Rescaling.TwoMinima.split
#check Periods.Renorm.Visits.Rescaling.early_collision
#check Periods.Renorm.Visits.Rescaling.separated_coverage
#check Periods.Ramified.Landing.FullPull.Gap.entry_inverse
#check Periods.Ramified.Landing.FullPull.Gap.first_return
#check Periods.Surgery.Horizon.center
#check Periods.Surgery.Horizon.coverage
#check Periods.RadialSum.TracePair.Means.critical_mean
#check Periods.RadialSum.TracePair.Means.period_error
#check Periods.RadialSum.TracePair.Means.full_not_hypergeometric
#check Periods.RadialSum.TracePair.Means.diagonal_not_hypergeometric
#check Periods.Renorm.Visits.Rescaling.NearPair.centered
#check Periods.Renorm.Visits.Rescaling.Terminal.isolated
#check Periods.Renorm.Visits.Rescaling.ordered
#check Periods.Renorm.Visits.Rescaling.Two.ratio
#check Periods.Ramified.Landing.FullPull.Barrier.separates
#check Periods.Ramified.Landing.FullPull.Missing.level_rims
#check Periods.Surgery.Approach.dichotomy
#check Periods.Surgery.Approach.half
#check Periods.Surgery.Crowd.Selected.chart
#check Periods.RadialSum.TracePair.coefficients_rational
#check Periods.RadialSum.TracePair.root_peak
#check Periods.RadialSum.TracePair.Arithmetic.radial_ratio
#check Periods.RadialSum.Tip.variances
#check Periods.Parapuzzle.exists_boundedHolomorphicMotion_exteriorAnnulus
#check Periods.Parapuzzle.mapsTo_iterate_yoccozPrincipalPiece
#check Periods.Renorm.Visits.Rescaling.forced
#check Periods.Renorm.Visits.Rescaling.Branch.compare
#check Periods.Renorm.Visits.Rescaling.products
#check Periods.Renorm.Visits.Rescaling.product_coverage
#check Periods.Ramified.Landing.FullPull.Missing.bands
#check Periods.Ramified.Landing.FullPull.Missing.overlap
#check Periods.Surgery.Barrier.coverage
#check Periods.Surgery.Circuit.multiplier
#check Periods.Surgery.Circuit.away
#check Periods.RadialSum.Affine.Flow.lag_unweighted
#check Periods.RadialSum.Affine.Flow.lag_approximation
#check Periods.RadialSum.Tip.channel_zero
#check Periods.Parapuzzle.lambda_lemma_boundedMotion
#check Periods.Parapuzzle.mapsTo_quad_iter_yoccozPiece
#check Periods.Parapuzzle.null_of_CPhPa1_parapuzzle_chain
#check Periods.Quasiconformal.exceptional_null_iff_infiniteReturns_null_of_straightening
#check Periods.Renorm.Recurrence.Fatou.residual_eq_recurrent
#check Periods.Renorm.Recurrence.Fatou.interior_recurrent
#check Periods.Renorm.Recurrence.Fatou.core_iff
#check Periods.Renorm.Recurrence.Fatou.interior_core_eq
#check Periods.exceptional_eq_core
#check Periods.exceptional_null_split
#check Periods.Renorm.Recurrence.nonrecurrent_null
#check Periods.RadialSum.shell_one_recurrence
#check Periods.RadialSum.velocity_moment_critical
#check Periods.RadialSum.velocity_conj_moment_vanish
#check Periods.Distortion.match_all
#check Periods.Distortion.spatial_mean
#check Periods.Distortion.unrestricted
#check Periods.Distortion.mean_coverage
#check Periods.Distortion.whole_identity
#check Periods.Distortion.whole_record
#check Periods.Renorm.Recurrence.Fatou.on_julia
#check Periods.Renorm.Recurrence.Fatou.nonrecurrent_null
#check Periods.Renorm.Recurrence.Fatou.area_recurrence
#check Periods.Renorm.Recurrence.Fatou.quantitative
#check Periods.Renorm.Recurrence.Fatou.ample
#check Periods.Ramified.Landing.FullPull.Missing.level_early
#check Periods.Ramified.Landing.FullPull.coverage_of_early_gap
#check Periods.Surgery.Terminal.recurrent_passages
#check Periods.RadialSum.Affine.finite_part
#check Periods.RadialSum.Affine.unweighted
#check Periods.RadialSum.Affine.cubic_defect
#check Periods.RadialSum.Affine.corrected_sum
#check Rigidity.Segment.Inverse.Chain.stop_at
#check Periods.Distortion.finite_zero
#check Periods.Distortion.two_graphs
#check Periods.Distortion.sign_count
#check Periods.Distortion.window_count
#check Periods.Distortion.forced_neighbors
#check Periods.Distortion.orbit_product
#check Periods.Distortion.gain_bound
#check Periods.Distortion.gain_coverage
#check Periods.Surgery.Detector.certified_charts
#check Periods.Surgery.Detector.certified_coverage
#check Periods.Ramified.Landing.FullPull.Missing.product
#check Rigidity.Segment.Inverse.bound
#check Periods.RadialSum.unweighted_explicit
#check Periods.RadialSum.Spectrum.unweighted
#check Periods.RadialSum.Spectrum.below_test
#check Periods.RadialSum.Spectrum.unweighted_sup
#print axioms Periods.Distortion.Regular.area
#print axioms Periods.Distortion.Payment.threshold
#print axioms Periods.Distortion.Payment.area_threshold
#print axioms Periods.Distortion.logarithmic
#print axioms Periods.Distortion.decay
#print axioms Periods.Distortion.decay_radius
#print axioms Periods.Distortion.small_cost
#print axioms Periods.Distortion.critical_rim
#print axioms Periods.Distortion.charged_coverage
#print axioms Periods.Distortion.gap
#print axioms Periods.Surgery.available
#print axioms Periods.Surgery.allowances
#print axioms Periods.Surgery.fractional
#print axioms Periods.Ramified.Landing.FullPull.failure_cases
#print axioms Periods.Ramified.Landing.FullPull.coverage_of_level_gap
#print axioms Periods.RadialSum.prime
#print axioms Periods.RadialSum.sample_cancellation
#print axioms Periods.RadialSum.unweighted_roots
#print axioms Periods.RadialSum.algebraic
#print axioms Periods.Surgery.RootFloor.wide_speed
#print axioms Periods.Surgery.RootFloor.wide_products
#print axioms Periods.Surgery.RootFloor.wide_failure
#print axioms Periods.Surgery.RootFloor.wide_separation
#print axioms Periods.Surgery.RootFloor.closest_drop
#print axioms Periods.Surgery.RootFloor.root_input
#print axioms Periods.Surgery.RootFloor.isolated_drop
#print axioms Periods.Surgery.RootFloor.drop_disk
#print axioms Periods.Surgery.RootFloor.drop_return
#print axioms Periods.Surgery.RootFloor.power_drop
#print axioms Periods.Surgery.RootFloor.drop_obstruction
#print axioms Periods.RadialSum.Weighted.Band.refinement_test
#print axioms Periods.RadialSum.Weighted.Band.refinement_candidates
#print axioms Periods.Surgery.RootFloor.cubic_chain
#print axioms Periods.Surgery.RootFloor.record_disk
#print axioms Periods.Surgery.RootFloor.record_drop
#print axioms Periods.Surgery.RootFloor.record_slope
#print axioms Periods.Surgery.RootFloor.record_component
#print axioms Periods.Surgery.RootFloor.record_coverage
#print axioms Periods.Surgery.RootFloor.low_drop_coverage
#print axioms Periods.Surgery.RootFloor.sublevel_bound
#print axioms Periods.Surgery.RootFloor.moving_disk
#print axioms Periods.Surgery.RootFloor.disk_speed
#print axioms Periods.Surgery.RootFloor.disk_inside
#print axioms Periods.Surgery.RootFloor.slope_combine
#print axioms Periods.Surgery.RootFloor.logarithmic_gain
#print axioms Periods.Surgery.RootFloor.drop_transfer
#print axioms Periods.Surgery.RootFloor.drop_coverage
#print axioms Periods.Surgery.RootFloor.drop_limit
#print axioms Periods.Surgery.RootFloor.shorten_mass
#print axioms Periods.Surgery.RootFloor.second_mass
#print axioms Periods.Surgery.RootFloor.either_mass
#print axioms Periods.Surgery.RootFloor.first_mass
#print axioms Periods.Surgery.RootFloor.moving_sum
#print axioms Periods.Surgery.RootFloor.sublevel_zero
#print axioms Periods.Surgery.RootFloor.spatial_sum
#print axioms Periods.Surgery.RootFloor.moving_error
#print axioms Periods.Surgery.RootFloor.inverse_scale
#print axioms Periods.Surgery.RootFloor.find_center
#print axioms Periods.Surgery.RootFloor.center_gain
#print axioms Periods.Surgery.RootFloor.clear_gain
#print axioms Periods.Surgery.RootFloor.earlier_root
#print axioms Periods.Surgery.RootFloor.spatial_coverage
#print axioms Periods.Surgery.RootFloor.spatial_limit
#print axioms Periods.Surgery.RootFloor.entry_mass
#print axioms Periods.Surgery.RootFloor.entry_price
#print axioms Periods.Surgery.RootFloor.entry_count
#print axioms Periods.Surgery.RootFloor.scaled_deriv
#print axioms Periods.Surgery.RootFloor.quotient_error
#print axioms Periods.Surgery.RootFloor.ratio_shift
#print axioms Periods.Surgery.RootFloor.shifted_ratio
#print axioms Periods.Surgery.RootFloor.matched_ratios
#print axioms Periods.Surgery.RootFloor.tail_sum
#print axioms Periods.Surgery.RootFloor.tail_norm
#print axioms Periods.Surgery.RootFloor.tail_error
#print axioms Periods.Surgery.RootFloor.matched_mass
#print axioms Periods.Surgery.RootFloor.transported
#print axioms Periods.Surgery.RootFloor.before_mass
#print axioms Periods.Surgery.RootFloor.before_peak
#print axioms Periods.Surgery.RootFloor.local_window
#print axioms Periods.Surgery.RootFloor.mass_window
#print axioms Periods.Surgery.RootFloor.peak_window
#print axioms Periods.Surgery.RootFloor.resume
#print axioms Periods.Surgery.RootFloor.final_linear
#print axioms Periods.Surgery.RootFloor.late_reciprocal
#print axioms Periods.Surgery.RootFloor.late_lift
#print axioms Periods.Surgery.RootFloor.late_budget
#print axioms Periods.Surgery.RootFloor.late_peak
#print axioms Periods.Surgery.RootFloor.first_near
#print axioms Periods.Surgery.RootFloor.localized
#print axioms Periods.Surgery.RootFloor.annular_total
#print axioms Periods.Surgery.RootFloor.separate_lift
#print axioms Periods.Surgery.RootFloor.cluster_gap
#print axioms Periods.Surgery.RootFloor.weights_parts
#print axioms Periods.Surgery.RootFloor.branch_window
#print axioms Periods.Surgery.RootFloor.gap_cost
#print axioms Periods.Surgery.RootFloor.delay_mass
#print axioms Periods.Surgery.RootFloor.after_clear
#print axioms Periods.Surgery.RootFloor.first_entry
#print axioms Periods.Surgery.RootFloor.entry_floor
#print axioms Periods.Surgery.RootFloor.marked_peak
#print axioms Periods.Surgery.RootFloor.earlier_count
#print axioms Periods.Surgery.RootFloor.precritical_small
#print axioms Periods.Surgery.RootFloor.precritical_floor
#print axioms Periods.Surgery.RootFloor.peak
#print axioms Periods.Surgery.RootFloor.escape_distance
#print axioms Periods.Surgery.RootFloor.countable_distance
#print axioms Periods.Surgery.RootFloor.short_step
#print axioms Periods.Surgery.RootFloor.derivative_next
#print axioms Periods.Surgery.RootFloor.factor_loss
#print axioms Periods.Surgery.RootFloor.derivative_lift
#print axioms Periods.Surgery.RootFloor.derivative_near
#print axioms Periods.Surgery.RootFloor.polydisk
#print axioms Periods.Surgery.RootFloor.bend_step
#print axioms Periods.Surgery.RootFloor.inverse_motion
#print axioms Periods.Surgery.RootFloor.partial_motion
#print axioms Periods.Surgery.RootFloor.bend_bound
#print axioms Periods.Surgery.RootFloor.swing_bound
#print axioms Periods.Surgery.RootFloor.family_change
#print axioms Periods.Surgery.RootFloor.bend_disk
#print axioms Periods.Surgery.RootFloor.signed_change
#print axioms Periods.Surgery.RootFloor.sample_change
#print axioms Periods.Surgery.RootFloor.phase_change
#print axioms Periods.Surgery.RootFloor.sample
#print axioms Periods.Surgery.RootFloor.Sample.mass
#print axioms Periods.Surgery.RootFloor.Sample.occupation
#print axioms Periods.Surgery.RootFloor.RootBound.mass
#print axioms Periods.Surgery.RootFloor.RootBound.moment
#print axioms Periods.Surgery.RootFloor.RootBound.high
#print axioms Periods.Surgery.RootFloor.RootBound.deep
#print axioms Periods.Surgery.RootFloor.Below.root
#print axioms Periods.Surgery.RootFloor.single
#print axioms Periods.Surgery.RootFloor.coverage
#print axioms Periods.Surgery.RootFloor.parameter_floor
#print axioms Periods.Surgery.RootFloor.half_disk
#print axioms Periods.Surgery.RootFloor.upper_value
#print axioms Periods.Surgery.RootFloor.shield_disk
#print axioms Periods.Surgery.RootFloor.near_square
#print axioms Periods.Surgery.RootFloor.paired_square
#print axioms Periods.Surgery.RootFloor.paired_derivatives
#print axioms Periods.Surgery.RootFloor.reaction
#print axioms Periods.Surgery.RootFloor.paired_sums
#print axioms Periods.Surgery.RootFloor.response_coverage
#print axioms Periods.Surgery.RootFloor.segment_mass
#print axioms Periods.Surgery.RootFloor.separation
#print axioms Periods.Surgery.RootFloor.divergent
#print axioms Periods.Surgery.RootFloor.long_sample
#print axioms Periods.Surgery.RootFloor.terminal
#print axioms Periods.Surgery.RootFloor.Sample.complete
#print axioms Periods.Surgery.RootFloor.small_share
#print axioms Periods.Surgery.RootFloor.near_value
#print axioms Periods.Surgery.RootFloor.critical_in_orbit
#print axioms Periods.Surgery.RootFloor.unique_tail
#print axioms Periods.Surgery.RootFloor.unique_next
#print axioms Periods.Surgery.RootFloor.Light.forward
#print axioms Periods.Surgery.RootFloor.postcritical
#print axioms Periods.Surgery.RootFloor.Light.backward
#print axioms Periods.Surgery.RootFloor.Light.pull
#print axioms Periods.Surgery.RootFloor.orbit_relation
#print axioms Periods.Surgery.RootFloor.descend
#print axioms Periods.Surgery.RootFloor.advance
#print axioms Periods.Surgery.RootFloor.endpoint
#print axioms Periods.Surgery.RootFloor.orbit_endpoint
#print axioms Periods.Surgery.RootFloor.transport
#print axioms Periods.Surgery.RootFloor.precritical
#print axioms Periods.Surgery.RootFloor.distance_compare
#print axioms Periods.Surgery.RootFloor.polynomial_compare
#print axioms Periods.Surgery.RootFloor.low_compare
#print axioms Periods.Surgery.RootFloor.branch_lift
#print axioms Periods.Surgery.RootFloor.branch_gap
#print axioms Periods.Surgery.RootFloor.branch_prefix
#print axioms Periods.Surgery.RootFloor.branch_factor
#print axioms Periods.Surgery.RootFloor.speed_gap
#print axioms Periods.Surgery.RootFloor.initial_control
#print axioms Periods.Surgery.RootFloor.first_large
#print axioms Periods.Surgery.RootFloor.parts
#print axioms Periods.Surgery.RootFloor.combine
#print axioms Periods.Surgery.RootFloor.uniform_total
#print axioms Periods.Surgery.RootFloor.separate_values
#print axioms Periods.Surgery.RootFloor.simultaneous
#print axioms Periods.Surgery.RootFloor.lift_weight
#print axioms Periods.Surgery.RootFloor.center_weight
#print axioms Periods.Surgery.RootFloor.weight_compare
#print axioms Periods.Surgery.RootFloor.direction
#print axioms Periods.Surgery.RootFloor.little
#print axioms Periods.Surgery.RootFloor.toward
#print axioms Periods.Surgery.RootFloor.retain
#print axioms Periods.Surgery.RootFloor.local_variation
#print axioms Periods.Surgery.RootFloor.partial_piece
#print axioms Periods.Surgery.RootFloor.two_bounds
#print axioms Periods.Surgery.RootFloor.linear_step
#print axioms Periods.Surgery.RootFloor.accumulated
#print axioms Periods.Surgery.RootFloor.cancellation
#print axioms Periods.Surgery.RootFloor.logarithmic_compare
#print axioms Periods.Surgery.RootFloor.noncancellation
#print axioms Periods.RadialSum.Weighted.Band.expanded_test
#print axioms Periods.RadialSum.Weighted.Band.expanded_candidates
#print axioms Periods.Renorm.Envelope.DiameterGrowth.span_bound
#print axioms Periods.Renorm.Envelope.DiameterGrowth.tangent
#print axioms Periods.Renorm.Envelope.DiameterGrowth.coarse
#print axioms Periods.Renorm.Envelope.DiameterGrowth.fine
#print axioms Periods.Renorm.Envelope.DiameterGrowth.frequency
#print axioms Periods.Renorm.Envelope.DiameterGrowth.product
#print axioms Periods.Renorm.Envelope.DiameterGrowth.full_turn
#print axioms Periods.Renorm.Envelope.DiameterGrowth.cycle
#print axioms Periods.Renorm.Envelope.DiameterGrowth.iterate_cycles
#print axioms Periods.Renorm.Envelope.DiameterGrowth.finite_test
#print axioms Periods.Renorm.Envelope.DiameterGrowth.slow
#print axioms Periods.Renorm.Envelope.DiameterGrowth.from_mean
#print axioms Periods.Renorm.Envelope.DiameterGrowth.projection
#print axioms Periods.Renorm.Envelope.DiameterGrowth.successive
#print axioms Periods.Renorm.Envelope.DiameterGrowth.spread
#print axioms Periods.Renorm.Envelope.DiameterGrowth.blocks
#print axioms Periods.Renorm.Envelope.DiameterGrowth.multiply
#print axioms Periods.Renorm.Envelope.DiameterGrowth.powers
#print axioms Periods.Renorm.Envelope.DiameterGrowth.infrequent
#print axioms Periods.Renorm.Envelope.DiameterGrowth.remove_class
#print axioms Periods.Renorm.Envelope.DiameterGrowth.two_classes
#print axioms Periods.Renorm.Envelope.DiameterGrowth.Many.refine
#print axioms Periods.Renorm.Envelope.DiameterGrowth.BranchTile.fork
#print axioms Periods.Renorm.Envelope.DiameterGrowth.BranchTile.separate
#print axioms Periods.Renorm.Envelope.DiameterGrowth.nested_size
#print axioms Periods.Renorm.Envelope.DiameterGrowth.BranchTile.survives
#print axioms Periods.Renorm.Envelope.DiameterGrowth.core_aperiodic
#print axioms Periods.Renorm.Envelope.DiameterGrowth.BranchTile.wandering
#print axioms Periods.Renorm.Envelope.DiameterGrowth.family_at
#print axioms Periods.Renorm.Envelope.DiameterGrowth.alternative
#print axioms Periods.Renorm.Envelope.DiameterGrowth.same_label
#print axioms Periods.Renorm.Envelope.DiameterGrowth.full_wrap
#print axioms Periods.Renorm.Envelope.DiameterGrowth.BranchTile.component
#print axioms Periods.Renorm.Envelope.DiameterGrowth.uncountable
#print axioms Periods.Renorm.Envelope.DiameterGrowth.countable_slow
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.tile_clearance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.large_fraction
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.tile_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.share_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.most_large
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.many_wandering
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.countable_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.terminal_lift
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.last_root
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.long_zeros
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.after_drop
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.collapse
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.remaining_time
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.first_clearance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.later_clearance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.either_clearance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.either_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.small_steps
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.pass_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.signed_passes
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.exclude_blocks
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.block
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.budget
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.growing
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.upper_slope
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Repeated.distance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.repeated
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fixed_repeated
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weighted_near_base
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_near_base
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.last_near_base
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.before_drop
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_weak
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.align
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.earlier_drop
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Earlier.short_pair
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.sparse_coverage
#print axioms Periods.RadialSum.Weighted.Band.nearby_test
#print axioms Periods.RadialSum.Weighted.Band.nearby_candidates
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.blocked_orbit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_cost
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.omitted_origin
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_stretch
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.slope_compare
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.near_origin
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.orbit_floor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.output_slope
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.upper_compare
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_window
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.compare_visits
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_near
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inverse_alive
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.phase_cap
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fraction_portion
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.controlled_drop
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_copy
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.either_copy
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.copy_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.stable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.NearWeak.self
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.NearWeak.mono
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.trace_near
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fixed_near
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.move_match
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.square_close
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weighted_near
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_near
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.initial_floor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.transfer_shield
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Quiet.shrink
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.last_near
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.reserve
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.cap_passes
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.common_drop
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.test_count
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.entry
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.list_drop
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.list_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.log_upper
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.trade
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.product
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.slope_floor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.last_comparable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.size
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.travel
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.price
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.smaller
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.full_travel
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Compensation.free
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.expensive_trace
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.root_growth
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weak_window
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.window
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.window_coverage
#print axioms Periods.RadialSum.InventoryExtended.checks
#print axioms Periods.RadialSum.InventoryExtended.correct
#print axioms Periods.RadialSum.InventoryExtended.exact_card
#print axioms Periods.RadialSum.InventoryExtended.block_card
#print axioms Periods.RadialSum.InventoryExtended.total_count
#print axioms Periods.RadialSum.Weighted.Band.extended_test
#print axioms Periods.RadialSum.Weighted.Band.extended_candidates
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.shared
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.family
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.exterior
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.neutral_rate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.variation
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.GuardedLag.phase_flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.roots
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.separate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.room
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.signs
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.guarded
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.shifted
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.rate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Matching.quiet
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fixed_mark
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weighted_quiet
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_quiet
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.last_quiet
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.quiet_coverage
#print axioms Periods.RadialSum.Inventory.checks
#print axioms Periods.RadialSum.Inventory.correct
#print axioms Periods.RadialSum.Inventory.exact_card
#print axioms Periods.RadialSum.Inventory.block_card
#print axioms Periods.RadialSum.Inventory.total_count
#print axioms Periods.RadialSum.Weighted.Band.inventory_test
#print axioms Periods.RadialSum.Weighted.Band.inventory_candidates
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.first_disk
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_cluster
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_branch
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.log_record
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.peak
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.peak_before
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.drop_or_peak
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.remote
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Peak.mono
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.fast_peak
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.peak_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.power_separation
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.vacant
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.vacant_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.eventual_band
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.band_far
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.band_power
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.bad.occupied
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.after_occupied
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.member
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.bounded_count
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.count_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.tally_le
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.tally_step
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.slow_tally
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.sparse
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Scale.sparse_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.pulls_close
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.trace_root
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.delay
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Turn.nonzero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.scaled_turn
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.safe_radius
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.first_spec
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.common_time
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.forward
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.forward_scale
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.preceding
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.protection
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.spacing
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.spaced
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.coalesce
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.stay
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.root_forces
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.early_root
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.large_mass
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.mass_geometric
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.forward_growth
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.two_sided
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.forward_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.regular
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.inside_ball
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.replace_limit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.select_zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.balanced_floor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.turn
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Turn.repeat_fixed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Turn.repeat_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.choose_turn
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.buffer
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.root_near
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.root_repels
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.Buffer.lift
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.weak_zeros
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.comparable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.follow
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.shadow
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.all_velocity
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn.uniform_flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.portions
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.active
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.margins
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.access
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.distance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.Portion.uniform
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.fraction_floor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.hit_size
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.room
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.alive
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.graft
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.ancestor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.weak
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.slice
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.sum_windows
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.SumWindow.shortest
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.backward
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.short_drop
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.logarithmic
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.early_strong
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.subexponential
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.rate_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.interval_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.target_near
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.nearby_root
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.boundary_zeros
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.compact_zeros
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.path_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.price
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.active
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.traces_close
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.logs
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.path_of_traces
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.road
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.access
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.distance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.uniform
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.larger
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.cut
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.windows
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.recurring
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.windows_coverage
#print axioms Periods.RadialSum.Weighted.Band.descendant_test
#print axioms Periods.RadialSum.Weighted.Band.descendant_candidates
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.keep_close_core
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.clear_extra
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.deep_zeros
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.full_family
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.no_contraction_inside
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.exterior_slope
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.exterior_derivative
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.limit_rate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.rate_gap_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.mobile_zeros
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.no_contraction
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.power_disk
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.neutral_power
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.neutral_rate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.neutral_rate_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_ceiling
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.model_limit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.slope_limit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.neutral_slope
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.bounded_landing
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.tame_all
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.moving_landing_all
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.long_price
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.long_free
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.long_lift
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.level_free
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.run_pull
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.keep_close
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.near_pull
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.close_pair
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.approach_flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.step_control
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.nearby_hits
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.short_approach
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.interior_ring
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.exit_clear
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.first_exit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.common_exits
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.replace_endpoint
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.common_approach
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.always_approach
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.revisit_flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.revisit_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.strong_velocity_flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.strong_velocity_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.retain_distance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.second_distance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.gain_coverage
#print axioms Periods.RadialSum.Weighted.Band.exact_four
#print axioms Periods.RadialSum.Weighted.Band.four_error
#print axioms Periods.RadialSum.Weighted.Band.floor_from_four
#print axioms Periods.RadialSum.Weighted.Band.four_test
#print axioms Periods.RadialSum.Weighted.Band.four_candidates
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.sustained
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.intercept
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stable_tube
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stable_cost
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.first_at_meeting
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.meeting_score
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.sample_price
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.affordable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.sample_limit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.circle_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.relative_limit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.expanding_flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.expanding_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.velocity_flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.velocity_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.moved_separation
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.lag_omits
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.relative_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.relative_box
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.normal_lag
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.visible
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.precritical_distance
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_analytic
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_shift
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.ratio_base
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.preserve
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.preserve_many
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.parameter_lags
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.distance_lower
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.parameter_window
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.parameter_multiple
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.target
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.compare_target
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.simultaneous
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.landing_zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.phase_step
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Landing.move
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.landable_zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.target_neighborhood
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.target_plane
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.keep_hole
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.many_landings
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stretch_of_slope
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Stretch.injective
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stretch_of_injective
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.univalent_lag
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Stretch.back
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Stretch.pull
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.bring_inside
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.stretch_lag
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.land_fixed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.tame
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.comparable_of_disk
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.slow_at_lag
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.retain
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.mobile_of_slow
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.moving_landing
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.chart_net
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.duration_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.join_prior
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.turn
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.backward_step
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.backward_run
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Capped.chart
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.safe_run
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.no_fast
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.scarcity_all
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.everywhere
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.one_point
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.opposite_times
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.reversible_open
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.no_residual
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.residual_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.displaced_loss
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.offset
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.disjoint_future
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.account_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.account_step
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.lift_displaced
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.forward_mark
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.all_points
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.residual_continuum
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.uniform_repetition
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.test_point_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.root_inside
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.last_root
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.last_future
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.same_prior
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.move_last
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.last_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.return_cap
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.local_separate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.anchors_countable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.exceptions_countable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.no_early
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.count_between
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.scarcity
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.constrained
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.frequency_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.forced_visits
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.position_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.prefix_floor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_focus
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_obstruction
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_lifts
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_continuum
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_trails
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trial_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.stop_root
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.trail.stop
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.transfer_visit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.many.actual_count
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.actual_trails
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.block_cap
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.narrow
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.retrace_of_cap
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.actual_repetition
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.critical_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.packing
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.independent
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.sufficient
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.countable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.uniform
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Works.lift
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Works.first
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.descent
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.continuum_trails
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.inverse_ceiling
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.derivative_band
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.coverage
#print axioms Passage.contact
#print axioms Passage.strip
#print axioms Passage.jump
#print axioms Passage.laurent
#print axioms Passage.progression
#print axioms Passage.factor_difference
#print axioms Passage.area_upper
#print axioms Passage.gap_frequently
#print axioms Passage.no_cubic_decay
#print axioms Passage.third_moment
#print axioms Passage.radial_test
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.forward
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.opposite
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.transfer
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.no_identity
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.difference
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.apart_identity
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.separate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.finite
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.no_barrier
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.continuum
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.heavy_of_cost
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.heavy_inverse
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.simultaneous
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.obstruction
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.density
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Continuation.sample
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.necessary_data
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.PathBarrier.backtrack
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.priced
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.setup
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.fixed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.interior_obstruction
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.shield
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.price
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.cut
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.through
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.crowded_of
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.crowded.many_lags
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.PathBarrier.dichotomy
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.level.subset
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.level.measurable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.level.rounds_of
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.sparse_inverse
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.skip
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.add
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.thin
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.thin
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.nonsingular
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.omitted
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.hole
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.rim
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter.mem
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter.apart
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.total.painted
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.sparse.paint
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.of_total
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Segment.inverse
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.interior_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.start
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.center
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.inside
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.cut
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.misses
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.BranchAt.up
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.by_gaps
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter.post
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Encounter.both
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.survives
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.lives.reindex
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.lives.mono
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.boundary_blocked
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Barrier
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.Barrier.weaken
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.necessary
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate.stays
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate.missed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate.lower
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate.recurrent
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.gate_exists
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.limiting
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.outside
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.remains.mono
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.paths
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.PathBarrier
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.PathBarrier.weaken
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.account
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Survivor.count
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Law.incompatible
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.obstruction_data
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.landed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.obstruction
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.segment_subset
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.extend
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.interior_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.track
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.transport
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.pull
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.hit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.lift
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.size
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.Flow.weaken
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.start_spread
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.Flow.spread
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.Test
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.conflict
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.timed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.destination
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.motion
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.small_image
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.Flow
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.necessary
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.firstOut.eq
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.depart
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.transfer
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.route
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.shell
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.control
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.mass
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.point_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.repeat_avoid
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.forbidden
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.one
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Delivery.no_loop
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.local_count
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.includes
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.mask_analytic
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.pair
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.add
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.sub
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.scalar
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Clears.sum
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.scalar
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.column
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.center
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.first
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Controlled.second
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.controlled_before
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.far
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.avoids
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.positive
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.compare
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.maximum
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Trace.interior
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.protect
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.isolate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.compact_control
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.no_protected
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.peak
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.peaks
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.obstruct
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.estimate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Bound.eq
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.prefix_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Law.collision
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Law.speed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.Law.cluster
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Polar.interior_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.lands.subset
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.opened
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.lands.fast
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.obstruction
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.short_contact
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.frontier_excluded
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.partial_limit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.Wall.reindex
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.wall_of_visible
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.witness
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.force
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.access_of_no_wall
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.necessary
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.interior_necessary
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.Wall.lag
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.expands
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.outermost
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.collar_compact
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.collar_mem
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.filled_if
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.repelling
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.filled.move
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.shifted_reach
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.entry
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.shrink
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.inverse
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.compare
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.narrow
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.nearby
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.ordered.links
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.central_scale
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.central
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.quad_small
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.from_zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.fold
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.visits_near
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.early
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.isolated_ordered
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.all_isolated
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.all_repelling
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.Wall.not_thin
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.thin_ball
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.collect
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.no_wall
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.lag_deriv
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.necessary_neutral
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.collision_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Reach.interior_neutral
#print axioms Periods.RadialSum.Weighted.Zeros.measured
#print axioms Periods.RadialSum.Weighted.Zeros.layer3
#print axioms Periods.RadialSum.Weighted.Zeros.layer4
#print axioms Periods.RadialSum.Weighted.Zeros.layer5
#print axioms Periods.RadialSum.Weighted.Zeros.layer6
#print axioms Periods.RadialSum.Weighted.Zeros.layer7
#print axioms Periods.RadialSum.Weighted.Zeros.layer8
#print axioms Periods.RadialSum.Weighted.Zeros.corrections
#print axioms Periods.RadialSum.Weighted.Zeros.negative_sum
#print axioms Periods.RadialSum.Weighted.Zeros.common_mass
#print axioms Periods.RadialSum.Weighted.Zeros.dominant
#print axioms Periods.RadialSum.Weighted.Zeros.Solution.unique
#print axioms Periods.RadialSum.Weighted.Zeros.at_most_two
#print axioms Periods.RadialSum.Weighted.Zeros.simple
#print axioms Periods.RadialSum.Weighted.Zeros.agrees
#print axioms Periods.RadialSum.Weighted.Zeros.two_simple
#print axioms Periods.RadialSum.Weighted.Zeros.no_local_fraction
#print axioms Periods.RadialSum.Weighted.Zeros.no_polynomial
#print axioms Periods.RadialSum.Weighted.Zeros.formula
#print axioms Periods.RadialSum.Weighted.Zeros.high
#print axioms Periods.RadialSum.Weighted.Zeros.low
#print axioms Periods.RadialSum.Weighted.Zeros.concentrated
#print axioms Periods.RadialSum.Weighted.Zeros.proposed
#print axioms Periods.RadialSum.Weighted.Zeros.exclude
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.lift_point
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.small_disk
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.univalent_return
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.derivative_floor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.branch
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.sharp_compare
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.monotone
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.escape
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.annulus
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.retarget
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.fixed_spacing
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.short_shallow
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.shallow_shadow
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_fine
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.deep_inside
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Fine.after
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Fine.deep
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.focus
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Focused.annuli
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.isolated
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_focus
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_deep
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_not_closed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.lift_lag
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.transfer_disk
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.extra_disks
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.lag_clear
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.longer
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.trial_clear
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.shield_of_disk
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.forced_depth
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.forced_exit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.instability
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.limit_unstable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Unstable.no_linearization
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Unstable.multiplier
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Unstable.univalent
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.lag_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.analytic_limit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Focused.indices
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.forward
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Focused.limit
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.LocalReturn.restrict_deep
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.interior_action
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.relative_shift
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.repeat_gap
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.shifted
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.reduction
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.subsequent
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.subsequent_count
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.spacing
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.horizon
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.select
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.trial_horizon
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.same_domain
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.extend
#print axioms Periods.RadialSum.Candidate.Grid.Blocks.Fast.accepted
#print axioms Periods.RadialSum.Candidate.Grid.Blocks.Fast.run_sound
#print axioms Periods.RadialSum.Candidate.Grid.Blocks.Fast.unite
#print axioms Periods.RadialSum.Weighted.Band.certify
#print axioms Periods.RadialSum.Weighted.Band.account
#print axioms Periods.RadialSum.Weighted.Band.divisible
#print axioms Periods.RadialSum.Weighted.Band.layer
#print axioms Periods.RadialSum.Weighted.Band.first_pair
#print axioms Periods.RadialSum.Weighted.Band.complement
#print axioms Periods.RadialSum.Weighted.Band.verified
#print axioms Periods.RadialSum.Weighted.Band.attracting_floor
#print axioms Periods.RadialSum.Weighted.Band.positive_before_four
#print axioms Periods.RadialSum.Weighted.Band.negative_once
#print axioms Periods.RadialSum.Weighted.Band.negative_four
#print axioms Periods.RadialSum.Weighted.Band.positive_eight
#print axioms Periods.RadialSum.Weighted.Band.positive_remainder
#print axioms Periods.RadialSum.Weighted.Band.both_proposals
#print axioms Periods.RadialSum.Weighted.Band.obstruction
#print axioms Periods.RadialSum.Weighted.Band.no_short_denominator
#print axioms Periods.RadialSum.Weighted.Band.no_two_ratios
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.compact_window
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.frontier_uncovered
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.regions_access
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.regions_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_regions
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.loose_separated
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.uncovered_closed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ends.trim
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.ends_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_ends
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.follows
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.common_lag
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.impossible
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.no_two
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.no_pattern
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.first_floor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.pole_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.local_part
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.zero_cost
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.uniform_cost
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.earlier
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.cross
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.detect_pair
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.charge_gap
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.incompatible
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.separate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Hit.extract
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Successive.stable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.exclude
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.shells_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.disconnected_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.omits_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Marked.reduce
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.marked_shells
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.marked_disconnected
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.isolated_count
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.Alone.focus
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.pattern_test
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.pattern_shells
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Duo.pattern_disconnected
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Access.mono
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Via.access
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.cut_open
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.surround
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.detours
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.bypass
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.exterior_connected
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.add_countable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.encircle
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.post_closed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.clear_compact
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.flat_exclusion
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.separate_outside
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.blocked_contact
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.blocked_countable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.regular_extension
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.thin_frontier
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.near_eventually
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.near_subset
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.disconnected_exclusion
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.near_access
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.disconnected_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_disconnected
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Region.contacts
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Region.blocked_finite
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Region.propagate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Encloses.extend
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.region
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.remove
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.encloses
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.initial_eventually
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.initial_subset
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.regular
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Shells.access
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.initial_countable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.shells_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_shells
#print axioms Periods.RadialSum.Weighted.contacts
#print axioms Periods.RadialSum.Weighted.slopes
#print axioms Periods.RadialSum.Weighted.balances
#print axioms Periods.RadialSum.Weighted.modified
#print axioms Periods.RadialSum.Weighted.weighted_radial
#print axioms Periods.RadialSum.Weighted.compatible_iff
#print axioms Periods.RadialSum.Weighted.dyadic
#print axioms Periods.RadialSum.Weighted.radial_formula
#print axioms Periods.RadialSum.Weighted.pieces_step
#print axioms Periods.RadialSum.Weighted.inflow
#print axioms Periods.RadialSum.Weighted.coefficient
#print axioms Periods.RadialSum.Weighted.change_continuous
#print axioms Periods.RadialSum.Weighted.twice_area
#print axioms Periods.RadialSum.Weighted.eight_area
#print axioms Periods.RadialSum.Weighted.second_upper
#print axioms Periods.RadialSum.Weighted.first_two
#print axioms Periods.RadialSum.Weighted.necessary
#print axioms Periods.RadialSum.Weighted.nonlinear
#print axioms Periods.RadialSum.Weighted.affine_lower
#print axioms Periods.RadialSum.Weighted.strict_secant
#print axioms Periods.RadialSum.Weighted.margin
#print axioms Periods.RadialSum.Weighted.remains_negative
#print axioms Periods.RadialSum.Weighted.unique_zero
#print axioms Periods.RadialSum.Weighted.either_unique
#print axioms Periods.RadialSum.Weighted.zero_radial
#print axioms Periods.RadialSum.Weighted.comparison_iff
#print axioms Periods.RadialSum.Weighted.unique_comparison
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.crosses_via
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.unobstructed_via
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.estimate_via
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.estimate_eq_via
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.prefix_estimate_via
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.collision_via
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.speed_via
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.cluster_via
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.separate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.initial
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.unlimited
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.no_identity
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.finite
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.finite_contacts
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.distances
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.short
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.promote
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.estimate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.hull
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.no_flat
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.all_times
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.gradual
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.rings
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.local_count
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.InteriorTrial.reduce
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.post_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.inside_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.extended_base
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.offset
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.complete
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.tail_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.tail_inside
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.eventually_via
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.trial_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.sparse_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.obstruction
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.screen
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.depth_rank
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.depth_countable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.shallow_countable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Screen.project
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.radial_size
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.deep_length
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.clear_radius
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.of_null
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.eventual_gap
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.select
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.omits_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.length_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_length
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.Duration.interior_dimension
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.LocalScale.quiet
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.local_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.interval
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.visible
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.boundary
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.compact_avoid
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.blocked
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.band
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.crosses
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.unobstructed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.estimate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.estimate_eq
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.velocity_estimate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.prefix_estimate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.weighted_charge
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.kernel_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.omit_analytic
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.detect
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.collision
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.floors
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.speed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.cluster
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Exchange.coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.envelope
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.estimate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.remainder
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.post
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.matrix
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.simple
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.double
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.velocity_estimate
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.charge_lower
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.detect
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.circle
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.collision
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.speed
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.cluster
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.terminal
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.power_floor
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.power_energy
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.power_cluster
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Moment.coverage
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.direct_value
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.dense_value
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.slope_bound
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.tangent
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.weighted_deriv
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.analytic_quotient
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.maximum
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.separation
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.uniform
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.derivative
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.control
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.spreads
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.forward
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.singular
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.forced_critical
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.values
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.six
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.exclude
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Branch.estimate
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.LimitPosts.regular_bound
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.LimitPosts.rank
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.LimitPosts.weak_step
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.post_rank
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.post_countable
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.explosion
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.Law.impossible
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.continuation
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.direct_zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.dense_zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.domain_count
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.marked
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Punctured.estimate
#print axioms Periods.RadialSum.Candidate.Grid.Blocks.high_packet
#print axioms Periods.RadialSum.Candidate.Grid.Blocks.low_packet
#print axioms Periods.RadialSum.Candidate.Grid.Blocks.low_sound
#print axioms Periods.RadialSum.Candidate.Parity.odd_certified
#print axioms Periods.RadialSum.Candidate.Parity.odd_total_positive
#print axioms Periods.RadialSum.Candidate.Parity.even_window
#print axioms Periods.RadialSum.Candidate.Parity.even_odd_target
#print axioms Periods.RadialSum.Candidate.Parity.even_rational_target
#print axioms Periods.RadialSum.Candidate.Four.Table.upper
#print axioms Periods.RadialSum.Candidate.Four.Table.fourth_deficit
#print axioms Periods.RadialSum.Candidate.Four.Table.other_if_window
#print axioms Periods.RadialSum.Candidate.Four.Table.tail_if_shift
#print axioms Periods.RadialSum.Candidate.Four.Table.profile_tail_if_odd
#print axioms Periods.Surgery.FlightPressure.Chart.visit_bound
#print axioms Periods.Surgery.FlightPressure.Chart.all_visits
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Barrier.zeros
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.Flow.plane
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.sheet_fills
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.sheet_clear
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.direct_zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.dense_zero
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.exclude
#print axioms Periods.Surgery.FlightPressure.Chart.Plane.estimate
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.Jet.exclude
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.control
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.bounds
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.exact_period
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.coverage
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.small
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.vanishing
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.floor
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.High.power
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.bounds
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.exact_period
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.threshold
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.coverage
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.shallow
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.Free.isolate
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.Free.depth
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.Free.Depth.frequency
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.ExteriorLift.Free.Depth.sequence
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.gain_cover
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.regular
#print axioms Periods.Ramified.Landing.FullPull.Timing.fast
#print axioms Periods.Ramified.Landing.FullPull.Timing.coverage
#print axioms Periods.Ramified.Landing.FullPull.Exterior.uniform
#print axioms Periods.Ramified.Landing.FullPull.Exterior.extended
#print axioms Periods.Ramified.Landing.FullPull.Exterior.Sweep.sweep
#print axioms Periods.Ramified.Landing.FullPull.Exterior.Sweep.shell
#print axioms Periods.Ramified.Landing.FullPull.Exterior.Sweep.exclude
#print axioms Periods.Surgery.VariableDisk.block
#print axioms Periods.Surgery.VariableDisk.descent
#print axioms Periods.Surgery.VariableDisk.low_gate
#print axioms Periods.Surgery.VariableDisk.fast_gate
#print axioms Periods.Surgery.TerminalPacking.distance
#print axioms Periods.Surgery.TerminalPacking.visits
#print axioms Periods.Surgery.TerminalPacking.energy
#print axioms Periods.Surgery.TerminalPacking.exact_period
#print axioms Periods.Surgery.TerminalPacking.coverage
#print axioms Periods.Surgery.TerminalPacking.low_coverage
#print axioms Periods.Surgery.TerminalPacking.shielded_energy
#print axioms Periods.Surgery.TerminalPacking.shielded_tail
#print axioms Periods.Surgery.MassClock.coverage
#print axioms Periods.Surgery.FlightPressure.saturate
#print axioms Periods.Surgery.FlightPressure.coefficients
#print axioms Periods.Surgery.FlightPressure.Chart.Return.vanish
#print axioms Periods.Surgery.FlightPressure.Chart.dispatch_disk
#print axioms Periods.Surgery.FlightResponse.dual
#print axioms Periods.RadialSum.Candidate.value
#print axioms Periods.RadialSum.Candidate.area_bounds
#print axioms Periods.RadialSum.Candidate.criterion
#print axioms Periods.RadialSum.Candidate.unique_shift
#print axioms Periods.RadialSum.Candidate.Swarm.valid
#print axioms Periods.RadialSum.Candidate.Swarm.form_value
#print axioms Periods.RadialSum.Candidate.Parity.valid
#print axioms Periods.RadialSum.Candidate.Parity.form_criterion
#print axioms Periods.RadialSum.Candidate.Parity.fits_iff
#print axioms Periods.RadialSum.Candidate.Parity.incompatible
#print axioms Periods.RadialSum.Candidate.Parity.no_profile
#print axioms Periods.RadialSum.Candidate.Parity.no_odd_sum
#print axioms Periods.RadialSum.Candidate.Parity.discrepancy_odd
#print axioms Periods.RadialSum.Candidate.Parity.even_if_shift
#print axioms Periods.RadialSum.Candidate.Orbit.Five.changes
#print axioms Periods.RadialSum.Candidate.Orbit.Quadratic.area
#print axioms Periods.RadialSum.Candidate.Grid.Adaptive.squared
#print axioms Periods.RadialSum.TracePair.Cut.Tube.unweighted
#print axioms Periods.RadialSum.TracePair.Cut.Whole.energy
#print axioms Periods.RadialSum.TracePair.Cut.ArcArea.initial
#print axioms Periods.RadialSum.TracePair.Cut.ArcArea.remainder
#print axioms Periods.RadialSum.TracePair.Cut.ArcArea.first
#print axioms Periods.RadialSum.TracePair.Cut.ArcArea.second
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.dominates_at
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.Tower.estimate
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.witness
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.tower
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Flight.sample
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.full
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.bounds
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.separated
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.isolate
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.deep
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.interpolate
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.saving
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.gain_test
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.coverage
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.obstruction
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.bounds
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.exponential
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.subpower
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Moment.floor
#print axioms Periods.Surgery.GainLag.variation
#print axioms Periods.Surgery.GainLag.towards_zero
#print axioms Periods.Surgery.GainLag.tagged
#print axioms Periods.Surgery.GainLag.away_null
#print axioms Periods.Surgery.GainLag.fall
#print axioms Periods.Surgery.RootFloor.bound
#print axioms Periods.Surgery.RootFloor.cross
#print axioms Periods.Surgery.RootFloor.initial
#print axioms Periods.Surgery.RootFloor.close
#print axioms Periods.Surgery.VariableDisk.no_disk
#print axioms Periods.Surgery.VariableDisk.count
#print axioms Periods.Surgery.VariableDisk.mass
#print axioms Periods.Surgery.VariableDisk.low_mass
#print axioms Periods.Surgery.VariableDisk.far
#print axioms Periods.Surgery.VariableDisk.crowd
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.shielded
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.short
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.strong_mass
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.concentration
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.weighted
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.marked_weighted
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.adapted
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.atomic
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.cluster
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.NearlyNeutral.atomic_coverage
#print axioms Periods.RadialSum.TracePair.Cusp.decay
#print axioms Periods.RadialSum.TracePair.Cusp.subtract
#print axioms Periods.RadialSum.TracePair.Cusp.finite_part
#print axioms Periods.RadialSum.TracePair.Cut.disk_area
#print axioms Periods.RadialSum.TracePair.Cut.branch_sum
#print axioms Periods.RadialSum.TracePair.Cut.signal_start
#print axioms Periods.RadialSum.TracePair.Cut.signal_end
#print axioms Periods.RadialSum.TracePair.Cut.error_bounds
#print axioms Periods.RadialSum.TracePair.Cut.uniform
#print axioms Periods.RadialSum.TracePair.Cut.inner_limit
#print axioms Periods.RadialSum.TracePair.Cut.outer_limit
#print axioms Periods.RadialSum.TracePair.Cut.increment
#print axioms Periods.Parapuzzle.cascade_returnTime_gt
#print axioms Periods.Parapuzzle.cv_modulus_add_prev_le_two_mul_succ_oddWinding
#print axioms Periods.Parapuzzle.cascade_univalent_cv_modulus_le
#print axioms Periods.Parapuzzle.cascade_top_modulus_add_prev_le_two_mul_succ
#print axioms Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_cv_aspect_ratio
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.uniform
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.residues
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.catalogue
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.family
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.cumulative
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.weak_rows
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.gain_rows
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.crowd
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.crowd_coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.Schedule.test
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.inverse
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.branch
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.nonattracting
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.component
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.common
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.patch
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.score_bound
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.exact_period
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.coverage
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.core_derivative
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.core_inj
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Lift.Window.inner_disk
#print axioms Periods.Surgery.LastDisk.bound
#print axioms Periods.Surgery.LastDisk.quiet
#print axioms Periods.Surgery.LastDisk.divergence
#print axioms Periods.Surgery.LastDisk.coverage
#print axioms Periods.Surgery.PeakTube.forced_large
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.encounter
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.middle
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Diameter.fork
#print axioms Periods.RadialSum.TracePair.Cusp.critical
#print axioms Periods.RadialSum.TracePair.Cusp.series
#print axioms Periods.RadialSum.TracePair.Cusp.summable_iff
#print axioms Periods.RadialSum.TracePair.Cusp.blowup
#print axioms Periods.RadialSum.TracePair.Cusp.combined_limit
#print axioms Periods.RadialSum.TracePair.Cusp.relative
#print axioms Periods.RadialSum.TracePair.Cusp.cardioid_limit
#print axioms Periods.RadialSum.TracePair.Cusp.evaluate
#print axioms Periods.RadialSum.TracePair.Cusp.parametric
#print axioms Periods.RadialSum.TracePair.Cusp.radical
#print axioms Periods.Parapuzzle.integral_holomorphic_comp_curve_eq_zero
#print axioms Periods.Parapuzzle.loopWind_comp_of_holomorphic_injOn
#print axioms Periods.Parapuzzle.loopWind_invFunOn_iter_quad_eq
#print axioms Periods.Parapuzzle.two_mul_outer_add_prev_annulus_le_two_mul_succ_oddWinding_closed
#print axioms Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_oddWinding_modulus
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Budget.subtract
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.signal
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.detect
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.compare
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.dominates
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Prefix.allowance
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Prefix.budget
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Prefix.partner
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Prefix.earlier
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Ratio.cost
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Ratio.partner
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Test.Ratio.ratios
#print axioms Periods.Surgery.EarlySplit.pair
#print axioms Periods.Surgery.EarlySplit.far
#print axioms Periods.Surgery.EarlySplit.matched
#print axioms Periods.Surgery.InitialTube.early
#print axioms Periods.Surgery.InitialTube.coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.cubic
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.wide
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Contact.encounter
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.alternative
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.gain
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.gain_paths
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.gain_spans
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.weak_spans
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Arc.spans_coverage
#print axioms Periods.RadialSum.TracePair.Endpoint.series_one
#print axioms Periods.RadialSum.TracePair.Endpoint.model_average
#print axioms Periods.RadialSum.TracePair.Endpoint.boundary
#print axioms Periods.RadialSum.TracePair.Endpoint.evaluation
#print axioms Periods.RadialSum.TracePair.Endpoint.finite
#print axioms Periods.RadialSum.TracePair.Compare.relative
#print axioms Periods.RadialSum.TracePair.Compare.transform_limit
#print axioms Periods.RadialSum.TracePair.Compare.fixed_limit
#print axioms Periods.RadialSum.TracePair.Compare.approaching
#print axioms Periods.RadialSum.TracePair.Saddle.actual_rate
#print axioms Periods.RadialSum.TracePair.Saddle.actual_log_rate
#print axioms Periods.Renorm.Visits.QuadTransfer.construct
#print axioms Periods.Renorm.Visits.QuadTransfer.Chain.variation
#print axioms Periods.Renorm.Visits.QuadTransfer.Chain.origin
#print axioms Periods.Renorm.Visits.QuadTransfer.Chain.transport
#print axioms Periods.Renorm.Visits.QuadTransfer.Chain.constant_term
#print axioms Periods.Renorm.Visits.QuadTransfer.Cutoff.Tube.budget
#print axioms Periods.Renorm.Visits.QuadTransfer.Cutoff.comparison
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.signal
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.growth
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.bounded_growth
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.stationary_growth
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Weight.even
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Weight.bounded
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Weight.fast
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Weight.proximity_test
#print axioms Periods.Renorm.Visits.QuadTransfer.Bands.Weight.boundary
#print axioms Periods.Parapuzzle.image_iter_quad_yoccozPiece
#print axioms Periods.Parapuzzle.exists_enclosingCurve_quad_zero_wind_no_enclosing_lift
#print axioms Periods.Parapuzzle.curveModulus_quad_oddWindingCurves_le_two_mul
#print axioms Periods.Parapuzzle.two_mul_outer_add_prev_annulus_le_two_mul_succ_of_odd_winding
#print axioms Periods.RadialSum.TracePair.Band.inner_limit
#print axioms Periods.RadialSum.TracePair.Band.exponential_limit
#print axioms Periods.RadialSum.TracePair.Disk.minimum_limit
#print axioms Periods.RadialSum.TracePair.Disk.obstruction
#print axioms Periods.RadialSum.TracePair.Disk.decay
#print axioms Periods.RadialSum.TracePair.Hyper.transform_limit
#print axioms Periods.RadialSum.TracePair.Hyper.approximation
#print axioms Periods.Surgery.ProductFlat.scaled
#print axioms Periods.Surgery.WideFlat.root_free
#print axioms Periods.Surgery.WideFlat.initial
#print axioms Periods.Surgery.WideFlat.weak
#print axioms Periods.Surgery.WideFlat.scaled
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.finite
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.inverse
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.matched
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Flat.local_floor
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.Branches.Power.Flat.root_or_hit
#print axioms Periods.RadialSum.TracePair.Inner.core_bound
#print axioms Periods.RadialSum.TracePair.Inner.core_limit
#print axioms Periods.RadialSum.TracePair.Inner.normalized_limit
#print axioms Periods.RadialSum.TracePair.Inner.sample_limit
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.move
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.laps
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.close
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.first
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.residue
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.count
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.two
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.no_pair
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.advance
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.injective
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.chart
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.transport
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.period_weight
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.pull_bound
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.distortion
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.round
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.omit_root
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.avoid
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.all_laps
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.separation
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.shielded
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.values
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.orbit
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.orbit_laps
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.power
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.depth
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.core
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.nearby
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.detect
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.distance
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.full
#print axioms Periods.Renorm.Visits.LocalCubic.Laps.twice
#print axioms Periods.Surgery.ProductLeap.inverse
#print axioms Periods.Surgery.ProductLeap.branch
#print axioms Periods.Surgery.ProductLeap.step
#print axioms Periods.Surgery.ProductLeap.scan
#print axioms Periods.Surgery.ProductLeap.record
#print axioms Periods.Surgery.ProductLeap.transfer
#print axioms Periods.Surgery.ProductLeap.alternative
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.Base
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.no_disk
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.empty
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.large
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.single
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.count
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Sweep.hole
#print axioms Periods.RadialSum.TracePair.Forward.inner_limit
#print axioms Periods.RadialSum.TracePair.Jump.marked_sum
#print axioms Periods.RadialSum.TracePair.Jump.exact_jump
#print axioms Periods.RadialSum.TracePair.Jump.log_over_total
#print axioms Periods.RadialSum.TracePair.Jump.ordinary_total
#print axioms Periods.RadialSum.TracePair.Jump.log_over_exact
#print axioms Periods.RadialSum.TracePair.Jump.ordinary_limit
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.entry
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.thin
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.absent
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.select
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.guided
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.uniform
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.twelve
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Factor.synchronized
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.pick
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.Safe.disk
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.equal_segment
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.segment_bound
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.neighbors
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.gap
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.corrected
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.lower
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.returns
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.parameter
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.floor
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.fraction
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.inner_inj
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.phase_inner
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.repeat_phase
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.laps
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.revisit
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.accumulated
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.contraction
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.away
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.Away.safe
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.Away.lower
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.Delayed.lower
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.delayed
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.walk
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.ratio
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.remainder
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.ceiling
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.enclosure
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.excluded
#print axioms Periods.Renorm.Visits.LocalCubic.Rate.coverage
#print axioms Periods.Surgery.ProductPath.obstruction
#print axioms Periods.Surgery.ProductPath.advance
#print axioms Periods.Surgery.HalfProduct.obstruction
#print axioms Periods.Surgery.HalfProduct.coverage
#print axioms Periods.Surgery.OptimalProduct.obstruction
#print axioms Periods.Surgery.OptimalProduct.alternative
#print axioms Periods.Surgery.ProductCopy.alternative
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.weak
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.uniform_on_disk
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.alternative
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.expand
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.circle
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.descend_interval
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.not_net
#print axioms Periods.Ramified.Landing.FullPull.Gap.RigidReturn.Extension.supply
#print axioms Periods.RadialSum.TracePair.Deform.resolvent_limit
#print axioms Periods.RadialSum.TracePair.Deform.exterior_limit
#print axioms Periods.RadialSum.TracePair.Forward.reciprocal_trace
#print axioms Periods.RadialSum.TracePair.Forward.short_wall
#print axioms Periods.RadialSum.TracePair.Forward.row_wall
#print axioms Periods.RadialSum.TracePair.Forward.autocorrelation
#print axioms Periods.RadialSum.TracePair.Forward.sharp_support
#print axioms Periods.RadialSum.TracePair.Forward.strict_negative
#print axioms Periods.Parapuzzle.external_neg
#print axioms Periods.Parapuzzle.neg_mem_yoccozCut
#print axioms Periods.Parapuzzle.isConnected_compl_yoccozPiece
#print axioms Periods.Parapuzzle.exists_continuousOn_exp_lift
#print axioms Periods.Parapuzzle.loopWind_eq_of_isPreconnected
#print axioms Periods.Parapuzzle.odd_loopWind_zero_of_antipodal
#print axioms Periods.Parapuzzle.injOn_quad_yoccozPiece_of_zero_not_mem
#print axioms Periods.Parapuzzle.injOn_iter_quad_image_yoccozPrincipalSubpiece
#print axioms Periods.Parapuzzle.exists_hasDerivAt_exp_lift_periodic
#print axioms Periods.Parapuzzle.exists_antipodal_double_lift_quad
#print axioms Periods.Parapuzzle.two_mul_outer_add_image_inner_le_two_mul_succ_of_odd_winding
#print axioms Periods.Parapuzzle.loopWind_circleCurve
#print axioms Periods.Parapuzzle.pos_curveModulus_yoccozOuterSubannulus_of_diam_le
#print axioms Periods.Renorm.Visits.LocalCubic.Target.separate
#print axioms Periods.Renorm.Visits.LocalCubic.Target.approach
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Loss.long
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Loss.ratio
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Loss.impossible
#print axioms Periods.Renorm.Visits.LocalCubic.Target.weighted
#print axioms Periods.Renorm.Visits.LocalCubic.Target.point
#print axioms Periods.Renorm.Visits.LocalCubic.Target.by_count
#print axioms Periods.Renorm.Visits.LocalCubic.Target.localized
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Grouping.blocks
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Grouping.pair
#print axioms Periods.Renorm.Visits.LocalCubic.Target.select
#print axioms Periods.Renorm.Visits.LocalCubic.Target.region
#print axioms Periods.Renorm.Visits.LocalCubic.Target.large_count
#print axioms Periods.Renorm.Visits.LocalCubic.Target.count_bound
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Region.pair
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Region.inverse
#print axioms Periods.Renorm.Visits.LocalCubic.Target.multiplier
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Region.segment
#print axioms Periods.Renorm.Visits.LocalCubic.Target.period
#print axioms Periods.Renorm.Visits.LocalCubic.Target.motion_bound
#print axioms Periods.Renorm.Visits.LocalCubic.Target.flat
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Flat.at_center
#print axioms Periods.Renorm.Visits.LocalCubic.Target.weak_flat
#print axioms Periods.Renorm.Visits.LocalCubic.Target.gain_disk
#print axioms Periods.Renorm.Visits.LocalCubic.Target.alternative
#print axioms Periods.Renorm.Visits.LocalCubic.Target.Flat.iterates
#print axioms Periods.Renorm.Visits.LocalCubic.Target.runs
#print axioms Periods.Renorm.Visits.LocalCubic.Target.coverage
#print axioms Periods.Renorm.Visits.LocalCubic.Target.one_step
#print axioms Periods.Surgery.LocalProduct.obstruction
#print axioms Periods.Surgery.LocalProduct.coverage
#print axioms Periods.Surgery.ResidualProduct.obstruction
#print axioms Periods.Surgery.ResidualProduct.timing
#print axioms Periods.Surgery.ResidualProduct.coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.count
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.fixed
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.Often.iff
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.Often.of_many
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.branches
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.budget
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.landing
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.spacing
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.comparable
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.supply
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.no_supply
#print axioms Periods.Ramified.Landing.FullPull.Gap.TimeGap.all_last
#print axioms Periods.RadialSum.TracePair.Deform.prime_positive
#print axioms Periods.RadialSum.TracePair.Deform.full_gap
#print axioms Periods.RadialSum.TracePair.Deform.no_short_response
#print axioms Periods.RadialSum.TracePair.Deform.scaled_eq
#print axioms Periods.RadialSum.TracePair.Deform.edge_nonzero
#print axioms Periods.RadialSum.TracePair.Deform.scaled_limit
#print axioms Periods.RadialSum.TracePair.Deform.index_moments
#print axioms Periods.RadialSum.TracePair.Deform.finite_response
#print axioms Periods.RadialSum.TracePair.Deform.first_limit
#print axioms Periods.RadialSum.TracePair.Deform.band_limit
#print axioms Periods.RadialSum.TracePair.Deform.every_offset
#print axioms Periods.Parapuzzle.measurable_indicator_comp_invFunOn
#print axioms Periods.Parapuzzle.curveModulus_quad_le_two_mul_of_double_lift
#print axioms Periods.Parapuzzle.curveModulus_iter_quad_le_two_mul_of_double_lift
#print axioms Periods.Parapuzzle.zero_not_mem_iter_yoccozPrincipalPiece
#print axioms Periods.Parapuzzle.grotzsch_yoccozPrincipalAnnulus_split
#print axioms Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_post_noncentral_modulus
#print axioms Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_outer_subannulus_modulus
#print axioms Periods.Parapuzzle.two_mul_outer_add_image_inner_le_two_mul_succ
#print axioms Periods.Parapuzzle.hasDerivAt_invFunOn_of_open_holomorphic_inj
#print axioms Periods.Parapuzzle.curveModulus_iter_quad_le_two_mul_of_open_inj
#print axioms Periods.Parapuzzle.two_mul_outer_add_image_inner_le_two_mul_succ_of_open_inj
#print axioms Periods.Parapuzzle.stdModulus_sq_le_two_mul_curveModulus_roundAnnulus
#print axioms Periods.Parapuzzle.pos_curveModulus_pullback_quad_of_ball_containment
#print axioms Periods.Parapuzzle.pos_curveModulus_yoccozPrincipalAnnulus_of_diam_le
#print axioms Periods.RadialSum.TracePair.Deform.all_moments
#print axioms Periods.RadialSum.TracePair.Deform.rational_response
#print axioms Periods.RadialSum.TracePair.Deform.analytic_response
#print axioms Periods.RadialSum.TracePair.Deform.response_one
#print axioms Periods.RadialSum.TracePair.Deform.axis_evaluation
#print axioms Periods.RadialSum.TracePair.Deform.prime_error
#print axioms Periods.RadialSum.TracePair.Deform.selected_tendsto
#print axioms Periods.RadialSum.TracePair.Deform.moment_gap
#print axioms Periods.RadialSum.TracePair.Deform.axis_limit
#print axioms Periods.RadialSum.TracePair.Deform.no_short_moments
#print axioms Periods.Surgery.WholeProduct.obstruction
#print axioms Periods.Surgery.WholeProduct.coverage
#print axioms Periods.Surgery.WholeProduct.critical_obstruction
#print axioms Periods.Surgery.WholeProduct.critical_coverage
#print axioms Periods.Surgery.AdaptiveProduct.marked
#print axioms Periods.Surgery.AdaptiveProduct.obstruction
#print axioms Periods.Surgery.AdaptiveProduct.coverage
#print axioms Periods.Surgery.MovingProduct.obstruction
#print axioms Periods.Surgery.MovingProduct.coverage
#print axioms Periods.Renorm.Visits.LocalCubic.neighbors
#print axioms Periods.Renorm.Visits.LocalCubic.gap
#print axioms Periods.Renorm.Visits.LocalCubic.room
#print axioms Periods.Renorm.Visits.LocalCubic.Failure.length
#print axioms Periods.Renorm.Visits.LocalCubic.Failure.factor
#print axioms Periods.Renorm.Visits.LocalCubic.Failure.short_bound
#print axioms Periods.Renorm.Visits.LocalCubic.Failure.impossible
#print axioms Periods.Renorm.Visits.LocalCubic.corrected
#print axioms Periods.Renorm.Visits.LocalCubic.lower
#print axioms Periods.Renorm.Visits.LocalCubic.returns
#print axioms Periods.Renorm.Visits.LocalCubic.early
#print axioms Periods.Renorm.Visits.LocalCubic.fraction
#print axioms Periods.Renorm.Visits.LocalCubic.initial
#print axioms Periods.Renorm.Visits.LocalCubic.retained
#print axioms Periods.Renorm.Visits.LocalCubic.window
#print axioms Periods.Renorm.Visits.LocalCubic.repeated
#print axioms Periods.Renorm.Visits.LocalCubic.weak
#print axioms Periods.Renorm.Visits.LocalCubic.gains
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.pinch
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.core
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.trap
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.escape
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.low_disks
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.low_both
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.relative
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.alternative
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.radial
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.log_bound
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.control
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.speed_bound
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.injective
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.through
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.uniform
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.reached
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.both
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.least
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.range
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.common
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.weak
#print axioms Periods.Renorm.Visits.Rescaling.Span.SuffixTube.gains
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.located
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.Hit.order
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.Hit.separates
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.injective
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.Hit.rate
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.sweep
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.weak
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.spacing
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.square
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.window
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.ContactsAtScale.Hit.transfer
#print axioms Periods.Ramified.Landing.FullPull.Gap.ReverseMoment.contact
#print axioms Periods.Ramified.Landing.FullPull.Gap.ReverseMoment.fits
#print axioms Periods.Ramified.Landing.FullPull.Gap.ReverseMoment.angle
#print axioms Periods.Ramified.Landing.FullPull.Gap.ReverseMoment.window
#print axioms Periods.Surgery.InnerBridge.slope
#print axioms Periods.Surgery.InnerBridge.many
#print axioms Periods.Surgery.InnerBridge.coverage
#print axioms Periods.Surgery.PrefixPacking.uniform
#print axioms Periods.Surgery.PrefixPacking.fibers
#print axioms Periods.Surgery.PrefixPacking.count
#print axioms Periods.Surgery.PrefixPacking.shift
#print axioms Periods.Surgery.PrefixPacking.fast
#print axioms Periods.Surgery.PrefixPacking.obstruction
#print axioms Periods.Surgery.PrefixPacking.coverage
#print axioms Periods.RadialSum.TracePair.Rotation.row_degree
#print axioms Periods.RadialSum.TracePair.Rotation.sequence_degree
#print axioms Periods.RadialSum.TracePair.Rotation.finite_sum
#print axioms Periods.RadialSum.TracePair.Rotation.determined
#print axioms Periods.RadialSum.TracePair.Rotation.inverse_evaluation
#print axioms Periods.RadialSum.TracePair.Rotation.inverse_rational
#print axioms Periods.RadialSum.TracePair.Rotation.positive_evaluation
#print axioms Periods.RadialSum.TracePair.Rotation.positive_rational
#print axioms Periods.RadialSum.TracePair.Rotation.all_moments
#print axioms Periods.RadialSum.TracePair.Rotation.rational_moment
#print axioms Periods.RadialSum.TracePair.Rotation.selected_area
#print axioms Periods.RadialSum.TracePair.Rotation.selected_unweighted
#print axioms Periods.Parapuzzle.four_mul_diam_sq_mul_curveModulus_le_volume
#print axioms Periods.Parapuzzle.volume_mul_curveModulus_le_pi_div_four_mul_volume
#print axioms Periods.Parapuzzle.iInter_closure_eq_singleton_of_tendsto_curveModulus
#print axioms Periods.Parapuzzle.iInter_closure_yoccozPrincipalPiece_eq_singleton_of_noncentral
#print axioms Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_noncentral_modulus
#print axioms Periods.Parapuzzle.volume_eq_zero_of_parapuzzle_modulus_and_density
#print axioms Periods.Parapuzzle.stdModulus_le_curveModulus_enclosing
#print axioms Periods.Parapuzzle.curveModulus_le_deg_mul_of_holomorphic_pullback
#print axioms Periods.Parapuzzle.curveModulus_le_two_mul_of_double_lift
#print axioms Periods.Parapuzzle.curveModulus_quad_le_two_mul
#print axioms Periods.Parapuzzle.curveModulus_quad_iter_le_pow_mul
#print axioms Periods.Parapuzzle.curveModulus_roundAnnulus_eq_stdModulus
#print axioms Periods.Parapuzzle.volume_iInter_yoccozPrincipalPiece_eq_zero_of_noncentral
#print axioms Periods.Parapuzzle.parapuzzlePiece_laminar
#print axioms Periods.Parapuzzle.shrinks_of_iInter_closure_eq_singleton
#print axioms Periods.Parapuzzle.volume_eq_zero_of_uniform_parapuzzle_density
#print axioms Periods.Surgery.ShiftBridge.bridge
#print axioms Periods.Surgery.ShiftBridge.ReturnAt.core
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.pair
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.fast
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.transfer
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.forced
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.spread
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.covers
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.onto
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.select
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.disks
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.word
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.orbit
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.separated
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.fixed_pair
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.Disks.fixed
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.one_step
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.iterate
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.protect
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.shield_later
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.cap_window
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.Criterion.multiples
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.multiples
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.coverage
#print axioms Periods.Renorm.Visits.Rescaling.Span.Crowd.large
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.movement
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.reached
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.offset
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.control
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.small
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.multiples
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.coverage
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.advance
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.delay
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.advance_set
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.cutoff
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.shrinking
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.prior
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.prior_ir
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.prior_coverage
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.count
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.counts
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.count_coverage
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.terminal
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.both
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.simultaneous
#print axioms Periods.Renorm.Visits.Rescaling.Span.Retreat.families
#print axioms Periods.Ramified.Landing.FullPull.Gap.Chronology.debit
#print axioms Periods.Ramified.Landing.FullPull.Gap.Chronology.late
#print axioms Periods.Ramified.Landing.FullPull.Gap.Chronology.truncated
#print axioms Periods.Ramified.Landing.FullPull.Gap.Chronology.before
#print axioms Periods.Ramified.Landing.FullPull.Gap.Chronology.local_sum
#print axioms Periods.Ramified.Landing.FullPull.Gap.Chronology.last
#print axioms Periods.Ramified.Landing.FullPull.Gap.Chronology.last_coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.Chronology.relative
#print axioms Periods.Ramified.Landing.FullPull.Gap.Chronology.relative_coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.Spacing.radius
#print axioms Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.Spacing.interval
#print axioms Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.Spacing.pair
#print axioms Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.Spacing.merge
#print axioms Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.collapse
#print axioms Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.one
#print axioms Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.chart
#print axioms Periods.Ramified.Landing.FullPull.Gap.ProjectionRate.one_sum
#print axioms Periods.Surgery.Blocks.control
#print axioms Periods.Surgery.Blocks.derivative
#print axioms Periods.Surgery.Blocks.forced
#print axioms Periods.Surgery.Blocks.bounded
#print axioms Periods.Surgery.Windows.select
#print axioms Periods.Surgery.Windows.contacts
#print axioms Periods.Surgery.Windows.many
#print axioms Periods.Surgery.Windows.coverage
#print axioms Periods.Surgery.Windows.old
#print axioms Periods.Surgery.Twice.gap
#print axioms Periods.Surgery.Twice.old
#print axioms Periods.Surgery.Twice.coverage
#print axioms Periods.RadialSum.TracePair.Chebyshev.power
#print axioms Periods.RadialSum.TracePair.Chebyshev.fast
#print axioms Periods.RadialSum.TracePair.Chebyshev.formula
#print axioms Periods.RadialSum.TracePair.Chebyshev.divisor_bound
#print axioms Periods.RadialSum.TracePair.Chebyshev.rates
#print axioms Periods.RadialSum.TracePair.Chebyshev.first_endpoint
#print axioms Periods.RadialSum.TracePair.Chebyshev.product
#print axioms Periods.RadialSum.TracePair.Chebyshev.sum_logs
#print axioms Periods.RadialSum.TracePair.Chebyshev.all
#print axioms Periods.RadialSum.TracePair.Chebyshev.roots_product
#print axioms Periods.RadialSum.TracePair.Chebyshev.first_product
#print axioms Periods.RadialSum.TracePair.Rotation.atom
#print axioms Periods.RadialSum.TracePair.Rotation.rigid
#print axioms Periods.RadialSum.TracePair.Rotation.kernel_axis
#print axioms Periods.RadialSum.TracePair.Rotation.absolute
#print axioms Periods.RadialSum.TracePair.Rotation.group_area
#print axioms Periods.RadialSum.TracePair.Rotation.group_unweighted
#print axioms Periods.RadialSum.TracePair.Rotation.inverse_series
#print axioms Periods.RadialSum.TracePair.Rotation.row_toggle
#print axioms Periods.RadialSum.TracePair.Rotation.cancel
#print axioms Periods.RadialSum.TracePair.Rotation.finite
#print axioms Periods.RadialSum.TracePair.Rotation.group_sum
#print axioms Periods.RadialSum.TracePair.Rotation.inverse_support
#print axioms Periods.RadialSum.TracePair.Rotation.finitely_many
#print axioms Periods.RadialSum.TracePair.Rotation.inverse_square
#print axioms Periods.Renorm.Visits.Rescaling.Span.Factor.terminal
#print axioms Periods.Renorm.Visits.Rescaling.Span.Factor.choose
#print axioms Periods.Renorm.Visits.Rescaling.Span.Factor.remove
#print axioms Periods.Renorm.Visits.Rescaling.Span.Factor.across
#print axioms Periods.Renorm.Visits.Rescaling.Span.Factor.prefix_bound
#print axioms Periods.Renorm.Visits.Rescaling.Span.Factor.multiple
#print axioms Periods.Renorm.Visits.Rescaling.Span.Factor.contact
#print axioms Periods.Renorm.Visits.Rescaling.Span.Factor.excluded
#print axioms Periods.Renorm.Visits.Rescaling.Span.Factor.coverage
#print axioms Periods.Renorm.Visits.Rescaling.Span.Passage.price
#print axioms Periods.Renorm.Visits.Rescaling.Span.Passage.initial
#print axioms Periods.Renorm.Visits.Rescaling.Span.Passage.transport
#print axioms Periods.Renorm.Visits.Rescaling.Span.Passage.prepend
#print axioms Periods.Renorm.Visits.Rescaling.Span.Passage.chain
#print axioms Periods.Renorm.Visits.Rescaling.Span.Passage.enlarge
#print axioms Periods.Renorm.Visits.Rescaling.Span.Passage.shorter
#print axioms Periods.Renorm.Visits.Rescaling.Span.Passage.short_mesh
#print axioms Periods.Renorm.Visits.Rescaling.Span.Passage.projections
#print axioms Periods.Renorm.Visits.Rescaling.Span.ClusterPath.shell
#print axioms Periods.Renorm.Visits.Rescaling.Span.ClusterPath.crossing
#print axioms Periods.Renorm.Visits.Rescaling.Span.ClusterPath.far
#print axioms Periods.Renorm.Visits.Rescaling.Span.ClusterPath.earlier
#print axioms Periods.Renorm.Visits.Rescaling.Span.ClusterPath.roots
#print axioms Periods.Renorm.Visits.Rescaling.Span.ClusterPath.surrounds
#print axioms Periods.Renorm.Visits.Rescaling.Span.ClusterPath.exit_path
#print axioms Periods.Renorm.Visits.Rescaling.Span.ClusterPath.nearest
#print axioms Periods.Renorm.Visits.Rescaling.Span.ClusterPath.coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.Subperiod.reflection
#print axioms Periods.Ramified.Landing.FullPull.Gap.Subperiod.short
#print axioms Periods.Ramified.Landing.FullPull.Gap.Subperiod.witness
#print axioms Periods.Ramified.Landing.FullPull.Gap.Subperiod.window
#print axioms Periods.Ramified.Landing.FullPull.Gap.Subperiod.coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.Subperiod.exponential
#print axioms Periods.Ramified.Landing.FullPull.Gap.Subperiod.exponential_coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.Subperiod.radii
#print axioms Periods.Ramified.Landing.FullPull.Gap.Subperiod.radii_coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.Domain.fold
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.reflected
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.powered
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.uniform
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.forced
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.mixed
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.cost
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.growth
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.burden
#print axioms Periods.Ramified.Landing.FullPull.Gap.FoldScale.tail_coverage
#print axioms Periods.Surgery.OneBranch.injection
#print axioms Periods.Surgery.OneBranch.prescribed
#print axioms Periods.Surgery.OneBranch.test
#print axioms Periods.Surgery.SingleDeep.pair
#print axioms Periods.Surgery.SingleDeep.pair_coverage
#print axioms Periods.RadialSum.TracePair.Moving.power_eq
#print axioms Periods.RadialSum.TracePair.Moving.eliminant_near
#print axioms Periods.RadialSum.TracePair.Moving.degree
#print axioms Periods.RadialSum.TracePair.Moving.finite_exceptions
#print axioms Periods.RadialSum.TracePair.Moving.mark_deriv
#print axioms Periods.RadialSum.TracePair.Moving.first_deriv
#print axioms Periods.RadialSum.TracePair.Moving.form_eq
#print axioms Periods.RadialSum.TracePair.Moving.flux_mean
#print axioms Periods.RadialSum.TracePair.Moving.period_integral
#print axioms Periods.RadialSum.TracePair.Moving.unweighted
#print axioms Periods.RadialSum.TracePair.Exterior.multiplier
#print axioms Periods.RadialSum.TracePair.Exterior.sharp
#print axioms Periods.RadialSum.TracePair.Exterior.term_bound
#print axioms Periods.RadialSum.TracePair.Exterior.at_two
#print axioms Periods.RadialSum.TracePair.Exterior.formula
#print axioms Periods.RadialSum.TracePair.Exterior.expansion
#print axioms Periods.RadialSum.TracePair.Exterior.square_mean
#print axioms Periods.RadialSum.TracePair.Product.homothety
#print axioms Periods.RadialSum.TracePair.Product.finite
#print axioms Periods.RadialSum.TracePair.Product.measure
#print axioms Periods.RadialSum.TracePair.Product.unweighted
#print axioms Periods.RadialSum.TracePair.Product.stabilizes
#print axioms Periods.RadialSum.TracePair.Product.moment_formula
#print axioms Periods.Renorm.Visits.Rescaling.Span.Branch.radius
#print axioms Periods.Renorm.Visits.Rescaling.Span.Circuit.exact_period
#print axioms Periods.Renorm.Visits.Rescaling.Span.Circuit.deep
#print axioms Periods.Renorm.Visits.Rescaling.Span.Circuit.excluded
#print axioms Periods.Renorm.Visits.Rescaling.Span.Circuit.enlarge
#print axioms Periods.Renorm.Visits.Rescaling.Span.Circuit.shorter
#print axioms Periods.Renorm.Visits.Rescaling.Span.Circuit.short_mesh
#print axioms Periods.Renorm.Visits.Rescaling.Span.Circuit.multiples
#print axioms Periods.Renorm.Visits.Rescaling.Span.Barrier.reach
#print axioms Periods.Renorm.Visits.Rescaling.Span.Barrier.stable
#print axioms Periods.Renorm.Visits.Rescaling.Span.Barrier.remainder
#print axioms Periods.Renorm.Visits.Rescaling.Span.Barrier.contact
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseFlat.quiet
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseFlat.interior
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseTube.ordering
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseTube.derivative
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseTube.injective
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseTube.isolated
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseTube.shielded_slope
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseTube.quiet
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseTube.coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseHull.all_earlier
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseHull.inside
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseHull.window
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseHull.projections
#print axioms Periods.Ramified.Landing.FullPull.Gap.PhaseHull.coverage
#print axioms Periods.Surgery.Younger.contact
#print axioms Periods.Surgery.Younger.coverage
#print axioms Periods.Surgery.Cascade.family
#print axioms Periods.Surgery.Cascade.injective
#print axioms Periods.Surgery.Cascade.single_period
#print axioms Periods.Surgery.Cascade.two
#print axioms Periods.Surgery.FiniteSheet.coverage
#print axioms Periods.Surgery.FiniteSheet.crowd
#print axioms Periods.RadialSum.LogMean.Common.powers
#print axioms Periods.RadialSum.LogMean.Common.exact_rows
#print axioms Periods.RadialSum.LogMean.Common.row_bound
#print axioms Periods.RadialSum.LogMean.Common.response
#print axioms Periods.RadialSum.LogMean.Common.arithmetic
#print axioms Periods.RadialSum.LogMean.Common.rational_endpoint
#print axioms Periods.RadialSum.LogMean.Common.reciprocal
#print axioms Periods.RadialSum.LogMean.Common.square
#print axioms Periods.RadialSum.LogMean.Common.rotations
#print axioms Periods.RadialSum.LogMean.Common.rotation_rational
#print axioms Periods.RadialSum.LogMean.Common.contacts
#print axioms Periods.RadialSum.LogMean.Common.incoming_sum
#print axioms Periods.RadialSum.LogMean.Common.rational_incoming
#print axioms Periods.RadialSum.LogMean.Common.reciprocal_incoming
#print axioms Periods.RadialSum.LogMean.Common.weight_limit
#print axioms Periods.RadialSum.LogMean.Common.damped_limit
#print axioms Periods.RadialSum.LogMean.Common.reciprocal_limit
#print axioms Periods.RadialSum.LogMean.Common.reciprocal_obstruction
#print axioms Periods.RadialSum.LogMean.Common.energy_sum
#print axioms Periods.RadialSum.LogMean.Common.energy_rational
#print axioms Periods.RadialSum.LogMean.Common.dirichlet
#print axioms Periods.RadialSum.LogMean.Common.reciprocal_norm
#print axioms Periods.Renorm.Visits.Rescaling.Span.Signed.Isolated.predict
#print axioms Periods.Renorm.Visits.Rescaling.Span.Signed.Budget.derivative
#print axioms Periods.Renorm.Visits.Rescaling.Span.Signed.samples
#print axioms Periods.Renorm.Visits.Rescaling.Span.Powers.multiples
#print axioms Periods.Renorm.Visits.Rescaling.Span.Powers.approximate
#print axioms Periods.Renorm.Visits.Rescaling.Span.Powers.boundary
#print axioms Periods.Renorm.Visits.Rescaling.Span.Motion.encloses
#print axioms Periods.Renorm.Visits.Rescaling.Span.Motion.capture
#print axioms Periods.Renorm.Visits.Rescaling.Span.Motion.interior
#print axioms Periods.Renorm.Visits.Rescaling.Span.Motion.away
#print axioms Periods.Renorm.Visits.Rescaling.Span.Motion.rigidity
#print axioms Periods.RadialSum.TracePair.Project.unweighted_residues
#print axioms Periods.RadialSum.TracePair.Project.selected_residue
#print axioms Periods.RadialSum.TracePair.Offset.all_higher
#print axioms Periods.RadialSum.TracePair.Offset.endpoint
#print axioms Periods.RadialSum.TracePair.Offset.adjacent_endpoint
#print axioms Periods.RadialSum.TracePair.RealPole.summed
#print axioms Periods.RadialSum.TracePair.RealPole.weighted
#print axioms Periods.Ramified.Landing.FullPull.Gap.RootRing.injective
#print axioms Periods.Ramified.Landing.FullPull.Gap.RootRing.Rate.terminal
#print axioms Periods.Ramified.Landing.FullPull.Gap.RootRing.Exterior.cut
#print axioms Periods.Ramified.Landing.FullPull.Gap.RootRing.short_or_large
#print axioms Periods.Ramified.Landing.FullPull.Gap.RootRing.ordered
#print axioms Periods.Ramified.Landing.FullPull.Gap.RootRing.Suffix.uniform
#print axioms Periods.Surgery.TwoScale.coverage
#print axioms Periods.Surgery.TwoScale.obstruction
#print axioms Periods.Surgery.Pressure.Test.estimate
#print axioms Periods.Surgery.Pressure.dilution
#print axioms Periods.Surgery.Pressure.multiples
#print axioms Periods.Surgery.Pressure.multiple_coverage
#print axioms Periods.RadialSum.TracePair.Project.finite
#print axioms Periods.Renorm.Visits.Rescaling.Span.Tracks.disk
#print axioms Periods.Renorm.Visits.Rescaling.Span.Nearest.tracked
#print axioms Periods.Renorm.Visits.Rescaling.Span.Nearest.dynamic
#print axioms Periods.Renorm.Visits.Rescaling.Span.split_jacobian
#print axioms Periods.Renorm.Visits.Rescaling.Span.initial_comparison
#print axioms Periods.Renorm.Visits.Rescaling.Span.matched_avoid
#print axioms Periods.Renorm.Visits.Rescaling.Span.avoided_samples
#print axioms Periods.Renorm.Visits.Rescaling.Span.terminal_floor
#print axioms Periods.Renorm.Visits.Rescaling.Span.reciprocal_slope
#print axioms Periods.Renorm.Visits.Rescaling.Span.free_slope
#print axioms Periods.Renorm.Visits.Rescaling.Span.Nearest.free_dynamic
#print axioms Periods.Renorm.Visits.Rescaling.Span.free_crossed
#print axioms Periods.Renorm.Visits.Rescaling.Span.free_unbounded
#print axioms Periods.Renorm.Visits.Rescaling.Span.free_coverage
#print axioms Periods.Renorm.Visits.Rescaling.Span.free_drop
#print axioms Periods.Renorm.Visits.Rescaling.Span.shadow_product
#print axioms Periods.Renorm.Visits.Rescaling.Span.free_window
#print axioms Periods.Renorm.Visits.Rescaling.Span.product_samples
#print axioms Periods.Renorm.Visits.Rescaling.Span.product_test
#print axioms Periods.Renorm.Visits.Rescaling.Span.root_time
#print axioms Periods.Renorm.Visits.Rescaling.Span.critical_time
#print axioms Periods.Renorm.Visits.Rescaling.Span.logarithmic_samples
#print axioms Periods.Ramified.Landing.FullPull.Gap.Rotor.parabolic
#print axioms Periods.Ramified.Landing.FullPull.Gap.Coupled.period
#print axioms Periods.Surgery.RayProduct.local_estimate
#print axioms Periods.Surgery.RayProduct.coverage
#print axioms Periods.Surgery.RayProduct.growing
#print axioms Periods.RadialSum.LogMean.Post.Inverted.all_reciprocals
#print axioms Periods.RadialSum.LogMean.Post.Laurent.all_negative_powers
#print axioms Periods.RadialSum.LogMean.Post.Laurent.quotient
#print axioms Periods.RadialSum.TracePair.Split.unweighted
#print axioms Periods.RadialSum.TracePair.Project.amount_eq
#print axioms Periods.RadialSum.TracePair.Project.total
#print axioms Periods.RadialSum.TracePair.Project.unweighted
#print axioms Periods.Surgery.Parabola.nearest_area
#print axioms Periods.Surgery.Parabola.coverage
#print axioms Periods.Renorm.Visits.Rescaling.VisitsAtScale.absolute
#print axioms Periods.Renorm.Visits.Rescaling.VisitsAtScale.simultaneous
#print axioms Periods.Renorm.Visits.Rescaling.Growth.clear_nearby
#print axioms Periods.Renorm.Visits.Rescaling.Growth.weighted_floor
#print axioms Periods.Renorm.Visits.Rescaling.Growth.cubic_extend
#print axioms Periods.Renorm.Visits.Rescaling.Growth.cubic_inj
#print axioms Periods.Renorm.Visits.Rescaling.Growth.weighted_contact
#print axioms Periods.Renorm.Visits.Rescaling.Growth.weighted_coverage
#print axioms Periods.Renorm.Visits.Rescaling.Growth.weighted_window
#print axioms Periods.Renorm.Visits.Rescaling.Growth.weighted_window_coverage
#print axioms Periods.Renorm.Visits.Rescaling.Span.split
#print axioms Periods.Renorm.Visits.Rescaling.Span.block
#print axioms Periods.Renorm.Visits.Rescaling.Span.drop
#print axioms Periods.Renorm.Visits.Rescaling.Span.before
#print axioms Periods.Renorm.Visits.Rescaling.Span.logarithmic
#print axioms Periods.Renorm.Visits.Rescaling.Span.shielded_samples
#print axioms Periods.Renorm.Visits.Rescaling.Span.length
#print axioms Periods.Renorm.Visits.Rescaling.Span.slow_windows
#print axioms Periods.Renorm.Visits.Rescaling.Span.long_coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.nested
#print axioms Periods.Ramified.Landing.FullPull.Gap.Local.select
#print axioms Periods.Ramified.Landing.FullPull.Gap.Local.relative
#print axioms Periods.Surgery.Edge.location
#print axioms Periods.Surgery.Edge.chain
#print axioms Periods.Surgery.Companion.alternative
#print axioms Periods.Surgery.Angular.obstruction
#print axioms Periods.Surgery.Energy.mode_chart
#print axioms Periods.RadialSum.LogMean.Post.all_displacements
#print axioms Periods.RadialSum.LogMean.Post.all_ratios
#print axioms Periods.RadialSum.LogMean.Post.Potential.all_tip_ratios
#print axioms Periods.RadialSum.TracePair.Split.real_iff
#print axioms Periods.RadialSum.TracePair.Split.distinguish
#print axioms Periods.RadialSum.TracePair.Split.powers_eq
#print axioms Periods.Renorm.Visits.Rescaling.Growth.coherent_lifts
#print axioms Periods.Renorm.Visits.Rescaling.Growth.contact_path
#print axioms Periods.Renorm.Visits.Rescaling.Growth.along
#print axioms Periods.Renorm.Visits.Rescaling.Growth.tube_floor
#print axioms Periods.Renorm.Visits.Rescaling.Growth.tube_inj
#print axioms Periods.Renorm.Visits.Rescaling.Growth.clear_at_record
#print axioms Periods.Renorm.Visits.Rescaling.Growth.record_contact
#print axioms Periods.Renorm.Visits.Rescaling.shifted_coverage
#print axioms Periods.Renorm.Visits.Rescaling.Margins.lower_after_gain
#print axioms Periods.Renorm.Visits.Rescaling.Margins.backward
#print axioms Periods.Renorm.Visits.Rescaling.record_window
#print axioms Periods.Renorm.Visits.Rescaling.window_coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.guided_samples
#print axioms Periods.Ramified.Landing.FullPull.Gap.Guided.opening
#print axioms Periods.Ramified.Landing.FullPull.Gap.Guided.root_area
#print axioms Periods.Ramified.Landing.FullPull.Gap.controlled
#print axioms Periods.Surgery.Double.location
#print axioms Periods.Surgery.Double.contact
#print axioms Periods.Surgery.Layer.signed
#print axioms Periods.Surgery.Layer.obstruction
#print axioms Periods.RadialSum.LogMean.Cubic.area
#print axioms Periods.RadialSum.LogMean.Cubic.unweighted
#print axioms Periods.Renorm.Visits.Rescaling.Growth.Normalized.slope
#print axioms Periods.Renorm.Visits.Rescaling.Growth.extend
#print axioms Periods.Renorm.Visits.Rescaling.Growth.Grid.rectangle
#print axioms Periods.Renorm.Visits.Rescaling.Growth.corridor
#print axioms Periods.Renorm.Visits.Rescaling.Growth.path
#print axioms Periods.Renorm.Visits.Rescaling.Growth.connected
#print axioms Periods.Ramified.Landing.FullPull.Gap.at_record
#print axioms Periods.Ramified.Landing.FullPull.Gap.uniform
#print axioms Periods.Ramified.Landing.FullPull.Gap.not_missing
#print axioms Periods.Ramified.Landing.FullPull.Gap.uniform_pairs
#print axioms Periods.Ramified.Landing.FullPull.Gap.pairs
#print axioms Periods.Ramified.Landing.FullPull.Gap.coverage_of_no_pairs
#print axioms Periods.Surgery.Shield.period_bound
#print axioms Periods.Surgery.Shield.absolute
#print axioms Periods.RadialSum.LogMean.Gap.laurent_sum
#print axioms Periods.RadialSum.LogMean.Variance.unweighted
#print axioms Periods.Renorm.Visits.Rescaling.Two.accelerates
#print axioms Periods.Renorm.Visits.Rescaling.acceleration
#print axioms Periods.Renorm.Visits.Rescaling.quiet
#print axioms Periods.Renorm.Visits.Rescaling.block_coverage
#print axioms Periods.Renorm.Visits.Rescaling.TwoMinima.deep
#print axioms Periods.Renorm.Visits.Rescaling.middle_times
#print axioms Periods.Renorm.Visits.Rescaling.half_coverage
#print axioms Periods.Renorm.Visits.Rescaling.entry_piece
#print axioms Periods.Renorm.Visits.Rescaling.final_visits
#print axioms Periods.Renorm.Visits.Rescaling.final_visits_coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.rapid
#print axioms Periods.Surgery.Flow.period_bound
#print axioms Periods.Surgery.Capture.tail
#print axioms Periods.RadialSum.LogMean.unweighted_sum
#print axioms Periods.RadialSum.LogMean.double_sum
#print axioms Periods.RadialSum.LogMean.lens_unweighted_sum
#print axioms Periods.Renorm.Visits.Rescaling.critical_trace
#print axioms Periods.Renorm.Visits.Rescaling.divides
#print axioms Periods.Renorm.Visits.Rescaling.repeated_coverage
#print axioms Periods.Renorm.Visits.Rescaling.disk_clear
#print axioms Periods.Renorm.Visits.Rescaling.two_minima
#print axioms Periods.Renorm.Visits.Rescaling.TwoMinima.first
#print axioms Periods.Renorm.Visits.Rescaling.TwoMinima.split
#print axioms Periods.Renorm.Visits.Rescaling.early_collision
#print axioms Periods.Renorm.Visits.Rescaling.separated_coverage
#print axioms Periods.Ramified.Landing.FullPull.Gap.entry_inverse
#print axioms Periods.Ramified.Landing.FullPull.Gap.first_return
#print axioms Periods.Surgery.Horizon.center
#print axioms Periods.Surgery.Horizon.coverage
#print axioms Periods.RadialSum.TracePair.Means.critical_mean
#print axioms Periods.RadialSum.TracePair.Means.period_error
#print axioms Periods.RadialSum.TracePair.Means.full_not_hypergeometric
#print axioms Periods.RadialSum.TracePair.Means.diagonal_not_hypergeometric
#print axioms Periods.Renorm.Visits.Rescaling.NearPair.centered
#print axioms Periods.Renorm.Visits.Rescaling.Terminal.isolated
#print axioms Periods.Renorm.Visits.Rescaling.ordered
#print axioms Periods.Renorm.Visits.Rescaling.Two.ratio
#print axioms Periods.Ramified.Landing.FullPull.Barrier.separates
#print axioms Periods.Ramified.Landing.FullPull.Missing.level_rims
#print axioms Periods.Surgery.Approach.dichotomy
#print axioms Periods.Surgery.Approach.half
#print axioms Periods.Surgery.Crowd.Selected.chart
#print axioms Periods.RadialSum.TracePair.coefficients_rational
#print axioms Periods.RadialSum.TracePair.root_peak
#print axioms Periods.RadialSum.TracePair.Arithmetic.radial_ratio
#print axioms Periods.RadialSum.Tip.variances
#print axioms Periods.Parapuzzle.exists_boundedHolomorphicMotion_exteriorAnnulus
#print axioms Periods.Parapuzzle.mapsTo_iterate_yoccozPrincipalPiece
#print axioms Periods.Renorm.Visits.Rescaling.forced
#print axioms Periods.Renorm.Visits.Rescaling.Branch.compare
#print axioms Periods.Renorm.Visits.Rescaling.products
#print axioms Periods.Renorm.Visits.Rescaling.product_coverage
#print axioms Periods.Ramified.Landing.FullPull.Missing.bands
#print axioms Periods.Ramified.Landing.FullPull.Missing.overlap
#print axioms Periods.Surgery.Barrier.coverage
#print axioms Periods.Surgery.Circuit.multiplier
#print axioms Periods.Surgery.Circuit.away
#print axioms Periods.RadialSum.Affine.Flow.lag_unweighted
#print axioms Periods.RadialSum.Affine.Flow.lag_approximation
#print axioms Periods.RadialSum.Tip.channel_zero
#print axioms Periods.Parapuzzle.lambda_lemma_boundedMotion
#print axioms Periods.Parapuzzle.mapsTo_quad_iter_yoccozPiece
#print axioms Periods.Parapuzzle.null_of_CPhPa1_parapuzzle_chain
#print axioms Periods.Quasiconformal.exceptional_null_iff_infiniteReturns_null_of_straightening
#print axioms Periods.Renorm.Recurrence.Fatou.residual_eq_recurrent
#print axioms Periods.Renorm.Recurrence.Fatou.interior_recurrent
#print axioms Periods.Renorm.Recurrence.Fatou.core_iff
#print axioms Periods.Renorm.Recurrence.Fatou.interior_core_eq
#print axioms Periods.exceptional_eq_core
#print axioms Periods.exceptional_null_split
#print axioms Periods.Renorm.Recurrence.nonrecurrent_null
#print axioms Periods.RadialSum.shell_one_recurrence
#print axioms Periods.RadialSum.velocity_moment_critical
#print axioms Periods.RadialSum.velocity_conj_moment_vanish
#print axioms Periods.Distortion.match_all
#print axioms Periods.Distortion.spatial_mean
#print axioms Periods.Distortion.unrestricted
#print axioms Periods.Distortion.mean_coverage
#print axioms Periods.Distortion.whole_identity
#print axioms Periods.Distortion.whole_record
#print axioms Periods.Renorm.Recurrence.Fatou.on_julia
#print axioms Periods.Renorm.Recurrence.Fatou.nonrecurrent_null
#print axioms Periods.Renorm.Recurrence.Fatou.area_recurrence
#print axioms Periods.Renorm.Recurrence.Fatou.quantitative
#print axioms Periods.Renorm.Recurrence.Fatou.ample
#print axioms Periods.Ramified.Landing.FullPull.Missing.level_early
#print axioms Periods.Ramified.Landing.FullPull.coverage_of_early_gap
#print axioms Periods.Surgery.Terminal.recurrent_passages
#print axioms Periods.RadialSum.Affine.finite_part
#print axioms Periods.RadialSum.Affine.unweighted
#print axioms Periods.RadialSum.Affine.cubic_defect
#print axioms Periods.RadialSum.Affine.corrected_sum
#print axioms Rigidity.Segment.Inverse.Chain.stop_at
#print axioms Periods.Distortion.finite_zero
#print axioms Periods.Distortion.two_graphs
#print axioms Periods.Distortion.sign_count
#print axioms Periods.Distortion.window_count
#print axioms Periods.Distortion.forced_neighbors
#print axioms Periods.Distortion.orbit_product
#print axioms Periods.Distortion.gain_bound
#print axioms Periods.Distortion.gain_coverage
#print axioms Periods.Surgery.Detector.certified_charts
#print axioms Periods.Surgery.Detector.certified_coverage
#print axioms Periods.Ramified.Landing.FullPull.Missing.product
#print axioms Rigidity.Segment.Inverse.bound
#print axioms Periods.RadialSum.unweighted_explicit
#print axioms Periods.RadialSum.Spectrum.unweighted
#print axioms Periods.RadialSum.Spectrum.below_test
#print axioms Periods.RadialSum.Spectrum.unweighted_sup

#check b_correct
#check area_exact
#check volume_exact
#check area_hasSum
#check factor_limit
#check factor_strict
#check area_endpoint
#check slow_gap
#check no_polynomial_ode
#check Binary.denominator
#check Binary.no_dyadic_recurrence
#check Binary.no_block_ratio
#check mem_of_attracting
#check Attracts.same_orbit
#check Interior.core_area
#check Interior.F_one
#check Three.mem_iff
#check Three.area
#check Periods.period_sum
#check Periods.balance
#check Periods.F_one
#check Periods.full_measure_iff
#check Periods.pending_limit
#check Periods.candidate_iff
#check Periods.pending_zero_iff
#check Periods.doubleRes_iff
#check Periods.level_null
#check Periods.neutral_null
#check Periods.disk_bound
#check Periods.slow_ae
#check Periods.derivative_ratio
#check Periods.slow_dynamical
#check Periods.cancellation
#check Periods.ae_no_expansion_of_nonvanishing
#check Periods.aperiodic_ae
#check Periods.exceptional_reduction
#check Periods.frontier_subset
#check Periods.interior_separation
#check Periods.exceptional_split
#check Periods.exceptional_null_iff
#check Periods.interior_sum
#check Periods.enlarge_area
#check Periods.controlled_ae
#check Periods.rate_ae
#check Periods.boundary_reduction
#check Periods.remaining_iff
#check Periods.passes_sound
#check Periods.passes_complete
#check Periods.Grid.checkCell_iff
#check Periods.Grid.inside_limit
#check Periods.Grid.exceptional_le_gap
#check Periods.Grid.gap_limit
#check Periods.Grid.zero_iff
#check Periods.divisor_transform
#check Periods.lambert_endpoint
#check Periods.intervals
#check Periods.joint_iff
#check Periods.return_lower
#check Periods.eventual_lower
#check Periods.center_free_disk
#check Periods.boundary_centers
#check Periods.attracting_disk
#check Periods.boundary_obstruction
#check Periods.regular_null
#check Periods.real_center
#check Periods.isOpen_layer
#check Periods.layer_pos
#check Periods.B_real
#check Periods.B_holomorphic
#check Periods.atom_pos
#check Periods.atom_total
#check Periods.radial_limit
#check Periods.natural_boundary
#check Periods.component_endpoint
#check Periods.Neighborhoods.integral
#check Periods.Neighborhoods.thin_ae
#check Periods.Neighborhoods.linear_null
#check Periods.Neighborhoods.gap_zero_of_cover
#check Periods.gap_zero_iff
#check Periods.gap_zero_geometry
#check Periods.mass_total
#check Periods.endpoint_mass
#check Periods.gap_mass
#check Periods.approach
#check Periods.finite_slope
#check Periods.infinite_slope
#check Periods.finite_slope_iff
#check Periods.weighted_components
#check Periods.Neighborhoods.weighted_integral
#check Periods.Neighborhoods.weighted_ae
#check Periods.Neighborhoods.weighted_cover_null
#check Periods.Neighborhoods.gap_zero_of_slope_and_cover
#check Periods.ReturnBound.disk
#check Periods.ReturnBound.area
#check Periods.bound_exists
#check Periods.Neighborhoods.Level.area
#check Periods.Neighborhoods.Tower.coverage
#check Periods.Neighborhoods.inverse_fourth_ae
#check Periods.Neighborhoods.slow_towers_null
#check Periods.moment_summable
#check Periods.moment_formula
#check Periods.moment_zero
#check Periods.moment_finite
#check Periods.moment_one
#check Periods.moment_two
#check Periods.moment_strict
#check Periods.moment_factorial
#check Periods.finite_data
#check Periods.center_integral
#check Periods.center_simple
#check Periods.centerDerivative_ne
#check Periods.cycleSystem_deriv
#check Periods.cycleSystem_bijective
#check Periods.branch_exists
#check Periods.Branch.derivative
#check Periods.same_multiplier
#check Periods.Branch.injective
#check Periods.Branch.inner_disk
#check Periods.Branch.area
#check Periods.BlockBound.divergent
#check Periods.Neighborhoods.Tower.charts_exist
#check Periods.Neighborhoods.moderate_null
#check Periods.Neighborhoods.gap_of_blocks
#check Periods.exterior_zero
#check Periods.double_pole
#check Periods.cycle_separated
#check Periods.no_invariant
#check Periods.transfer_residue
#check Periods.system_regular
#check Periods.marked_regular
#check Periods.domain_compact
#check Periods.multiplier_cover
#check Periods.continuous_lift
#check Periods.analytic_lift
#check Periods.full_branch
#check Periods.center_geometry
#check Periods.component_center
#check Periods.Branch.onto
#check Periods.center_unique
#check Periods.center_bijection
#check Periods.coefficient_one
#check Periods.center_hasSum
#check Periods.center_series
#check Periods.radial_center_series
#check Periods.Jet.step_correct
#check Periods.Jet.step_delta
#check Periods.Jet.build_spec
#check Periods.Jet.value_eq
#check Periods.Jet.all_terms
#check Periods.Jet.radial_total
#check Periods.center_estimate
#check Periods.prefix_sum
#check Periods.Neighborhoods.orbit_comparison
#check Periods.Neighborhoods.orbit_linear
#check Periods.Neighborhoods.orbit_ae
#check Periods.Neighborhoods.finite_cover_iff
#check Periods.disksAt_area
#check Periods.disksAt_linear
#check Periods.depth_coverage
#check Periods.depth_null
#check Periods.Successive.converges
#check Periods.Successive.bounded_score
#check Periods.Successive.coverage
#check Periods.successive_null
#check Periods.energy_sum
#check Periods.energy_gap_iff
#check Periods.raw_radial
#check Periods.covered_null
#check Periods.Neighborhoods.mean_limit
#check Periods.Neighborhoods.sparse
#check Periods.areaDisks_bound
#check Periods.ample_coverage
#check Periods.ample_null
#check Periods.ample_iff_prefix
#check Periods.ample_of_scores
#check Periods.covered_of_eventual
#check Periods.covered_of_depth
#check Periods.covered_of_successive
#check Periods.almost_every_growth
#check Periods.residual_gap
#check Periods.gap_from_centers

#print axioms b_correct
#print axioms area_hasSum
#print axioms area_exact
#print axioms volume_exact
#print axioms factor_limit
#print axioms factor_strict
#print axioms area_endpoint
#print axioms slow_gap
#print axioms no_polynomial_ode
#print axioms Binary.denominator
#print axioms Binary.no_dyadic_recurrence
#print axioms Binary.no_block_ratio
#print axioms mem_of_attracting
#print axioms Attracts.same_orbit
#print axioms Interior.core_area
#print axioms Interior.F_one
#print axioms Three.mem_iff
#print axioms Three.area
#print axioms Periods.period_sum
#print axioms Periods.balance
#print axioms Periods.F_one
#print axioms Periods.full_measure_iff
#print axioms Periods.pending_limit
#print axioms Periods.candidate_iff
#print axioms Periods.pending_zero_iff
#print axioms Periods.doubleRes_iff
#print axioms Periods.level_null
#print axioms Periods.neutral_null
#print axioms Periods.disk_bound
#print axioms Periods.slow_ae
#print axioms Periods.derivative_ratio
#print axioms Periods.slow_dynamical
#print axioms Periods.cancellation
#print axioms Periods.ae_no_expansion_of_nonvanishing
#print axioms Periods.aperiodic_ae
#print axioms Periods.exceptional_reduction
#print axioms Periods.frontier_subset
#print axioms Periods.interior_separation
#print axioms Periods.exceptional_split
#print axioms Periods.exceptional_null_iff
#print axioms Periods.interior_sum
#print axioms Periods.enlarge_area
#print axioms Periods.controlled_ae
#print axioms Periods.rate_ae
#print axioms Periods.boundary_reduction
#print axioms Periods.remaining_iff
#print axioms Periods.passes_sound
#print axioms Periods.passes_complete
#print axioms Periods.Grid.checkCell_iff
#print axioms Periods.Grid.inside_limit
#print axioms Periods.Grid.exceptional_le_gap
#print axioms Periods.Grid.gap_limit
#print axioms Periods.Grid.zero_iff
#print axioms Periods.divisor_transform
#print axioms Periods.lambert_endpoint
#print axioms Periods.intervals
#print axioms Periods.joint_iff
#print axioms Periods.return_lower
#print axioms Periods.eventual_lower
#print axioms Periods.center_free_disk
#print axioms Periods.boundary_centers
#print axioms Periods.attracting_disk
#print axioms Periods.boundary_obstruction
#print axioms Periods.regular_null
#print axioms Periods.real_center
#print axioms Periods.isOpen_layer
#print axioms Periods.layer_pos
#print axioms Periods.B_real
#print axioms Periods.B_holomorphic
#print axioms Periods.atom_pos
#print axioms Periods.atom_total
#print axioms Periods.radial_limit
#print axioms Periods.natural_boundary
#print axioms Periods.component_endpoint
#print axioms Periods.Neighborhoods.integral
#print axioms Periods.Neighborhoods.thin_ae
#print axioms Periods.Neighborhoods.linear_null
#print axioms Periods.Neighborhoods.gap_zero_of_cover
#print axioms Periods.gap_zero_iff
#print axioms Periods.gap_zero_geometry
#print axioms Periods.mass_total
#print axioms Periods.endpoint_mass
#print axioms Periods.gap_mass
#print axioms Periods.approach
#print axioms Periods.finite_slope
#print axioms Periods.infinite_slope
#print axioms Periods.finite_slope_iff
#print axioms Periods.weighted_components
#print axioms Periods.Neighborhoods.weighted_integral
#print axioms Periods.Neighborhoods.weighted_ae
#print axioms Periods.Neighborhoods.weighted_cover_null
#print axioms Periods.Neighborhoods.gap_zero_of_slope_and_cover
#print axioms Periods.ReturnBound.disk
#print axioms Periods.ReturnBound.area
#print axioms Periods.bound_exists
#print axioms Periods.Neighborhoods.Level.area
#print axioms Periods.Neighborhoods.Tower.coverage
#print axioms Periods.Neighborhoods.inverse_fourth_ae
#print axioms Periods.Neighborhoods.slow_towers_null
#print axioms Periods.moment_summable
#print axioms Periods.moment_formula
#print axioms Periods.moment_zero
#print axioms Periods.moment_finite
#print axioms Periods.moment_one
#print axioms Periods.moment_two
#print axioms Periods.moment_strict
#print axioms Periods.moment_factorial
#print axioms Periods.finite_data
#print axioms Periods.center_integral
#print axioms Periods.center_simple
#print axioms Periods.centerDerivative_ne
#print axioms Periods.cycleSystem_deriv
#print axioms Periods.cycleSystem_bijective
#print axioms Periods.branch_exists
#print axioms Periods.Branch.derivative
#print axioms Periods.same_multiplier
#print axioms Periods.Branch.injective
#print axioms Periods.Branch.inner_disk
#print axioms Periods.Branch.area
#print axioms Periods.BlockBound.divergent
#print axioms Periods.Neighborhoods.Tower.charts_exist
#print axioms Periods.Neighborhoods.moderate_null
#print axioms Periods.Neighborhoods.gap_of_blocks
#print axioms Periods.exterior_zero
#print axioms Periods.double_pole
#print axioms Periods.cycle_separated
#print axioms Periods.no_invariant
#print axioms Periods.transfer_residue
#print axioms Periods.system_regular
#print axioms Periods.marked_regular
#print axioms Periods.domain_compact
#print axioms Periods.multiplier_cover
#print axioms Periods.continuous_lift
#print axioms Periods.analytic_lift
#print axioms Periods.full_branch
#print axioms Periods.center_geometry
#print axioms Periods.component_center
#print axioms Periods.Branch.onto
#print axioms Periods.center_unique
#print axioms Periods.center_bijection
#print axioms Periods.coefficient_one
#print axioms Periods.center_hasSum
#print axioms Periods.center_series
#print axioms Periods.radial_center_series
#print axioms Periods.Jet.step_correct
#print axioms Periods.Jet.step_delta
#print axioms Periods.Jet.build_spec
#print axioms Periods.Jet.value_eq
#print axioms Periods.Jet.all_terms
#print axioms Periods.Jet.radial_total
#print axioms Periods.center_estimate
#print axioms Periods.prefix_sum
#print axioms Periods.Neighborhoods.orbit_comparison
#print axioms Periods.Neighborhoods.orbit_linear
#print axioms Periods.Neighborhoods.orbit_ae
#print axioms Periods.Neighborhoods.finite_cover_iff
#print axioms Periods.disksAt_area
#print axioms Periods.disksAt_linear
#print axioms Periods.depth_coverage
#print axioms Periods.depth_null
#print axioms Periods.Successive.converges
#print axioms Periods.Successive.bounded_score
#print axioms Periods.Successive.coverage
#print axioms Periods.successive_null
#print axioms Periods.energy_sum
#print axioms Periods.energy_gap_iff
#print axioms Periods.raw_radial
#print axioms Periods.covered_null
#print axioms Periods.Neighborhoods.mean_limit
#print axioms Periods.Neighborhoods.sparse
#print axioms Periods.areaDisks_bound
#print axioms Periods.ample_coverage
#print axioms Periods.ample_null
#print axioms Periods.ample_iff_prefix
#print axioms Periods.ample_of_scores
#print axioms Periods.covered_of_eventual
#print axioms Periods.covered_of_depth
#print axioms Periods.covered_of_successive
#print axioms Periods.almost_every_growth
#print axioms Periods.residual_gap
#print axioms Periods.gap_from_centers

-- Small rational certificates near two centers, and a rejection.
example : Periods.Grid.checkCell (0,0) (1/256) 1 0 4 = true := by decide +kernel
example : Periods.Grid.checkCell (-1,0) (1/65536) 2 0 9 = true := by decide +kernel
example : Periods.Grid.checkCell (1,0) (1/256) 1 0 4 = false := by decide +kernel

-- These checks reduce the rational calculations in the kernel.
example : (List.range 8).map b =
    [-1/2, 1/8, -1/4, 15/128, 0, -47/1024, -1/16, 987/32768] := by
  decide +kernel

example : factor 8 = 835214993 / 1073741824 := by decide +kernel

-- A longer prefix, printed for inspection.
#eval (List.range 12).map b

-- Logarithms of the actual reduced denominators at cutoffs 2, 4, ..., 256.
#eval (List.range 8).map fun k ↦ (factor (2^(k+1))).den.log2
