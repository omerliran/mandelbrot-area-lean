import Lean
import MandelbrotArea.AlternatingAreas
import MandelbrotArea.BackwardExponent
import MandelbrotArea.BackwardFailures
import MandelbrotArea.CenterRecurrence
import MandelbrotArea.ClockCoverage
import MandelbrotArea.CriticalRank
import MandelbrotArea.CubicCarveCoverage
import MandelbrotArea.CubicWindowTest
import MandelbrotArea.DeepReturnNull
import MandelbrotArea.DirectBoundary
import MandelbrotArea.DiskJetOscillation
import MandelbrotArea.DistortionRim
import MandelbrotArea.DistortionSurgery
import MandelbrotArea.Dyadic
import MandelbrotArea.EscapeWindow
import MandelbrotArea.ExceptionalIntegral
import MandelbrotArea.FaberChartCertificate
import MandelbrotArea.FaberEdgeVelocity
import MandelbrotArea.FatouCore
import MandelbrotArea.FoldResidueShrinking
import MandelbrotArea.GenericCoverage
import MandelbrotArea.HankelEndpoint
import MandelbrotArea.HeightAreas
import MandelbrotArea.InfiniteReturnsNullCriteria
import MandelbrotArea.InfiniteSatellites
import MandelbrotArea.InverseBranchNull
import MandelbrotArea.LauricellaRadial
import MandelbrotArea.LocalCubicAbundance
import MandelbrotArea.LocalCubicLapTwice
import MandelbrotArea.LocalCubicRateCoverage
import MandelbrotArea.LocalCubicTargetCoverage
import MandelbrotArea.MissedReturns
import MandelbrotArea.OptimalSublevel
import MandelbrotArea.PairedCoverage
import MandelbrotArea.ParameterLossJets
import MandelbrotArea.PassageTest
import MandelbrotArea.PerturbCriterion
import MandelbrotArea.PerturbTest
import MandelbrotArea.PostcriticalTransversalityNull
import MandelbrotArea.PrecriticalLandingsBridge
import MandelbrotArea.PrincipalNestCascade
import MandelbrotArea.PushInverseFind
import MandelbrotArea.PushObstruction
import MandelbrotArea.PushRealCoverage
import MandelbrotArea.PushRealPolynomial
import MandelbrotArea.PushRingPowers
import MandelbrotArea.QuadHighPower
import MandelbrotArea.QuadTransferArcCircuitBridge
import MandelbrotArea.QuadTransferBarrierTransversalityBridge
import MandelbrotArea.QuadTransferBranchesArcBridge
import MandelbrotArea.QuadTransferCubicPrefixProximityBridge
import MandelbrotArea.QuadTransferDensityNull
import MandelbrotArea.QuadTransferFenceBridge
import MandelbrotArea.QuadTransferFlatContactMotionBridge
import MandelbrotArea.QuadTransferFoldDuality
import MandelbrotArea.QuadTransferGuidedBridge
import MandelbrotArea.QuadTransferInitialTubeCircuitBridge
import MandelbrotArea.QuadTransferInnerBallBridge
import MandelbrotArea.QuadTransferLocalScaleBridge
import MandelbrotArea.QuadTransferLyapunovNull
import MandelbrotArea.QuadTransferMasterObstructionBridge
import MandelbrotArea.QuadTransferMultipleIndexCubicBridge
import MandelbrotArea.QuadTransferOuterTailBridge
import MandelbrotArea.QuadTransferParameterDiskZeroBridge
import MandelbrotArea.QuadTransferRetreatSyncBridge
import MandelbrotArea.QuadTransferSurgeryModelBridge
import MandelbrotArea.QuadTransferSurgeryProductBridge
import MandelbrotArea.QuadTransferSweepSplitBridge
import MandelbrotArea.QuadTransferUniformCubicProximityBridge
import MandelbrotArea.QuadTransferWeightExplosion
import MandelbrotArea.QuadTransferYoungerMasterBridge
import MandelbrotArea.QuadTransferZeroFreeCauchyBridge
import MandelbrotArea.QuarticEquation
import MandelbrotArea.RadialSumCandidateOrbitSign
import MandelbrotArea.RadialSumCandidateTableRemainder
import MandelbrotArea.RadialSumCutWholeJacobian
import MandelbrotArea.RadialSumInventoryExtended
import MandelbrotArea.RadialSumInversionConcentrationDegrees
import MandelbrotArea.RadialSumInversionRank
import MandelbrotArea.RadialSumLogDiskValue
import MandelbrotArea.RadialSumPackedFirst
import MandelbrotArea.RadialSumQuadraticImprovedTail
import MandelbrotArea.RadialSumWeightedBandDescendants
import MandelbrotArea.RadialSumWeightedBandExpanded
import MandelbrotArea.RadialSumWeightedBandExtended
import MandelbrotArea.RadialSumWeightedBandInventory
import MandelbrotArea.RadialSumWeightedBandNearby
import MandelbrotArea.RadialSumWeightedBandRefinement
import MandelbrotArea.RadialSumWeightedBandTest
import MandelbrotArea.RadialSumWeightedUnique
import MandelbrotArea.RadialSumWeightedZeroCandidates
import MandelbrotArea.RadialSumWindowTail
import MandelbrotArea.RadicalLength
import MandelbrotArea.RealAnyGap
import MandelbrotArea.RealFixedGap
import MandelbrotArea.RealTravel
import MandelbrotArea.RecordCore
import MandelbrotArea.RecoverCutoff
import MandelbrotArea.RelativeGeneric
import MandelbrotArea.Remainder
import MandelbrotArea.RenormCover
import MandelbrotArea.RescaleAbsoluteVisits
import MandelbrotArea.RescaleRootTime
import MandelbrotArea.RescaleSuffixTubeWindow
import MandelbrotArea.RescaleWeightedWindow
import MandelbrotArea.RimReturnGapNearRegular
import MandelbrotArea.RimReturnGapPowerArcWide
import MandelbrotArea.RimReturnGapPowerDiaTest
import MandelbrotArea.RimReturnPlaneContinuationDensity
import MandelbrotArea.RimReturnPlaneDuoImpossible
import MandelbrotArea.RimReturnPlaneFlatCoverage
import MandelbrotArea.RimReturnPlaneMassCost
import MandelbrotArea.RimReturnPlaneMassTest
import MandelbrotArea.RimReturnPlaneRootPost
import MandelbrotArea.RimReturnPlaneSeparatorCoverage
import MandelbrotArea.RimReturnPlaneSeparatorSparseCoverage
import MandelbrotArea.RimReturnPlaneSeparatorStable
import MandelbrotArea.RimReturnPlaneSeparatorWindowCoverage
import MandelbrotArea.RimReturnStop
import MandelbrotArea.RimReturnTimingCoverage
import MandelbrotArea.SatelliteBudget
import MandelbrotArea.SignedPrefixNull
import MandelbrotArea.SignedRescalingNull
import MandelbrotArea.SingleBranchPerturbNull
import MandelbrotArea.SingleBranchTransversalityNull
import MandelbrotArea.SingleDifferential
import MandelbrotArea.SingleScale
import MandelbrotArea.SmallReturn
import MandelbrotArea.SparseRuns
import MandelbrotArea.SquareRadial
import MandelbrotArea.SummableLevels
import MandelbrotArea.SurgeryFlightResponseDual
import MandelbrotArea.SurgeryModulusReturn
import MandelbrotArea.SurgeryMomentsIdentity
import MandelbrotArea.SurgeryMomentsVariation
import MandelbrotArea.SurgeryRadialGrowing
import MandelbrotArea.SurgeryRootFloorBlockGrowth
import MandelbrotArea.SurgeryRootFloorDeepDrop
import MandelbrotArea.SurgeryRootFloorDropCount
import MandelbrotArea.SurgeryRootFloorDropObstruction
import MandelbrotArea.SurgeryRootFloorForwardStrong
import MandelbrotArea.SurgeryRootFloorLargeCharge
import MandelbrotArea.SurgeryRootFloorPrefixCharge
import MandelbrotArea.SurgeryRootFloorPrefixCoverage
import MandelbrotArea.SurgeryRootFloorSlow
import MandelbrotArea.SurgeryRootFloorSparseCoverage
import MandelbrotArea.SurgeryRootFloorSubexponential
import MandelbrotArea.SurgeryRootFloorWindowComponent
import MandelbrotArea.SurgeryYoungJets
import MandelbrotArea.TargetDensity
import MandelbrotArea.TerminalCoverage
import MandelbrotArea.ThirdBoundary
import MandelbrotArea.TipCoverage
import MandelbrotArea.TraceRowsProjection
import MandelbrotArea.TransportCoverage
import MandelbrotArea.TreeFilterCount
import MandelbrotArea.TwinCoverage
import MandelbrotArea.TwoSlopes

open Lean Elab Command

set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let trusted := [`propext, `Quot.sound, `Classical.choice]
  let mut count : Nat := 0
  let mut printed : Nat := 0
  let mut found : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if (`MandelbrotArea).isPrefixOf mod.module then
      found := found + 1
      for ci in data.constants do
        let n := ci.name
        let axs ← collectAxioms n
        for ax in axs do
          unless trusted.contains ax do throwError "{n} uses {ax}"
        count := count + 1
        if ci.isTheorem && !n.isInternal && !isPrivateName n then
          elabCommand (← `(command| #print axioms $(mkIdent n)))
          printed := printed + 1
  unless found == 8115 do throwError "Expected 8115 project modules, checked {found}"
  logInfo m!"Checked {count} declarations and printed {printed} theorem dependencies in {found} MandelbrotArea modules"
