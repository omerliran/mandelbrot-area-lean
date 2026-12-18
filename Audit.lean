import Lean
import MandelbrotArea.AlternatingAreas
import MandelbrotArea.BackwardExponent
import MandelbrotArea.BackwardFailures
import MandelbrotArea.CenterRecurrence
import MandelbrotArea.ClockCoverage
import MandelbrotArea.CriticalRank
import MandelbrotArea.DirectBoundary
import MandelbrotArea.DiskJetOscillation
import MandelbrotArea.DistortionGain
import MandelbrotArea.DistortionRim
import MandelbrotArea.DistortionSurgery
import MandelbrotArea.DoubleCoverage
import MandelbrotArea.Dyadic
import MandelbrotArea.EscapeWindow
import MandelbrotArea.ExceptionalIntegral
import MandelbrotArea.ExceptionalReduction
import MandelbrotArea.GenericCoverage
import MandelbrotArea.HankelEndpoint
import MandelbrotArea.HeightAreas
import MandelbrotArea.InfiniteSatellites
import MandelbrotArea.LauricellaRadial
import MandelbrotArea.MissedReturns
import MandelbrotArea.NonrecurrentNull
import MandelbrotArea.OpenExceptions
import MandelbrotArea.OptimalSublevel
import MandelbrotArea.PairedCoverage
import MandelbrotArea.PeerExtraction
import MandelbrotArea.PerturbCriterion
import MandelbrotArea.PerturbTest
import MandelbrotArea.PushInverseFind
import MandelbrotArea.PushObstruction
import MandelbrotArea.PushRealCoverage
import MandelbrotArea.PushRealPolynomial
import MandelbrotArea.PushRingPowers
import MandelbrotArea.QuarticEquation
import MandelbrotArea.RadialSumComposite
import MandelbrotArea.RadialSumEven
import MandelbrotArea.RadialSumIndependent
import MandelbrotArea.RadialSumMoments
import MandelbrotArea.RadicalLength
import MandelbrotArea.RealAnyGap
import MandelbrotArea.RealFixedGap
import MandelbrotArea.RealTravel
import MandelbrotArea.RecordCore
import MandelbrotArea.RecoverCutoff
import MandelbrotArea.RelativeGeneric
import MandelbrotArea.Remainder
import MandelbrotArea.RenormCover
import MandelbrotArea.RimReturnCoefficients
import MandelbrotArea.RimReturnProduct
import MandelbrotArea.SatelliteBudget
import MandelbrotArea.SingleDifferential
import MandelbrotArea.SingleScale
import MandelbrotArea.SmallReturn
import MandelbrotArea.SparseRuns
import MandelbrotArea.SquareRadial
import MandelbrotArea.SummableLevels
import MandelbrotArea.SurgeryBlocks
import MandelbrotArea.TargetDensity
import MandelbrotArea.TerminalCoverage
import MandelbrotArea.ThirdBoundary
import MandelbrotArea.ThirdMoment
import MandelbrotArea.TipCoverage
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
  unless found == 2240 do throwError "Expected 2240 project modules, checked {found}"
  logInfo m!"Checked {count} declarations and printed {printed} theorem dependencies in {found} MandelbrotArea modules"
