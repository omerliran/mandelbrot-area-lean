module

public import MandelbrotArea.RadialSumCandidateGridAdaptiveFinal
public import MandelbrotArea.RadialSumCandidateGridHigh1
public import MandelbrotArea.RadialSumCandidateGridHigh2
public import MandelbrotArea.RadialSumCandidateGridHigh3
public import MandelbrotArea.RadialSumCandidateGridHigh4
public import MandelbrotArea.RadialSumCandidateGridHigh5
public import MandelbrotArea.RadialSumCandidateGridHigh6
public import MandelbrotArea.RadialSumCandidateGridHigh7
public import MandelbrotArea.RadialSumCandidateGridHigh8
public import MandelbrotArea.RadialSumCandidateGridHigh9
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The high-period part of the odd-area certificate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

namespace Blocks

public theorem high_packet :
    Packet (fun n ↦ 19 ≤ n) 6
      (-7770675568902916283677847627294075626569627356208558085007249638955617140820833992704)
      (850911088921145588886467698888556181660569808613553346607810026690640104644244234817) 329801650 := by
  have q := Adaptive.sound 6
  exact ((((((((High1.proof q).append
    (High2.proof q)).append
    (High3.proof q)).append
    (High4.proof q)).append
    (High5.proof q)).append
    (High6.proof q)).append
    (High7.proof q)).append
    (High8.proof q)).append
    (High9.proof q)

end Blocks

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
