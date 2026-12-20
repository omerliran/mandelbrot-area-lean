module

public import MandelbrotArea.RadialSumWeightedBandError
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
# Four explicit area bounds after counting every component through period twenty-one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Band
open Candidate.Parity

/-- The implications below keep the four input bounds explicit.
They come from the integer checker outside Lean. -/
public theorem inventory_test
    (a : 0.08350893583966712196 ≤ oddPart)
    (b : 0.21150615121796282481 ≤ masses 1 0)
    (c : 0.02682957523108528490 ≤ masses 2 0)
    (d : 0.00664811165079843442 ≤ masses 3 1)
    (v : volume.real attracting ≤ 1.50659188851285416880) :
    -0.001251943912652548 < pieces 2 0 ∧ pieces 2 0 < -0.001250021712897727 := by
  obtain ⟨l,h⟩ := four_error (R:=0.000001869477168039) a b c d
    (by linarith only [v,Real.pi_gt_d20])
  unfold partialFour at l h
  constructor
  · linarith only [l,Real.pi_lt_d20,odd_weight_bounds.2,odd_pi_bounds.2]
  · linarith only [h,Real.pi_gt_d20,odd_weight_bounds.1,odd_pi_bounds.1]

public theorem inventory_candidates
    (a : 0.08350893583966712196 ≤ oddPart)
    (b : 0.21150615121796282481 ≤ masses 1 0)
    (c : 0.02682957523108528490 ≤ masses 2 0)
    (d : 0.00664811165079843442 ≤ masses 3 1)
    (v : (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) ∈
      ({Candidate.radial,oddRadial} : Set ℂ)) :
    (∑' n : ℕ, if 4 ∣ n ∧ ¬ 8 ∣ n then Affine.balance n else 0)
      ∈ Ioo (-0.001251943912652548) (-0.001250021712897727) := by
  rw [exact_band]
  apply inventory_test a b c d
  rcases v with h|h
  · rw [Candidate.area_iff.mp h]
    linarith only [Candidate.area_bounds.2]
  · rw [odd_iff.mp h]
    linarith only [odd_area_bounds.2]

end Band

end Weighted

end
end MandelbrotArea.Periods.RadialSum
