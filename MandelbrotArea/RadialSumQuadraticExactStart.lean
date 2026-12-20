module

public import MandelbrotArea.RadialSumQuadraticDisk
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
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Isolate all corrections of period at least three
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

/-- Propagation beginning with the two exact component charts. -/
@[expose] public def exactStart : ℝ := π*(239*alpha-494*beta+255*gamma)/1024

public lemma exact_start_eq : exactStart = finitePart + correction disk := by
  rw [disk_correction,finitePart,exactStart]
  ring

@[expose] public def remaining (U : ↑components) :=
  if 2 < period U then correction U else 0

public lemma remaining_eq (U : ↑components) :
    remaining U = correction U - if U = disk then correction disk else 0 := by
  by_cases h : U = disk
  · subst U
    norm_num [remaining,disk_period]
  rw [ite_eq_right h,sub_zero,remaining]
  split
  · rfl
  next q =>
    have u := period_pos U
    have t : period U ≠ 2 := fun y ↦ h (Candidate.Four.two_unique y disk_period)
    rw [only_first.mp (by omega : period U = 1),correction_first]

public theorem remaining_total :
    HasSum remaining (volume.real attracting - exactStart) := by
  rw [exact_start_eq,← sub_sub]
  exact (correction_total.sub (hasSum_ite_eq disk (correction disk))).congr_fun remaining_eq

public theorem exact_split :
    volume.real attracting = exactStart + ∑' U, remaining U := by
  rw [remaining_total.tsum_eq,add_sub_cancel]

public theorem exact_sum :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * ((exactStart + ∑' U, remaining U : ℝ) : ℂ) := by
  rw [unweighted,← finite_part,← exact_split]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
