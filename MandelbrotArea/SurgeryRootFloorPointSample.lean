module

public import MandelbrotArea.SurgeryRootFloorBackward
public import MandelbrotArea.RimReturnGapRotorDrift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Sampling the reciprocal derivatives near an arbitrary point
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

/-- Mass of reciprocal derivatives for an orbit starting at x. -/
@[expose] public def from_point (c x : ℂ) (m : ℕ) :=
  ∑ j ∈ Finset.range (m+1), ‖mulAt c x j‖⁻¹

public lemma at_mul (c : ℂ) (j : ℕ) : Continuous (fun x ↦ mulAt c x j) :=
  ((continuous_orbit j).comp (continuous_const.prodMk continuous_id)).snd

public lemma weight_copy (s : InfiniteReturns c) (x : ℂ) (j : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ i, critical i c = y →
      ‖dyn c i‖⁻¹*‖mulAt c x j‖⁻¹ ≤ 2*‖dyn c (j+i)‖⁻¹ := by
  by_cases u : mulAt c x j = 0
  · exact Eventually.of_forall fun y i _ ↦ by
      rw [u,norm_zero,inv_zero,mul_zero]
      positivity
  have p := norm_pos_iff.mpr u
  have Z : ∀ᶠ y in 𝓝 x, ‖mulAt c y j‖ < 2*‖mulAt c x j‖ :=
    (at_mul c j).norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖mulAt c x j‖ < _
      linarith only [p]))
  filter_upwards [Z] with y v i h
  rw [← mul_inv,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr (s.nonzero i)) p)
      (norm_pos_iff.mpr (s.nonzero _)),one_mul,
    Visits.chain_rule (Nat.le_add_left i j),Nat.add_sub_cancel_right,h,norm_mul]
  linarith only [mul_le_mul_of_nonneg_right v.le (norm_nonneg (dyn c i))]

public structure AtSample (c x : ℂ) (m : ℕ) (r : ℝ) : Prop where
  gap : ∀ {i j : ℕ}, dist (critical i c) x ≤ r → dist (critical j c) x ≤ r →
    i < j → m+i < j
  copy : ∀ {i : ℕ}, dist (critical i c) x ≤ r →
    ‖dyn c i‖⁻¹*from_point c x m ≤ 2*∑ k ∈ Finset.range (m+1), ‖dyn c (k+i)‖⁻¹

end
end MandelbrotArea.Periods.Surgery.RootFloor
