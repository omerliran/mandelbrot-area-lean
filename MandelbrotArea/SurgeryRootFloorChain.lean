module

public import MandelbrotArea.SurgeryRootFloorBend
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
# Parameter derivatives of the complex partial sums
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {b : ℕ → ℝ} {S T : ℝ}

/-- The derivative in the parameter uses the spatial derivatives at
the same parameter. All sums on the right exclude the index i. -/
public theorem inverse_motion (s : dyn c i ≠ 0) :
    HasDerivAt (fun a ↦ (dyn a i)⁻¹)
      (partialSum c i * bend c i - (dyn c i)⁻¹ * bendSum c i) c := by
  induction i with
  | zero =>
    simp only [partialSum,bendSum,Finset.sum_range_zero,zero_mul,mul_zero,sub_zero]
    exact hasDerivAt_const c ((1:ℂ)⁻¹)
  | succ i ih =>
    have q := Return.dyn_before s (Nat.le_succ _)
    have p := next_nonzero s
    have H : (fun a ↦ (dyn a (i+1))⁻¹) =
        (fun a ↦ (dyn a i)⁻¹)/(fun a ↦ 2*critical i a) := by
      funext a
      simp only [dyn_succ,Pi.div_apply,mul_inv_rev,div_eq_mul_inv]
    rw [H]
    have P : HasDerivAt (critical i) (partialSum c (i+1)*dyn c i) c := by
      rw [partialSum,← ratio_up_to q,div_mul_cancel₀ _ q]
      exact (critical_entire _ _).hasDerivAt
    convert (ih q).div (P.const_mul 2) (mul_ne_zero (by norm_num) p) using 1
    rw [bendSum_step,bend_step s,dyn_succ,partialSum_step]
    field_simp
    ring

/-- The correction term makes the parameter derivative telescope. -/
@[expose] public def swing (c : ℂ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (partialSum c j + partialSum c (j+1)) * bend c j

public theorem partial_motion (s : dyn c n ≠ 0) :
    HasDerivAt (fun a ↦ partialSum a (n+1))
      (swing c (n+1) - partialSum c (n+1) * bendSum c (n+1)) c := by
  suffices V : ∀ i ≤ n+1, HasDerivAt (fun a ↦ partialSum a i)
      (swing c i - partialSum c i * bendSum c i) c from V _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    simp only [swing,partialSum,bendSum,Finset.sum_range_zero,zero_mul,sub_zero]
    exact hasDerivAt_const _ _
  | succ i ih =>
    intro l
    have D := Return.dyn_before s (Nat.le_of_succ_le_succ l)
    have H : (fun a ↦ partialSum a (i+1)) =
        (fun a ↦ partialSum a i) + fun a ↦ (dyn a i)⁻¹ := funext fun _ ↦ partialSum_step
    rw [H]
    convert (ih (Nat.le_of_succ_le l)).add (inverse_motion D) using 1
    rw [swing,Finset.sum_range_succ,partialSum_step,bendSum_step,swing]
    ring

end
end MandelbrotArea.Periods.Surgery.RootFloor
