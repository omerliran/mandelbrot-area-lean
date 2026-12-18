module

public import MandelbrotArea.RescaleSignedFactor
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

/-!
# Controlling the derivative by sums of squares in the reciprocal plane
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

open ReturnJet.Reciprocal
namespace Signed
open ReturnJet.Reciprocal renaming coeff → weightAt, moment → signedMoment
variable {ξ ν μ : ℂ} {C : ℝ}

namespace Avoid
variable (avoid : Avoid c ξ j d)
include avoid

public lemma correction_bound (e : i < j) :
    d^2*‖correction c ξ i‖ ≤ 4*‖weightAt c i‖^2 := by
  have u := avoid.separated e
  have v := half_pos avoid.pos
  rw [correction,norm_pow,norm_div,div_pow,← mul_div_assoc,div_le_iff₀
    (sq_pos_of_pos (v.trans_le u))]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.le u 2)
    (sq_nonneg ‖weightAt c i‖)]

public theorem product_error (b : 8*energy c j ≤ d^2) :
    d^2*‖slopeProduct c ξ j-1‖ ≤ 8*energy c j := by
  induction j with
  | zero => simp [slopeProduct,energy]
  | succ j ih =>
    have o := Nat.le_succ j
    have t := (mul_le_mul_of_nonneg_left (energy_le c o) (by norm_num : (0:ℝ) ≤ 8)).trans b
    have h := ih (avoid.prior o) t
    have v : ‖slopeProduct c ξ j-1‖ ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos avoid.pos),mul_one]
      exact h.trans t
    have y : ‖slopeProduct c ξ j‖ ≤ 2 := by
      have g := norm_sub_norm_le (slopeProduct c ξ j) 1
      rw [norm_one] at g
      linarith only [v,g]
    rw [slopeProduct_step,show slopeProduct c ξ j*(1-correction c ξ j)-1 =
      slopeProduct c ξ j-1 - slopeProduct c ξ j*correction c ξ j by ring,energy_step]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg d)).trans
    rw [norm_mul,mul_add,mul_add]
    refine add_le_add h ?_
    have V := avoid.correction_bound (Nat.lt_succ_self j)
    linarith only [V,mul_le_mul_of_nonneg_right y
      (mul_nonneg (sq_nonneg d) (norm_nonneg (correction c ξ j)))]

public theorem product_bound (b : 8*energy c j ≤ d^2) :
    ‖slopeProduct c ξ j‖ ≤ 2 := by
  have v : ‖slopeProduct c ξ j-1‖ ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos avoid.pos),mul_one]
    exact (avoid.product_error b).trans b
  have g := norm_sub_norm_le (slopeProduct c ξ j) 1
  rw [norm_one] at g
  linarith only [v,g]

end Avoid

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
