module

public import MandelbrotArea.RescaleSignedPredict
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
# Two-sided derivative comparison at an actual landing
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

public lemma reciprocal_norm (r : ξ*z^2 = 1) : ‖ξ‖*‖z‖^2 = 1 := by
  simpa only [norm_mul,norm_pow,norm_one] using congrArg norm r

/-- In this form no signed sum appears in the main term of the
derivative. Its contribution determines the location of the zero. -/
public theorem terminal_exact (s : c ∉ attracting) (r : ξ*z^2 = 1)
    (p : ∀ i < j, slope c ξ i + weightAt c i ≠ 0)
    (e : (quad c)^[j+1] z = 0) :
    mulAt c z (j+1) * z^3 * dyn c j = 2*(critical j c)^2 * slopeProduct c ξ j := by
  have h := factor_exact s r p
  have w := LocalSize.no_zero s j
  have q := regular s j
  have v : z ≠ 0 := by rintro rfl;norm_num at r
  have b : ξ = 1/z^2 := (eq_div_iff (pow_ne_zero _ v)).mpr r
  rw [landing s r p e,weightAt,b] at h
  field_simp at h
  rw [b]
  linear_combination h

namespace Avoid
variable (avoid : Avoid c ξ j d)
include avoid

public theorem terminal (s : c ∉ attracting) (r : ξ*z^2 = 1)
    (e : (quad c)^[j+1] z = 0) (b : 8*energy c j ≤ d^2) :
    ‖mulAt c z (j+1)‖*‖z‖^3*‖dyn c j‖ ≤ 4*‖critical j c‖^2 := by
  have t := congrArg norm (terminal_exact s r avoid.ne e)
  simp only [norm_mul,norm_pow,Complex.norm_two] at t
  rw [t]
  linarith only [mul_le_mul_of_nonneg_right (avoid.product_bound b) (sq_nonneg ‖critical j c‖)]

public theorem two_sided (s : c ∉ attracting) (r : ξ*z^2 = 1)
    (e : (quad c)^[j+1] z = 0) (b : 16*energy c j ≤ d^2) :
    ‖critical j c‖^2 ≤ ‖mulAt c z (j+1)‖*‖z‖^3*‖dyn c j‖ ∧
      ‖mulAt c z (j+1)‖*‖z‖^3*‖dyn c j‖ ≤ 3*‖critical j c‖^2 := by
  have t := congrArg norm (terminal_exact s r avoid.ne e)
  simp only [norm_mul,norm_pow,Complex.norm_two] at t
  rw [t]
  have y : ‖slopeProduct c ξ j-1‖ ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos avoid.pos)
    linarith only [b,avoid.product_error (by linarith only [b,energy_nonneg c j])]
  have u := norm_sub_norm_le (slopeProduct c ξ j) 1
  have v := norm_sub_norm_le 1 (slopeProduct c ξ j)
  rw [norm_one] at u
  rw [norm_one,norm_sub_rev] at v
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (v.trans y) (sq_nonneg ‖critical j c‖)]
  linarith only [mul_le_mul_of_nonneg_right (u.trans y) (sq_nonneg ‖critical j c‖)]

end Avoid

end Signed

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
