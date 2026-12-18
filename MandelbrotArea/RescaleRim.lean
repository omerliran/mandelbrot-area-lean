module

public import MandelbrotArea.RescaleProduct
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
# Control along one circle without paying for the radial extent
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

public lemma turn_log (b : 1 ≤ B) (p : x ≠ 0) (r : ‖y‖ = B*‖x‖^2) :
    ∃ u : ℂ, 2*‖u-(Real.log B : ℂ)/2‖ ≤ π ∧ 2*‖u‖ ≤ Real.log B+π ∧
      (x*Complex.exp u)^2 = y := by
  have a := zero_lt_one.trans_le b
  have v := norm_pos_iff.mpr p
  let z := y / x^2
  have d : ‖z‖ = B := by
    unfold z
    rw [norm_div,norm_pow,r,mul_div_cancel_right₀ _ (by positivity)]
  have h : z ≠ 0 := norm_pos_iff.mp (d.symm ▸ a)
  refine ⟨Complex.log z/2,?_,?_,?_⟩
  · rw [← sub_div,norm_div,Complex.norm_two,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re,Complex.sub_im,Complex.log_re,Complex.log_im,
      Complex.ofReal_re,Complex.ofReal_im,d,sub_self,abs_zero,zero_add,sub_zero]
    exact Complex.abs_arg_le_pi _
  · rw [norm_div,Complex.norm_two,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.log_re,Complex.log_im,d,abs_of_nonneg (Real.log_nonneg b)]
    exact add_le_add le_rfl (Complex.abs_arg_le_pi _)
  rw [mul_pow,sq (Complex.exp _),← Complex.exp_add,add_halves,Complex.exp_log h]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 p)

namespace Window
variable (h : Window c n w v L R ε)
include h

public lemma chord (l : i < n) (p : x ∈ ball 0 R) (q : y ∈ ball 0 R) :
    |‖L i y-L i x‖ - slope L i * ‖y-x‖| ≤ ε*‖y-x‖ := by
  let F := fun t ↦ L i t - deriv (L i) 0*t
  have d (t) (s : t ∈ ball 0 R) : HasDerivAt F (deriv (L i) t-deriv (L i) 0) t := by
    simpa using ((h.regular i l t s).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' t).const_mul (deriv (L i) 0)))
  have a := (convex_ball (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun t s ↦ (d t s).differentiableAt) (fun t s ↦ (d t s).deriv ▸ h.flat i l t s) p q
  rw [slope,← norm_mul]
  apply (abs_norm_sub_norm_le _ _).trans
  rwa [show L i y-L i x-deriv (L i) 0*(y-x) = F y-F x by unfold F; ring]

public lemma short_arc (l : i < n) (g : j < n) (p : x ∈ ball 0 R) (q : y ∈ ball 0 R)
    (r : 2 * ‖L i y-L i x‖ ≤ π) (a : 64*ε ≤ slope L i) (b : slope L j ≤ ε) :
    ‖L j y-L j x‖ ≤ 1/8 := by
  have v := norm_nonneg (y-x)
  linarith only [r,Real.pi_lt_four,mul_le_mul_of_nonneg_right a v,
    mul_le_mul_of_nonneg_right b v,(abs_le.mp (h.chord l p q)).1,
    (abs_le.mp (h.chord g p q)).2]

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
