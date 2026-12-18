module

public import MandelbrotArea.RescaleMesh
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# A gap between adjacent logarithm sheets
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

variable {M : ℝ}
open Complex (exp)

public lemma log_window :
    ∃ b : ℝ, 0 < b ∧ ∀ u : ℂ, dist u 1 < b → ‖Complex.log u‖ < 1 := by
  have a : AnalyticAt ℂ Complex.log (1:ℂ) :=
    analyticAt_id.clog (by simp)
  obtain ⟨b,p,t⟩ := Metric.continuousAt_iff.mp a.continuousAt _ one_pos
  refine ⟨b,p,fun u h ↦ ?_⟩
  simpa only [Complex.log_one,dist_zero_right] using t h

public lemma heights (p : ‖Complex.log (exp z/exp x)‖ < 1) :
    z.im - x.im < 1 ∨ 5 < z.im - x.im := by
  let v := Complex.log (exp z/exp x)
  have a : exp (z-x) = exp v := by
    rw [Complex.exp_sub,Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _))]
  obtain ⟨m,t⟩ := Complex.exp_eq_exp_iff_exists_int.mp a
  have h := congrArg Complex.im t
  rw [Complex.sub_im,Complex.add_im,← mul_assoc,Complex.mul_I_im,
    Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero] at h
  have j : (2*(π:ℂ)).re = 2*π := by simp
  rw [j] at h
  obtain ⟨e,f⟩ := abs_lt.mp ((Complex.abs_im_le_norm v).trans_lt p)
  by_cases k : m ≤ 0
  · left
    have u : (m:ℝ) ≤ 0 := by exact_mod_cast k
    linarith only [h,f,mul_nonpos_of_nonpos_of_nonneg u Real.pi_pos.le]
  right
  have u : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  linarith only [h,e,Real.pi_gt_three,mul_le_mul_of_nonneg_right u Real.pi_pos.le]

public lemma vertical (M : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ z x : ℂ, ‖x‖ ≤ M → dist (exp z) (exp x) < b →
      z.im - x.im < 1 ∨ 5 < z.im - x.im := by
  obtain ⟨r,p,h⟩ := log_window
  refine ⟨r * Real.exp (-M),by positivity,fun z x t q ↦ heights (h _ ?_)⟩
  have a := (abs_le.mp ((Complex.abs_re_le_norm x).trans t)).1
  rw [dist_eq_norm,div_sub_one (Complex.exp_ne_zero _),norm_div,← dist_eq_norm,
    div_lt_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _)),Complex.norm_exp]
  exact q.trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) p.le)

public lemma variation (j : r ≤ 1) (p : dist z x ≤ r) (t : ‖x‖ ≤ M) :
    dist (exp z) (exp x) ≤ Real.exp M * (2*r) := by
  have b : ‖z-x‖ ≤ r := (dist_eq_norm _ _).symm.trans_le p
  rw [dist_eq_norm,show exp z - exp x = exp x * (exp (z-x)-1) by
    rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one],norm_mul,Complex.norm_exp]
  exact mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm x).trans t))
    ((Complex.norm_exp_sub_one_le (b.trans j)).trans (by linarith only [b]))
    (norm_nonneg _) (by positivity)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
