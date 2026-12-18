module

public import MandelbrotArea.RescaleCrossingCost
public import MandelbrotArea.RescaleAccurate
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
# A derivative bound without an injective disk or a chosen inverse orbit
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

/-- On the inner half of a disk free of depth i preimages, every
terminal value is at least 1/32 of the least critical value so far. -/
public lemma terminal_floor (p : 0 < r)
    (v : ∀ j ≤ i, 32*r ≤ ‖critical j a‖)
    (u : ∀ z ∈ ball a R, (quad a)^[i] z ≠ 0) (x₀ : x ∈ ball a (R/2)) :
    r ≤ ‖(quad a)^[i] x‖ := by
  by_contra! b
  obtain ⟨z,h,w⟩ := Growth.accurate_zero p rfl b v
  have l : dist z x ≤ dist x a := by
    apply le_of_mul_le_mul_left _ p
    exact w.trans (mul_le_mul_of_nonneg_right b.le dist_nonneg)
  exact u _ (mem_ball.mpr (by linarith only [mem_ball.mp x₀,l,dist_triangle z x a])) h

public lemma reciprocal_slope (p : 0 < r) (q : 0 < R)
    (v : ∀ j ≤ i, 32*r ≤ ‖critical j a‖)
    (u : ∀ z ∈ ball a R, (quad a)^[i] z ≠ 0) :
    r * R * ‖dyn a i‖ ≤ 4 * ‖critical i a‖^2 := by
  let F (x : ℂ) := ((quad a)^[i] x)⁻¹
  have b (x) (t : x ∈ ball a (R/2)) : (quad a)^[i] x ≠ 0 :=
    norm_pos_iff.mp (p.trans_le (terminal_floor p v u t))
  have x₀ := mem_ball_self (x:=a) (half_pos q)
  have w (x) (t : x ∈ ball a (R/2)) : ‖F x‖ ≤ 1 / r := by
    unfold F
    rw [norm_inv,← one_div]
    exact one_div_le_one_div_of_le p (terminal_floor p v u t)
  have H : MapsTo F (ball a (R/2)) (closedBall (F a) (2/r)) := by
    intro x t
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (w x t) (w a x₀)).trans (by rw [← add_div,one_add_one_eq_two]))
  have V : AnalyticOnNhd ℂ F (ball a (R/2)) :=
    fun x t ↦ (iterate_entire a i x (mem_univ _)).inv (b x t)
  have S := Complex.norm_deriv_le_div_of_mapsTo_ball V.differentiableOn H (half_pos q)
  have U : deriv F a = -dyn a i / ((quad a)^[i] a)^2 :=
    ((state a a i).2.fun_inv (b a x₀)).deriv
  rw [U,norm_div,norm_neg,norm_pow,← critical_eq] at S
  have e : 0 < ‖critical i a‖ := by linarith only [p,v _ le_rfl]
  field_simp at S
  linarith only [S]

public theorem free_slope (q : 0 < R) (k : 0 < K)
    (u : ∀ z ∈ ball a R, (quad a)^[i] z ≠ 0)
    (v : ∀ j ≤ i, ‖critical i a‖ ≤ K * ‖critical j a‖)
    (e : ‖critical i a‖^2 ≤ B * R) :
    ‖dyn a (i+1)‖ ≤ 256*K*B := by
  have p : 0 < ‖critical i a‖ := by
    rw [critical_eq]; exact norm_pos_iff.mpr (u _ (mem_ball_self q))
  let r := ‖critical i a‖/(32*K)
  have Y : 0 < r := by unfold r;positivity
  have T : 32*K*r = ‖critical i a‖ := by unfold r;rw [mul_div_cancel₀ _ (by positivity)]
  have d (j) (l : j ≤ i) : 32*r ≤ ‖critical j a‖ := by
    apply le_of_mul_le_mul_left _ k
    linarith only [T,v j l]
  have J := reciprocal_slope Y q d u
  rw [critical_step]
  apply le_of_mul_le_mul_left _ q
  linarith only [mul_le_mul_of_nonneg_left J k.le,
    mul_le_mul_of_nonneg_left e k.le,congrArg (· * (R*‖dyn a i‖)) T]

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
