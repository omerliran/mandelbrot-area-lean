module

public import MandelbrotArea.FreeRadii
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The second derivative in the dynamical plane at a center

The odd disk has zero second derivative. Its univalent pullback
therefore detects the normalized second derivative of the iterate.
The constant 4 comes from the second coefficient bound alone.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Free

variable (h : Free a n g)
include h

public lemma second_zero : deriv (deriv g) 0 = 0 := by
  let s := fun z : ℂ ↦ -z
  have o : AnalyticAt ℂ s 0 := analyticAt_id.neg
  have f := h.analytic 0 Charts.center_mem
  have l : AnalyticAt ℂ g (s 0) := by simpa [s] using f
  have d : deriv s = fun _ ↦ (-1:ℂ) := funext fun x ↦ (hasDerivAt_id' x).neg.deriv
  have e : (g ∘ s) =ᶠ[𝓝 0] s ∘ g := by
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    exact h.symmetric z hz
  have m := e.deriv.deriv_eq
  rw [Univalent.second_comp l o,Univalent.second_comp (by rwa [h.origin]) f,d] at m
  simp only [s,neg_zero,deriv_const'] at m
  linear_combination m / 2

public theorem scaled (e : critical n a = 0) :
    ‖deriv (deriv ((quad a)^[n])) a‖ * ‖deriv g 0‖ ≤ 4 * ‖dyn a n‖^2 := by
  obtain ⟨f,k,i,s,y⟩ := h.lifted e
  have t : (quad a)^[n] ∘ f =ᶠ[𝓝 0] g := mem_of_superset (ball_mem_nhds _ one_pos) y
  have b := k 0 Charts.center_mem
  have j := iterate_entire a n (f 0) (mem_univ _)
  have u := t.deriv_eq
  have w := t.deriv.deriv_eq
  rw [deriv_comp _ j.differentiableAt b.differentiableAt,s,(state _ _ _).2.deriv] at u
  rw [Univalent.second_comp j b,s,(state _ _ _).2.deriv,h.second_zero] at w
  have v := Univalent.bieberbach_ratio k i
  have p := norm_pos_iff.mpr (i.deriv_ne_zero isOpen_ball Charts.center_mem b)
  rw [norm_div,div_le_iff₀ p] at v
  have l := congrArg norm (eq_neg_of_add_eq_zero_left w)
  simp only [norm_mul,norm_pow,norm_neg] at l
  rw [← u,norm_mul,dyn]
  apply (mul_le_mul_iff_left₀ p).mp
  calc
    _ = ‖(orbit a a n).2‖ * (‖deriv (deriv ((quad a)^[n])) a‖ * ‖deriv f 0‖ ^ 2) := by ring
    _ ≤ _ := by
      rw [l]
      linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg ‖(orbit a a n).2‖)]

end Free

public theorem dynamical_le (e : critical n a = 0) (v : ∀ j < n, critical j a ≠ 0) :
    ‖deriv (deriv ((quad a)^[n])) a‖ ≤ 4 * ‖dyn a n‖^3 := by
  by_contra! t
  have p : 0 < ‖deriv (deriv ((quad a)^[n])) a‖ := lt_of_le_of_lt (by positivity) t
  obtain ⟨g,h,l⟩ := Free.radius e v ((div_lt_one p).mpr t)
  have y := mul_le_mul_of_nonneg_right (h.scaled e) (norm_nonneg (dyn a n))
  rw [div_lt_iff₀ p] at l
  linarith

end
end MandelbrotArea.Periods.ReturnJet
