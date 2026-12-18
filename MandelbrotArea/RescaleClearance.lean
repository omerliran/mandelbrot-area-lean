module

public import MandelbrotArea.RescaleCompare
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
# Clearance, derivative products and return scales at a transition
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Ramified Landing FullPull
namespace Branch
variable (h : Branch c n q B d)
include h

public lemma separation (s : NoShort c n) (l : i < q) :
    B < 46 * ‖critical i c‖ * ‖dyn c q‖ := by
  have b : 0 < B := by linarith only [h.large]
  have a := mul_lt_mul_of_pos_left (h.gain s) b
  have u := mul_le_mul_of_nonneg_right (h.earlier s l) (sq_nonneg ‖dyn c q‖)
  have v := mul_nonneg (sq_nonneg ‖critical i c‖) (sq_nonneg ‖dyn c q‖)
  by_contra! e
  linarith only [a,u,v,pow_le_pow_left₀ (by positivity) e 2]

public lemma deep (s : NoShort c n) (l : i < q) (r : ‖dyn c (q+1)‖ ≤ A) :
    B * ‖critical q c‖ ≤ 23 * A * ‖critical i c‖ := by
  rw [critical_step] at r
  have z := h.separation s l
  linarith only [mul_le_mul_of_nonneg_right z.le (norm_nonneg (critical q c)),
    mul_le_mul_of_nonneg_right r (norm_nonneg (critical i c))]

public theorem slow (u : ‖dyn c (q+1)‖ ≤ A) :
    ∃ z, B * ‖z‖^2 < d ∧ Slow c z (q+1) (32*A+1) 1 := by
  obtain ⟨z,a,t,b⟩ := h.central
  have v := (h.compare a t).1
  refine ⟨z,t,a,?_,?_⟩
  · intro j l
    rw [one_mul]
    by_cases k : j = 0
    · subst j; simp
    have w := b j (by omega) (by omega)
    by_contra! r
    linarith only [w,t,mul_le_mul_of_nonneg_right h.large (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_right h.large h.positive.le,h.positive,
      pow_lt_pow_left₀ r (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)]
  · linarith only [v,u,sq_nonneg (‖mulAt c z (q+1)‖-1),norm_nonneg (dyn c (q+1))]

end Branch

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
