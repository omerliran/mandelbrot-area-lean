module

public import MandelbrotArea.RescaleCentral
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
# Growth of the orbit and of its spatial derivative across a transferred return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Branch
variable (h : Branch c n q B d)
include h

public theorem outside (a : dist x c = d) :
    d*‖dyn c q‖ ≤ 8*‖(quad c)^[q] x‖ := by
  have e : d ≤ B*d := by
    linarith only [h.positive,mul_le_mul_of_nonneg_right h.large h.positive.le]
  have t : d*‖deriv ((quad c)^[q]) c‖/4 ≤ dist ((quad c)^[q] x) ((quad c)^[q] c) := by
    by_contra! v
    obtain ⟨y,u,z⟩ := koebe_quarter' ((iterate_entire c q).mono (subset_univ _))
      (h.univalent.mono (ball_subset_ball e)) (mem_ball.mpr v)
    have w : x ∈ ball c (B*d) := mem_ball.mpr (a.trans_lt (by
      linarith only [h.positive,mul_le_mul_of_nonneg_right h.large h.positive.le]))
    have g := h.univalent (ball_subset_ball e u) w z
    exact (mem_ball.mp u).ne (g ▸ a)
  rw [(state c c q).2.deriv,← critical_eq] at t
  change d*‖dyn c q‖/4 ≤ _ at t
  have g := dist_triangle ((quad c)^[q] x) 0 (critical q c)
  rw [dist_zero_left,dist_zero_right] at g
  linarith only [t,g,h.offset,mul_le_mul_of_nonneg_right h.large (norm_nonneg (critical q c)),
    norm_nonneg ((quad c)^[q] x)]

public theorem across (a : d = sqsize c c i) (g : i+1+q = j) :
    d*‖dyn c q‖ ≤ 8*‖critical j c‖ := by
  have u := h.outside (x:=critical (i+1) c) (by
    rw [a,critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,sqsize])
  rwa [critical_eq,← iterate_add_apply,Nat.add_comm,g,← critical_eq] at u

/-- Multiplicative growth along the actual critical orbit. -/
public theorem derivative (s : NoShort c n) (a : d = sqsize c c i) (g : i+1+q = j) :
    B*‖dyn c (i+1)‖ ≤ 128*‖dyn c (j+1)‖ := by
  have e : j = q + (i+1) := by omega
  have t := h.variation (x:=critical (i+1) c) (by
    rw [a,critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,sqsize])
  have r := h.across a g
  have k := mul_le_mul_of_nonneg_right r (norm_nonneg (dyn c q))
  have y := mul_le_mul_of_nonneg_left t (norm_nonneg (critical j c))
  have z : B ≤ 256*‖critical j c‖*‖deriv ((quad c)^[q]) (critical (i+1) c)‖ :=
    by linarith only [k,y,h.gain s]
  rw [critical_step c j,show dyn c j = deriv ((quad c)^[q]) (critical (i+1) c) *
    dyn c (i+1) by rw [e,dyn_add],norm_mul]
  linarith only [mul_le_mul_of_nonneg_right z (norm_nonneg (dyn c (i+1)))]

end Branch

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
