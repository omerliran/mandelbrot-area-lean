module

public import MandelbrotArea.RescaleLog
public import MandelbrotArea.RescaleRatio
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
# Expansion across the last return on the original orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Two
variable {H : ℝ} (h : Two c w n B i j l)
include h

public lemma origin_lower (s : c ∈ exceptional) :
    1 < 32*sqsize c w j*‖dyn c l‖^2 := by
  have t := h.tail.gain (fun _ _ g ↦ s.2 (mem_iUnion.mpr ⟨_,g⟩))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ B by linarith only [h.big])
  linarith only [t]

public lemma fast (s : c ∈ exceptional) : B < 10^6 * ‖dyn c l‖ := by
  have a := h.origin_lower s
  have f := pow_le_pow_left₀
    (by have := h.big; positivity : 0 ≤ B*‖(quad c)^[j] w‖) h.small 2
  rw [mul_pow] at f
  have v : B^2*sqsize c w j ≤ 10000^2 := f
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [mul_lt_mul_of_pos_left a (by have := h.big; positivity : 0 < B^2),
    mul_le_mul_of_nonneg_right v (sq_nonneg ‖dyn c l‖),sq_nonneg ‖dyn c l‖]

public lemma double_free (t : Transported c w n H) (b : price H (10^10) ≤ 2*B^2)
    (r : m < l) (a : z ∈ ball c (10^10*max (sqsize c w j) (sqsize c c j))) :
    (quad c)^[m] z ≠ 0 := by
  intro v
  have g : j+1+m < n := by have := h.index; omega
  have k : (1:ℝ) ≤ 10^10 := by norm_num
  have y := h.step.last m g z v
  have u := t.farther k g v
    ((mul_le_mul_of_nonneg_right b h.radius_pos.le).trans_lt y)
  rw [mem_ball,mul_max_of_nonneg _ _ (zero_le_one.trans k)] at a
  exact a.not_ge (max_le ((mul_le_mul_of_nonneg_right
    (by nlinarith only [h.big] : 10^10 ≤ 2*B^2) h.radius_pos.le).trans y.le) u.le)

public theorem accelerates (s : c ∈ exceptional) (t : Transported c w n H)
    (b : price H (10^10) ≤ 2*B^2) :
    B < 10^18 * ‖deriv ((quad c)^[l]) (critical (j+1) c)‖^2 := by
  obtain ⟨u,v⟩ := terminal_zero h.root h.index
  let d := max (sqsize c w j) (sqsize c c j)
  have p : 0 < d := h.radius_pos.trans_le (le_max_left _ _)
  have y : dist (critical (j+1) c) c ≤ d := by
    rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact le_max_right _ _
  have a := last_derivative s p h.pos (fun _ r _ z ↦ h.double_free t b r z)
    u (v.trans_le (le_max_left _ _)) y
  have k := h.origin_lower s
  have l' : sqsize c w j ≤ d := le_max_left _ _
  linarith only [h.fast s,mul_le_mul_of_nonneg_right k.le (norm_nonneg (dyn c l)),
    mul_le_mul_of_nonneg_right l' (by positivity : 0 ≤ ‖dyn c l‖^3),a,
    sq_nonneg ‖deriv ((quad c)^[l]) (critical (j+1) c)‖]

end Two

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
