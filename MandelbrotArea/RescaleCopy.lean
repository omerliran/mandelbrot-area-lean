module

public import MandelbrotArea.RescaleBlocker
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
# A copy of every short derivative inside a longer transition
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace TwoMinima
variable (h : TwoMinima c n K i j l)
include h

public lemma disk_prefix (u : m ≤ l) : InjOn ((quad c)^[m])
    (ball c (10^126*K^2*‖critical i c‖^2)) := by
  rw [critical_eq]
  exact h.step.scale.prefix_injective (u.trans h.shorter.le)

public lemma copied (s : c ∉ attracting) (k : 1 ≤ K) (u : m ≤ l) :
    ‖dyn c (i+1+m+1)‖ ≤ 4*‖dyn c (i+1)‖*‖dyn c (m+1)‖ := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have a : (16:ℝ) ≤ 10^126*K^2 := by linarith only [one_le_pow₀ k (n:=2)]
  have d : dist (critical (i+1) c) c = ‖critical i c‖^2 := by
    rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,
      norm_pow,← critical_eq]
  have f : 8*dist (critical (i+1) c) c < 10^126*K^2*‖critical i c‖^2 := by
    rw [d]
    exact mul_lt_mul_of_pos_right (by linarith only [a]) (by positivity)
  obtain ⟨b,y⟩ := physical_growth ((iterate_entire c m).mono (subset_univ _)) (h.disk_prefix u) f
  have t := h.step.scale.slope_bound (u.trans_lt h.shorter)
  rw [sqsize,← critical_eq] at t
  rw [d,(state c c m).2.deriv,← critical_eq] at b
  change _ ≤ 2*‖critical i c‖^2*‖dyn c m‖ at b
  rw [(state c c m).2.deriv] at y
  change _ ≤ 2*‖dyn c m‖ at y
  have v := dist_triangle ((quad c)^[m] (critical (i+1) c)) (critical m c) 0
  rw [dist_zero_right,dist_zero_right] at v
  have j : ‖(quad c)^[m] (critical (i+1) c)‖ ≤ 2*‖critical m c‖ := by
    linarith only [b,t,v,norm_nonneg (critical m c),
      mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ ‖critical i c‖^2 * ‖dyn c m‖)]
  rw [critical_eq,← iterate_add_apply,← critical_eq] at j
  rw [Nat.add_comm (i+1) m,critical_step c (m+(i+1)),dyn_add c (i+1) m,norm_mul,
    critical_step c m]
  have v' := mul_le_mul j y (norm_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right v' (norm_nonneg (dyn c (i+1)))]

public lemma outside_copy (s : c ∉ attracting) (k : 1 ≤ K) (u : m ≤ l) :
    K^2*‖critical i c‖^2 ≤ dist (critical (n-m) c) c := by
  have e := h.index
  have g := h.step.lt
  have b := (h.first s k).2 (n-m-1) (by omega) (by omega)
  rw [show n-m=n-m-1+1 by omega,critical_eq (n-m-1+1),iterate_succ_apply',quad,
    dist_eq_norm,add_sub_cancel_right,norm_pow,← critical_eq,← mul_pow]
  exact pow_le_pow_left₀ (by have := one_pos.trans_le k; positivity) b 2

end TwoMinima

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
