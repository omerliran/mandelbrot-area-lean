module

public import MandelbrotArea.RescaleCopy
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
# A simultaneous distance and derivative bound at a short prefix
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

public lemma reach (s : c ∉ attracting) (k : 1 ≤ K) (p : 0 < r)
    (a : 4*‖critical j c‖^2*‖deriv ((quad c)^[l]) (critical (j+1) c)‖ < r) :
    ∃ m ≤ l, dist (critical m c) (critical n c) < r ∧
      K^2*‖critical i c‖^2*‖dyn c m‖ < 8*r := by
  have o := h.index
  have e : n-l = j+1 := by omega
  have d : dist (critical (j+1) c) c = ‖critical j c‖^2 := by
    rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,
      ← critical_eq]
  obtain ⟨m,u,g,t,w,b⟩ := first_block (c:=c) p (show l ≤ n by omega) (by rwa [e,d])
  have k' := one_pos.trans_le k
  have y := norm_pos_iff.mpr (LocalSize.no_zero s i)
  refine ⟨m,u,crossing t b (by positivity) ((h.disk_prefix u).mono
    (ball_subset_ball ?_)) (by rw [w]; exact h.outside_copy s k u)⟩
  linarith only [mul_nonneg (sq_nonneg K) (sq_nonneg ‖critical i c‖)]

public lemma target (s : c ∉ attracting) (k : 1 ≤ K) :
    ∃ m ≤ l, ∃ r : ℝ, dist (critical m c) (critical n c) < r ∧
      K^2*‖critical i c‖^2*‖dyn c m‖ < 8*r ∧
      r*‖dyn c (i+1)‖ ≤ 24*‖critical i c‖^2*‖dyn c n‖ := by
  let L := ‖deriv ((quad c)^[l]) (critical (j+1) c)‖
  have e : ‖dyn c n‖ = L * ‖dyn c (j+1)‖ := by
    unfold L
    rw [← norm_mul,← dyn_add,Nat.add_comm,h.index]
  have o : NoShort c n := fun _ _ g ↦ s (mem_iUnion.mpr ⟨_,g⟩)
  have v := norm_pos_iff.mpr o.nonzero
  rw [e] at v
  have a := pos_of_mul_pos_left v (norm_nonneg _)
  have u := norm_pos_iff.mpr (LocalSize.no_zero s j)
  have r : 0 < 8*‖critical j c‖^2*L := by positivity
  obtain ⟨m,y,b,t⟩ := h.reach s k r
    (show 4*‖critical j c‖^2*L < _ by linarith only [r])
  refine ⟨m,y,_,b,t,?_⟩
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right h.coupled a.le]

end TwoMinima

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
