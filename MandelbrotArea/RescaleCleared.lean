module

public import MandelbrotArea.RescaleFree
public import MandelbrotArea.RescaleAligned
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
# Orbit clearance on each side of a return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- The critical value has a zero-free disk on the scale of the
specified return, for every depth strictly below the given cutoff. -/
@[expose] public def Cleared (c : ℂ) (i q : ℕ) (K : ℝ) : Prop :=
  ∀ y, Earlier c q y → 10^126*K^2 * sqsize c c i ≤ dist y c

public lemma Cleared.before (h : Cleared c i q K) (s : c ∉ attracting)
    (p : 1 ≤ K) (r : m < q) :
    32*(K*‖critical i c‖) ≤ ‖critical m c‖ := by
  have a := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have b := one_pos.trans_le p
  apply earlier_clear s (by positivity) _ r
  intro y t
  rw [mul_pow,← mul_assoc,critical_eq]
  exact h y t

public lemma Cleared.after (h : Cleared c i q K) (s : c ∉ attracting)
    (p : 1 ≤ K) (e : i < m) (r : m < i+1+q) :
    K*‖critical i c‖ ≤ ‖critical m c‖ := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le e
  have a := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have b := one_pos.trans_le p
  have t : dist (critical (i+1) c) c ≤ (K*‖critical i c‖)^2 := by
    rw [critical_eq,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,
      norm_pow,← critical_eq]
    exact pow_le_pow_left₀ a.le (le_mul_of_one_le_left a.le p) 2
  rw [critical_eq (i.succ+l),Nat.add_comm i.succ l,iterate_add_apply,← critical_eq]
  apply disk_clear s (by positivity) _ t (show l < q by omega)
  intro y u
  rw [mul_pow,← mul_assoc,critical_eq]
  exact h y u

public lemma Active.cleared (a : Active c n B i j) (b : 10^126*K^2 ≤ B) :
    Cleared c i (gap i j) K := by
  rintro y ⟨m,u,t⟩
  refine (mul_le_mul_of_nonneg_right b a.scale.positive.le).trans ?_
  exact le_of_not_gt fun h ↦ a.scale.early_free u (mem_ball.mpr h) t

public lemma Two.cleared {H : ℝ} (h : Two c w n B i j l) (t : Transported c w n H)
    (k : 1 ≤ K) (b : price H (10^126*K^2) ≤ 2*B^2) :
    Cleared c j l K := by
  rintro y ⟨m,u,z⟩
  have v : j+1+m < n := by have := h.index; omega
  have a : 0 ≤ sqsize c w j := sq_nonneg _
  exact (t.farther (by linarith only [one_le_pow₀ k (n:=2)] : 1 ≤ 10^126*K^2) v z
    ((mul_le_mul_of_nonneg_right b a).trans_lt (h.step.last m v y z))).le

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
