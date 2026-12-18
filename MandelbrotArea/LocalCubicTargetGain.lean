module

public import MandelbrotArea.LocalCubicTargetFlat
public import MandelbrotArea.SurgeryResidualProductTiming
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
# Almost identity disks forced by gains without early target visits
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

open Punctures Contacts
variable {α δ ε η : ℝ}


/-- The radius α is fixed before the time cutoff. The gain need not be
at a shielded return. -/
public lemma witness (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < δ)
    (a : 0 < A) (b : 0 < C) (t : 0 < α) (w : α ≤ 1/2) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
      ∃ i < n, α*‖critical n c‖ ≤ ‖critical i c‖ ∧
        2*dist (critical i c) (critical n c) ≤ α*‖critical n c‖ ∧
        C*‖critical i c‖*‖dyn c (i+1)‖ ≤ α*‖critical n c‖ := by
  filter_upwards [Surgery.ResidualProduct.timing s u p a
    (show 0 < 2*C*A/α by positivity) (H:=2) le_rfl (half_pos t) 1 one_pos] with n h
  intro y z
  obtain ⟨i,j,_,l,_,_,_,e,g,_⟩ := h y z
  have v := norm_nonneg (critical n c)
  have k := mul_le_mul_of_nonneg_right w v
  have o := dist_triangle (critical n c) (critical i c) 0
  have f := dist_triangle (critical i c) (critical n c) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (critical n c)] at o
  rw [dist_zero_right,dist_zero_right] at f
  have J : ‖critical i c‖ ≤ 2*‖critical n c‖ := by linarith only [f,e,k,v]
  refine ⟨i,by omega,by linarith only [k,e,o,v],by linarith only [e],?_⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ t] at g
  have M : 2*C*‖dyn c (i+1)‖ ≤ α := by
    apply le_of_mul_le_mul_right _ a
    linarith only [g,mul_le_mul_of_nonneg_right y t.le]
  linarith only [mul_le_mul_of_nonneg_right M v,mul_le_mul_of_nonneg_right J
    (show 0 ≤ C*‖dyn c (i+1)‖ by positivity)]

public theorem gain_disk (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < δ)
    (a : 0 < A) (q : ℕ) (b : 1 ≤ B) (t : 0 < α) (w : α ≤ 1/2)
    (e : 16384*B*α ≤ ε) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
      ∀ m : ℕ, n+1 ≤ q*m → Start c (critical n c) m (ε*‖critical n c‖) →
        ∃ k < m, Flat c (critical n c) k (α*‖critical n c‖) B := by
  obtain ⟨K,z,H⟩ := weak_flat q b
  filter_upwards [witness s u p a (one_pos.trans_le z) t w] with n h
  intro y g m f l
  obtain ⟨i,o,h₁,h₂,h₃⟩ := h y g
  have Y := norm_pos_iff.mpr (LocalSize.no_zero s.2 n)
  have v : 0 < m := Nat.pos_of_ne_zero fun j ↦ by simp [j] at f
  exact H (no_short_of_out s.2 _) (mul_pos t Y) h₁
    (by linarith only [mul_le_mul_of_nonneg_right e Y.le]) h₂ v (by omega) l h₃

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
