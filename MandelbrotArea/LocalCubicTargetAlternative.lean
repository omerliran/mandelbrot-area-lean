module

public import MandelbrotArea.LocalCubicTargetGain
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
# Early target returns or a near repetition after the gain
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

/-- An encounter in the first 1/q fraction with the actual terminal point. -/
@[expose] public def Initial (c : ℂ) (n q : ℕ) (ε : ℝ) : Prop :=
  ∃ i : ℕ, q*(i+1) ≤ n ∧ dist (critical i c) (critical n c) < ε*‖critical n c‖

/-- The pair of complex numbers consists of an orbit point and its full
dynamical derivative from the critical value. -/
@[expose] public def Repeat (c : ℂ) (n q : ℕ) (ε : ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ q*k ≤ n ∧
    dist (critical (n+k) c) (critical n c) < ε*‖critical n c‖ ∧
    dist (dyn c (n+k)) (dyn c n) < ε*‖dyn c n‖

public theorem alternative (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < δ)
    (a : 0 < A) (v : 0 < q) (b : 1 ≤ B) (t : 0 < α) (w : α ≤ 1/2)
    (e : 16384*B*α ≤ ε) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
      Initial c n q ε ∨ ∃ k : ℕ, q*k ≤ n ∧ Flat c (critical n c) k (α*‖critical n c‖) B := by
  filter_upwards [gain_disk s u p a q b t w e] with n g
  intro y z
  have H (k : ℕ) (l : k < n/q+1) : q*k ≤ n := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right q (Nat.le_of_lt_succ l)).trans (Nat.div_mul_le_self n q)
  by_cases l : Initial c n q ε
  · exact .inl l
  have d : n+1 ≤ q*(n/q+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm q (n/q)]
    exact Nat.lt_div_mul_add v
  obtain ⟨k,f,h⟩ := g y z (n/q+1) d (fun i t ↦
    le_of_not_gt fun k ↦ l ⟨i,H _ t,k⟩)
  exact .inr ⟨k,H k f,h⟩

public lemma Flat.repeat_at (s : c ∉ attracting)
    (h : Flat c (critical n c) k (α*‖critical n c‖) B)
    (u : q*k ≤ n) (b : 1 ≤ B) (e : α ≤ ε) (w : 1 < B*ε) :
    Repeat c n q ε := by
  have d := h.at_center
  refine ⟨k,h.time,u,?_,?_⟩
  · have x := h.pos
    have y := dist_nonneg (x:=critical (n+k) c) (y:=critical n c)
    linarith only [d.1,mul_le_mul_of_nonneg_right b y,x,
      mul_le_mul_of_nonneg_right e (norm_nonneg (critical n c))]
  have x := norm_pos_iff.mpr (no_short_of_out s n).nonzero
  apply lt_of_mul_lt_mul_left _ (zero_le_one.trans b)
  linarith only [d.2,mul_lt_mul_of_pos_right w x]

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
