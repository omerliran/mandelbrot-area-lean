module

public import MandelbrotArea.LocalCubicWindow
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
# Repeated late visits with a common bound on successive time differences
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

open Rescaling.Span

/-- All successive gaps are at most one earlier return period, including
the gap from the last index to the endpoint n. -/
public structure Tail (c : ℂ) (n j m : ℕ) (T : ℝ) (I : Finset ℕ) : Prop where
  size : I.card = m
  local_time : ∀ i ∈ I, i < n ∧ n-i ≤ m*(j+1) ∧ ‖critical i c‖ ≤ T*‖critical n c‖
  next : ∀ i ∈ I, ∃ k ∈ insert n I, i < k ∧ k-i ≤ j+1

public theorem repeated (m : ℕ) (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j : ℕ}, c ∉ attracting →
      Gap.Shielded c n B → m*(j+1) ≤ n → ‖critical j c‖ ≤ C*‖critical n c‖ →
      ∃ I, Tail c n j m T I := by
  induction m generalizing B C with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro c n j _ _ _ _
    exact ⟨∅,by constructor <;> simp⟩
  | succ m ih =>
    obtain ⟨D,d,H⟩ := Gap.ProjectionRate.one b a
    obtain ⟨L,u,W⟩ := ih (one_le_mul_of_one_le_of_one_le (one_le_pow₀ d (n:=2)) b)
      (one_le_mul_of_one_le_of_one_le a (one_le_mul_of_one_le_of_one_le b scale_one))
    refine ⟨L*D,one_le_mul_of_one_le_of_one_le u d,?_⟩
    intro c n j s h e v
    rw [Nat.succ_mul] at e
    obtain ⟨i,l,g,t⟩ := H s h (by omega) v
    have Y := Gap.Subperiod.inherited h l.le t
    have Q := Crowd.floor s b h i l.le
    have V := one_pos.trans_le scale_one
    rw [Crowd.target,div_le_iff₀' (by positivity)] at Q
    have X := v.trans (mul_le_mul_of_nonneg_left Q (zero_le_one.trans a))
    rw [← mul_assoc] at X
    obtain ⟨I,F⟩ := W s Y (by omega) X
    have Z : i ∉ I := fun y ↦ (F.local_time i y).1.false
    refine ⟨insert i I,by rw [Finset.card_insert_of_notMem Z,F.size],?_,?_⟩
    · intro x r
      rw [Nat.succ_mul]
      rcases Finset.mem_insert.mp r with rfl|r
      · exact ⟨l,by omega,t.trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (zero_le_one.trans d) u) (norm_nonneg _))⟩
      obtain ⟨o,r',y⟩ := F.local_time x r
      exact ⟨by omega,by omega,(y.trans
        (mul_le_mul_of_nonneg_left t (zero_le_one.trans u))).trans_eq (mul_assoc _ _ _).symm⟩
    intro x r
    rcases Finset.mem_insert.mp r with rfl|r
    · exact ⟨n,Finset.mem_insert_self _ _,l,g⟩
    obtain ⟨k,w,o,r'⟩ := F.next x r
    exact ⟨k,Finset.mem_insert_of_mem w,o,r'⟩

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
