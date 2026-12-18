module

public import MandelbrotArea.RescaleAcross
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
# A coverage test using only the last half of the critical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts

public theorem folds (p : 0 < δ) (m : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → ¬Ample c → 0 < A →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
        ∃ J : Finset ℕ, m < J.card ∧
          ∀ i ∈ J, Folds.Encounter c c n (T*‖critical n c‖) i := by
  obtain ⟨T,t,u⟩ := Folds.many p m
  refine ⟨T,t.le,?_⟩
  intro c A s e a
  obtain ⟨N,h⟩ := eventually_atTop.mp (u s e a)
  filter_upwards [eventually_ge_atTop N] with n j
  intro y z
  obtain ⟨q,b⟩ := gap_at_gain s (p.trans_le z)
  simpa only [Nat.add_sub_cancel] using h (n+1) (by omega) y _ q (b.weaken z)

/-- The first part of the critical orbit can be discarded in a test
that excludes close returns. Here n is the index before the derivative. -/
public theorem last_half (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → ¬Ample c → 0 < A →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
        ∃ i < n, n+1 ≤ 2*(i+1) ∧ ‖critical i c‖ < K*‖critical n c‖ := by
  obtain ⟨T,t,u⟩ := folds p 0
  have l : T ≤ reachCost T := by linarith only [reachCost_large t]
  refine ⟨reachCost T,t.trans l,?_⟩
  intro c A s e a
  filter_upwards [u s e a] with n f
  intro y z
  obtain ⟨J,b,v⟩ := f y z
  obtain ⟨i,j⟩ := Finset.card_pos.mp b
  have o := v i j
  by_cases d : n+1 ≤ 2*(i+1)
  · exact ⟨i,o.early.1,d,o.early.2.trans_le (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  obtain ⟨k,w,h,g⟩ := accompanied s t o
  exact ⟨k,w,by omega,g⟩

public theorem half_coverage (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → 0 < A →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ δ ≤ gain c n ∧
        ∀ i < n, n+1 ≤ 2*(i+1) → K*‖critical n c‖ ≤ ‖critical i c‖) → Ample c := by
  obtain ⟨K,b,h⟩ := last_half p
  refine ⟨K,b,?_⟩
  intro c A s a f
  by_contra d
  obtain ⟨_,⟨v,u,w⟩,y⟩ := (f.and_eventually (h s d a)).exists
  obtain ⟨i,j,t,z⟩ := y v u
  exact z.not_ge (w i j t)

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
