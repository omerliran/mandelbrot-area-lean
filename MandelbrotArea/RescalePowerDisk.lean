module

public import MandelbrotArea.RescalePowerBlock
public import MandelbrotArea.RescalePowerTransport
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
# Only multiples of a deep return can give centers in a smaller parameter disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Powers
variable {C U₀ : ℝ}

public theorem on_inner (p : 1 ≤ A) (v : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ B : ℝ, 1 ≤ B ∧
      ∀ {c a : ℂ} {n : ℕ}, c ∉ attracting → Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
      (1+δ)*dist a c ≤ proximity c n →
      critical n a ≠ 0 ∧ Contacts.Deep a n Q ∧ ‖dyn a (n+1)‖ ≤ L := by
  let H := 4*(1+δ)/δ
  have t : 1 ≤ H := by unfold H;rw [le_div_iff₀ v];linarith only [v]
  let L := max 1 (freeCost H A)
  refine ⟨L,le_max_left _ _,?_⟩
  intro Q b
  obtain ⟨B,z,G⟩ := transfer p t b
  refine ⟨B,z,?_⟩
  intro c a n s h u g
  let R := proximity c n
  have x : 0 < R := proximity_pos s n
  have y := one_pos.trans_le t
  let D := R/H
  have q : 0 < D := div_pos x y
  have E : R = H*D := by unfold D;rw [mul_div_cancel₀ _ y.ne']
  have J : dist a c + 2*D ≤ R := by
    change (1+δ)*dist a c ≤ R at g
    rw [E] at g ⊢
    unfold H at g ⊢
    field_simp at g ⊢
    linarith only [g,mul_pos v q,mul_pos (pow_pos v 2) q]
  obtain ⟨I,U⟩ := G s x (gap_clear c n) u h q
    (by linarith only [J] : dist a c + D + D ≤ R) (by linarith only [J,E,q]) le_rfl
  have o := gap_clear c n a (mem_ball.mpr (show dist a c < R by linarith only [J,q]))
    n (Nat.lt_succ_self n)
  exact ⟨o,I,U.trans (le_max_right _ _)⟩

public theorem disk (k : ℕ) (p : 1 ≤ A) (v : 0 < δ) :
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧ ∀ {c a : ℂ} {n : ℕ}, c ∉ attracting →
      Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
      (1+δ)*dist a c ≤ proximity c n →
      (∀ j ≤ k, ‖dyn a (j*(n+1))‖ ≤ T) ∧
      ∀ i < k*(n+1), critical i a = 0 → ∃ j ≤ k, i+1 = j*(n+1) := by
  obtain ⟨L,l,G⟩ := on_inner p v
  obtain ⟨Q,T,b,w,F⟩ := fixed_multiples k l
  obtain ⟨B,z,U⟩ := G Q b
  refine ⟨B,T,z,w,?_⟩
  intro c a n s h u g
  obtain ⟨o,I,V⟩ := U s h u g
  exact F o I V

public theorem on_circle (k : ℕ) (p : 1 ≤ A) (v : 0 < δ) :
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧ ∀ {c a : ℂ} {n i : ℕ}, c ∉ attracting →
      Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
      (1+δ)*dist a c ≤ proximity c n → i < k*(n+1) → critical i a = 0 →
      ∀ z : ℂ, (1+δ)*dist z c ≤ proximity c n → ‖dyn z (i+1)‖ ≤ T := by
  obtain ⟨B,T,b,t,G⟩ := disk k p v
  refine ⟨B,T,b,t,?_⟩
  intro c a n i s h u q g e z w
  obtain ⟨j,l,d⟩ := (G s h u q).2 _ g e
  rw [d]
  exact (G s h u w).1 _ l

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
