module

public import MandelbrotArea.RescaleFreeGrowth
public import MandelbrotArea.RescaleFourGrowth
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
# Fast preimages forced by a change of center distance at any shielded time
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

open Ramified.Landing.FullPull.Gap

/-- A fixed improvement between the cutoff and any period up to
twice that cutoff yields a preimage with arbitrarily large derivative.
All the dynamical data are taken at the original parameter. -/
public theorem free_drop (p : 0 < δ) (u : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c → ∀ K : ℝ, 0 < K →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (1+δ)*proximity c (n+1+m) ≤ proximity c n →
          ∃ (z : ℂ) (j : ℕ), j ≤ m ∧ (quad c)^[j+1] z = 0 ∧
            ‖z‖ ≤ C*‖critical n c‖ ∧ Ramified.comparable c z (j+1) C ∧
            K < ‖mulAt c z (j+1)‖ := by
  obtain ⟨T,b,G⟩ := initial_comparison p u
  have L := one_le_mul_of_one_le_of_one_le b scale_one
  refine ⟨_,L,?_⟩
  intro c s f K k
  filter_upwards [free_unbounded s f p u k] with n h
  intro m V l d
  obtain ⟨a,j,o,e,r⟩ := center_block s p d
  have q := proximity_pos s n
  have v := gap_clear c n
  have H : a ∈ ball c (proximity c n) := mem_ball.mpr (lt_of_not_ge fun C ↦ by
    linarith only [r,C,mul_pos p (q.trans_le C)])
  rw [← critical_split] at e
  obtain ⟨W,F,Y⟩ := Punctures.extend v H (Nat.succ_le_succ (o.trans l)) e
  have U : ∀ y ∈ zeros c n, ‖critical n c‖^2 ≤ B * dist y c := by
    rintro x ⟨i,w,g⟩;exact V i w x g
  obtain ⟨J,N⟩ := G s q v r le_rfl (o.trans l) U F Y
  have X := h q v r le_rfl (o.trans l) U F Y
  refine ⟨_,j,o,F.ends _ (mem_ball_self q),?_,?_,X⟩
  · obtain ⟨x,P,Q⟩ := first_root s n
    apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans L) (norm_nonneg _))
    rw [mul_pow]
    apply (N _ P).trans
    apply (mul_le_mul_of_nonneg_left Q (zero_le_one.trans b)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ L (by decide : 2 ≠ 0)) (sq_nonneg _)
  intro i w
  exact (J _ w).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans b) scale_one) (norm_nonneg _))

public theorem free_window (p : 0 < δ) (u : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c → ∀ K : ℝ, 0 < K →
      ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Shielded c n B → m ≤ n →
        (∀ j ≤ m, ‖critical n c‖ * upperProduct c (A*K*‖critical n c‖) j ≤ K) →
        proximity c n < (1+δ)*proximity c (n+1+m) := by
  obtain ⟨C,o,U⟩ := free_drop p u
  have d := one_pos.trans_le o
  refine ⟨_,one_le_pow₀ o (n:=2),?_⟩
  intro c s f K q
  filter_upwards [U s.2 f (2*C*K) (by positivity)] with n h
  intro m g l v
  by_contra! H
  obtain ⟨z,j,r,e,W,_,Z⟩ := h g l H
  exact Z.not_ge (product_floor s o (norm_pos_iff.mpr (LocalSize.no_zero s.2 n))
    q e W (fun _ a ↦ v _ (a.trans r)))

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
