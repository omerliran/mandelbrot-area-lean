module

public import MandelbrotArea.RimReturnSmall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Small pullbacks across a vacant annulus with arbitrarily many inner visits
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

/-- At a visit to the inner disk, small diameter after one quadratic
step puts the whole current trace back in the target disk. -/
public lemma return_to_disk (p : 0 < L) (u : 0 < r)
    (e : x ∈ S) (y : ‖(quad c)^[i] x‖ ≤ β*L)
    (k : ε ≤ r^2 - β^2)
    (h : Narrow ((quad c)^[i+1] '' S) (ε * L^2)) :
    MapsTo ((quad c)^[i]) S (ball 0 (r*L)) := by
  intro z w
  have b := h _ (mem_image_of_mem _ w) _ (mem_image_of_mem _ e)
  have M := dist_triangle ((quad c)^[i+1] z) ((quad c)^[i+1] x) c
  rw [mem_ball_zero_iff]
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos u p).le
  simpa only [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow] using
    (show dist ((quad c)^[i+1] z) c < (r*L)^2 from
      M.trans_lt (by
        have D : dist ((quad c)^[i+1] x) c ≤ (β*L)^2 := by
          rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) y 2
        linarith only [b,D,mul_le_mul_of_nonneg_right k (sq_nonneg L)]))

/-- The marked orbit avoids the specified annulus. It may revisit the
inner disk arbitrarily often and at arbitrarily small moduli. -/
public theorem Missing.gap (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (p : 0 < β) (l : β < r) (u : r < 1)
    (b : β ≤ C) (k : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L m x S}, 0 < L → L < δ → IsPreconnected S → x ∈ S →
      MapsTo ((quad c)^[m]) S (ball 0 (r*L)) →
      (∀ j < m, ‖(quad c)^[j] x‖ ≤ β*L ∨ A*L ≤ ‖(quad c)^[j] x‖) →
      (∃ y ∈ S, dist y c ≤ (C*L)^2) → Narrow S (ε*L^2) := by
  classical
  let α := (1+r)/2
  have r₀ := p.trans l
  have p₀ : 0 < α := by unfold α;positivity
  have q : α < 1 := by unfold α;linarith only [u]
  have v : r/α < 1 := (div_lt_one p₀).mpr (by unfold α;linarith only [u])
  let E := min ε (r^2-β^2)
  have e : 0 < E := lt_min k (sub_pos.mpr (pow_lt_pow_left₀ l p.le (by decide)))
  obtain ⟨δ,z,h⟩ := a.first_diameter s t v p₀ q C e
  refine ⟨δ,z,?_⟩
  intro L m x S o f d j w y g
  have R : r*L = r/α*(α*L) := by rw [← mul_assoc,div_mul_cancel₀ _ p₀.ne']
  suffices H : Narrow S (E*L^2) from fun x h₁ y h₂ ↦
    (H x h₁ y h₂).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  induction m using Nat.strong_induction_on generalizing x S with
  | h m ih =>
    by_cases Y : ∃ i < m, ‖(quad c)^[i] x‖ ≤ β*L
    · let i := Nat.find Y
      have q₁ : i < m ∧ ‖(quad c)^[i] x‖ ≤ β*L := Nat.find_spec Y
      have q₂ : ∀ n < i, A*L ≤ ‖(quad c)^[n] x‖ := fun n a₁ ↦
        (y n (a₁.trans q₁.1)).resolve_left fun a₂ ↦
          Nat.find_min Y a₁ ⟨a₁.trans q₁.1,a₂⟩
      have U : Narrow ((quad c)^[i+1] '' S) (E*L^2) := by
        apply ih (m-(i+1)) (by omega)
          (d.image _ (Envelope.entire c (i+1)).continuous.continuousOn)
          (mem_image_of_mem _ j)
        · rintro _ ⟨z,t,rfl⟩
          rw [← iterate_add_apply,Nat.sub_add_cancel q₁.1]
          exact w t
        · intro n h₁
          rw [← iterate_add_apply]
          exact y _ (by omega)
        refine ⟨_,mem_image_of_mem _ j,?_⟩
        rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (q₁.2.trans (mul_le_mul_of_nonneg_right b o.le)) _
      have H := return_to_disk o r₀ j q₁.2 (min_le_right _ _) U
      rw [R] at H
      exact h o f d j H q₂ g
    rw [R] at w
    exact h o f d j w (fun n i ↦ (y n i).resolve_left (fun l ↦ Y ⟨n,i,l⟩)) g

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
