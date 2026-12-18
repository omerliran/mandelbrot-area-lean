module

public import MandelbrotArea.RimReturnCoverage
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
# First-entrance expansion across a vacant annulus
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

/-- Each inner visit may serve as another entrance. There is no bound
on their number. The lower bound κL prevents a quadratic step from
cancelling the expansion of the next block. -/
public theorem Missing.product (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (p : 0 < β) (l : β < 1) (b : β ≤ C) (u : 0 < κ) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L m x}, 0 < L → L < δ → dist x c ≤ (C*L)^2 →
      ‖(quad c)^[m] x‖ ≤ β*L →
      (∀ j < m, κ*L ≤ ‖(quad c)^[j] x‖ ∧
        (‖(quad c)^[j] x‖ ≤ β*L ∨ A*L ≤ ‖(quad c)^[j] x‖)) →
      K ≤ L * ‖mulAt c x m‖ := by
  classical
  let α := (1+β)/2
  have y : 0 < α := by unfold α;positivity
  have v : α < 1 := by unfold α;linarith only [l]
  have r : β/α < 1 := (div_lt_one y).mpr (by unfold α;linarith only [l])
  let D := max K (1/(2*κ))
  have e : 0 < D := k.trans_le (le_max_left _ _)
  obtain ⟨δ,z,h⟩ := a.large s t r y v C e
  refine ⟨δ,z,?_⟩
  intro L m x o f d q w
  have R : β*L = β/α*(α*L) := by rw [← mul_assoc,div_mul_cancel₀ _ y.ne']
  suffices H : D ≤ L * ‖mulAt c x m‖ from (le_max_left _ _).trans H
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases Y : ∃ i < m, ‖(quad c)^[i] x‖ ≤ β*L
    · let i := Nat.find Y
      have q₁ : i < m ∧ ‖(quad c)^[i] x‖ ≤ β*L := Nat.find_spec Y
      have q₂ : ∀ n < i, A*L ≤ ‖(quad c)^[n] x‖ := fun n a₁ ↦
        (w n (a₁.trans q₁.1)).2.resolve_left fun a₂ ↦
          Nat.find_min Y a₁ ⟨a₁.trans q₁.1,a₂⟩
      have H := h o f (q₁.2.trans_eq R) q₂ d
      have U : D ≤ L * ‖mulAt c ((quad c)^[i+1] x) (m-(i+1))‖ := by
        apply ih (m-(i+1)) (by omega)
        · rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (q₁.2.trans (mul_le_mul_of_nonneg_right b o.le)) _
        · rw [← iterate_add_apply,Nat.sub_add_cancel q₁.1]
          exact q
        intro n h₁
        rw [← iterate_add_apply]
        exact w _ (by omega)
      have E := NeutralCycle.weight_add c x (m-(i+1)) (i+1)
      rw [Nat.sub_add_cancel q₁.1] at E
      have W : 1 ≤ 2*κ * (L * ‖mulAt c ((quad c)^[i+1] x) (m-(i+1))‖) :=
        (div_le_iff₀' (by positivity)).mp ((le_max_right _ _).trans U)
      have T : 1 ≤ ‖mulAt c ((quad c)^[i+1] x) (m-(i+1))‖ * (2*‖(quad c)^[i] x‖) := by
        linarith only [W,mul_le_mul_of_nonneg_left (w i q₁.1).1
          (norm_nonneg (mulAt c ((quad c)^[i+1] x) (m-(i+1))))]
      rw [E,mulAt_step,point,point,norm_mul,norm_mul,norm_mul,Complex.norm_two]
      exact H.trans ((le_mul_of_one_le_left (by positivity) T).trans_eq (by ring))
    exact h o f (q.trans_eq R)
      (fun i l ↦ (w i l).2.resolve_left fun p ↦ Y ⟨i,l,p⟩) d

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
