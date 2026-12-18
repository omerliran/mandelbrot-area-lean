module

public import MandelbrotArea.RimReturnShapeGuard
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
# A uniform marked inverse theorem with arbitrary target shape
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

public lemma Missing.shape_lift (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) (u : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i F f g v x}, 0 < R → R < δ → Chart c R 0 F F →
      Chart c R i f g → f '' disk ⊆ F '' ball 0 α →
      Shape.Outside c R F i (g 0) → ‖v‖ ≤ r → g v = quad c x → 2*R ≤ ‖x‖ →
      ∃ G, Chart c R (i+1) f G ∧ G v = x ∧ quad c (G 0) = g 0 ∧ R^2 ≤ dist (g 0) c := by
  have b := sub_pos.mpr u
  obtain ⟨δ,d,h⟩ := a.shape_avoids s p q
  obtain ⟨ε,z,w⟩ := a.shape_slope le_rfl (sq_pos_of_pos b)
  refine ⟨min δ ε,lt_min d z,?_⟩
  intro R i F f g v x o e k l j m t y f₀
  by_cases W₀ : R^2 ≤ dist (g 0) c
  · obtain ⟨G,A,D,M⟩ := lift_point l (h o (lt_min_iff.mp e).1 k l j m W₀)
      (mem_ball_zero_iff.mpr (t.trans_lt u)) y
    exact ⟨G,A,D,M,W₀⟩
  have T := lt_of_not_ge W₀
  have W := w o (lt_min_iff.mp e).2 l (fun n b ↦ (m _ b).1) (by rw [one_mul];exact T.le)
  have D := le_of_mul_le_mul_left ((small_move l.source u t).trans W) (sq_pos_of_pos b)
  have Y := dist_triangle (g v) (g 0) c
  rw [y,quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at Y
  rw [y,quad] at D
  linarith only [Y,D,T,pow_le_pow_left₀ (by positivity : 0 ≤ 2*R) f₀ 2,sq_pos_of_pos o]

/-- The endpoint and all its predecessors are specified in the
physical plane. Only the endpoint needs a chosen chart coordinate.
No bound on duration or number of earlier visits enters. -/
public theorem Missing.shape_entry (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) (u : r < 1) (b : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m F f x v}, 0 < R → R < δ → Chart c R 0 F F →
      Chart c R 0 f f → f '' disk ⊆ F '' ball 0 α → ‖v‖ ≤ r →
      (quad c)^[m] x = f v → (∀ j < m, 2*R ≤ ‖(quad c)^[j] x‖) →
      (∀ j < m, ∀ z ∈ disk, η*R ≤ dist ((quad c)^[j] x) (F z)) →
      ∃ g, Chart c R m f g ∧ g v = x ∧ Shape.Outside c R F m (g 0) := by
  obtain ⟨δ,d,h⟩ := a.shape_lift s p q u
  obtain ⟨ε,z,w⟩ := a.shape_guard u b
  refine ⟨min δ ε,lt_min d z,?_⟩
  intro R m F f x v o e k l j t y u₀ b₀
  induction m generalizing x with
  | zero =>
    rw [iterate_zero_apply] at y
    exact ⟨_,l,y.symm,fun _ a ↦ by omega⟩
  | succ m ih =>
    rw [iterate_succ_apply] at y
    obtain ⟨g,B,J,U⟩ := ih y (fun i r ↦ by
      rw [← iterate_succ_apply];exact u₀ _ (by omega)) (fun i r ↦ by
      rw [← iterate_succ_apply];exact b₀ _ (by omega))
    obtain ⟨G,A,D,M,d₀⟩ := h o (lt_min_iff.mp e).1 k B j U t J (u₀ 0 (Nat.succ_pos _))
    have T (n : ℕ) (p₀ : n < m+1) : R ≤ ‖(quad c)^[n] (G 0)‖ := by
      cases n with
      | zero =>
        rw [iterate_zero_apply]
        apply le_of_sq_le_sq _ (norm_nonneg _)
        rw [← M,quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at d₀
        exact d₀
      | succ i =>
        rw [iterate_succ_apply,M]
        exact (U _ (by omega)).1
    refine ⟨G,A,D,?_⟩
    rintro (_|i) f₀
    · rw [iterate_zero_apply]
      exact w o (lt_min_iff.mp e).2 (Nat.succ_pos m) k A T t
        (by rw [D];exact u₀ 0 (by omega)) (by rw [D];exact b₀ 0 (by omega))
    rw [iterate_succ_apply,M]
    exact U _ (by omega)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
