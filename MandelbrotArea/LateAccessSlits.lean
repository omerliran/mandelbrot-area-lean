module

public import MandelbrotArea.LateAccessApart

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simple proper rays and a complete system of slits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {u₀ t₀ j₀ i₀ : ℕ}  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {s₁ s₂ t₁ t₂ : ℝ}

public theorem Rays.simple (h : Rays m x P β) (a : InjOn (β 0) (Ici 0)) (i : ℕ) :
    InjOn (β i) (Ici 0) := by
  intro s p t q e
  apply a p q
  have v := h.project 0 i p
  have w := h.project 0 i q
  rw [Nat.zero_add,e] at v
  rw [Nat.zero_add] at w
  exact v.symm.trans w

public theorem Rays.escape (h : Rays m x P β) (i : ℕ) :
    Tendsto (fun t => ‖β i t‖) atTop atTop := by
  have cont : Continuous (P ∘ quad x) := P.continuous.comp (by unfold quad; fun_prop)
  apply Filter.tendsto_atTop.2
  intro R
  obtain ⟨L,a⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image (cont.iterate i).norm.continuousOn
  filter_upwards [h.straight,eventually_gt_atTop L,eventually_ge_atTop (0:ℝ)] with t g v q
  apply le_of_not_gt
  intro b'
  have u := h.project 0 i q
  rw [Nat.zero_add,g] at u
  have r : ‖(P ∘ quad x)^[i] (β i t)‖ ≤ L :=
    a ⟨β i t,mem_closedBall_zero_iff.mpr b'.le,rfl⟩
  rw [u,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q] at r
  exact v.not_ge r

/-- A disjoint sequence of p rays, one at each marked point.
The meeting test includes the finite endpoints. -/
public structure Slits (m : ℕ) (x : ℂ) (β : ℕ → C(ℝ,ℂ)) (i : ℕ) : Prop where
  marked : ∀ j ≤ m, FromMark (labels m x) (β (j+i))
  simple : ∀ j ≤ m, InjOn (β (j+i)) (Ici 0)
  escape : ∀ j ≤ m, Tendsto (fun t => ‖β (j+i) t‖) atTop atTop
  all : ∀ z ∈ labels m x, ∃ j ≤ m, β (j+i) 0 = z
  apart : ∀ l j, l < j → j ≤ m → meetings (β (l+i)) (β (j+i)) = ∅

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
