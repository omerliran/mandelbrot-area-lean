module

public import MandelbrotArea.MarkedJoinJoins
public import MandelbrotArea.MarkedJoinPeripheral
public import MandelbrotArea.FiniteExteriorRaw

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A full return forbids edges between older marks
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
  {X Y Z : Set C(I,ℂ)} {ρ τ : C(I,ℂ)} {a' b' : ℂ}

/-- At most one allowed class per ordered pair of endpoints,
including pairs with coincident entries. -/
@[expose] public def UniqueEnds (M : Set ℂ) (X : Set C(I,ℂ)) : Prop :=
  ∀ ⦃γ η⦄, γ ∈ X → η ∈ X → γ 0 = η 0 → γ 1 = η 1 → Same M γ η

/-- A nonconstant edge upstairs is specified by its actual endpoints.
The two endpoints may have the same image downstairs. -/
@[expose] public def strand (x : ℂ) (P : ℂ ≃ₜ ℂ) (X : Set C(I,ℂ)) (j : ℕ)
    (a c : ℂ) : Prop :=
  a ≠ c ∧ ∃ γ : C(I,ℂ), γ 0 = a ∧ γ 1 = c ∧ (projectPath x P)^[j] γ ∈ X

public theorem strand.ends (q : strand x P (late M β) j a c) :
    (P ∘ quad x)^[j] a ∈ M ∧ (P ∘ quad x)^[j] c ∈ M := by
  obtain ⟨_,γ,rfl,rfl,y⟩ := q
  rw [← project_iterate,← project_iterate]
  exact ⟨y.1.1,y.1.2.1⟩

/-- At depth j+p there is no edge joining two distinct marks of depth j.
The projected path can be a loop. If so it is peripheral downstairs
and has equal endpoints even before filling any extra marks. -/
public theorem MarkedBlock.no_strand (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : Rays m x P β) (w : UniqueEnds (labels m x) (late (labels m x) β))
    (j : ℕ) (i : (P ∘ quad x)^[j] a ∈ labels m x)
    (l : (P ∘ quad x)^[j] c ∈ labels m x) :
    ¬ strand x P (late (labels m x) β) (m+1+j) a c := by
  rintro ⟨ne,γ,rfl,rfl,y⟩
  apply ne
  apply Peripheral.equal
  apply h.cycle.peripheral h.pos (m+1+j)
  rw [iterate_add_apply] at y ⊢
  let η := (projectPath x P)^[j] γ
  have i' : η 0 ∈ labels m x := by unfold η; rwa [project_iterate]
  have l' : η 1 ∈ labels m x := by unfold η; rwa [project_iterate]
  have e (t : I) : (P ∘ quad x)^[m+1] (η t) = (projectPath x P)^[m+1] η t :=
    (project_iterate x P (m+1) η t).symm
  have z := v.joins h.cycle h.pos (m+1) (.single y) i' l'
  have d := h.cycle.period_ends i' l' e
  exact Expires.cycle h.life (h.cycle.raw y.1 i' l' e) (Nat.succ_pos m) (w z y d.1 d.2)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
