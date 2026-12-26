module

public import MandelbrotArea.LateAccessSeed

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Avoiding late rays and joining through extra inverse marks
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

/-- The open part of an access ray. -/
@[expose] public def slit (a : C(ℝ,ℂ)) : Set ℂ := a '' Ioi 0

/-- The extra points before filling, at one fixed iterate. -/
@[expose] public def extra (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) : Set ℂ :=
  ((P ∘ quad x)^[j] ⁻¹' labels m x) \ labels m x

/-- The class has a representative avoiding the given open ray.
There is no requirement on the other representatives. -/
@[expose] public def Skips (M S : Set ℂ) (γ : C(I,ℂ)) : Prop :=
  ∃ η, Same M γ η ∧ ∀ t, t ≠ 0 → t ≠ 1 → η t ∉ S

/-- The horizontal paths that can avoid each late ray separately. -/
@[expose] public def late (M : Set ℂ) (β : ℕ → C(ℝ,ℂ)) : Set C(I,ℂ) :=
  {γ | Horizontal M γ ∧ ∀ᶠ n in atTop, Skips M (slit (β n)) γ}

/-- Join two paths with coincident endpoints. -/
@[expose] public def splice (γ η : C(I,ℂ)) (q : γ 1 = η 0) : C(I,ℂ) :=
  let u : Path (γ 0) (γ 1) := ⟨γ,rfl,rfl⟩
  let v : Path (γ 1) (η 1) := ⟨η,q.symm,rfl⟩
  (u.trans v).toContinuousMap

/-- Assemble a path from a nonempty finite list of allowed pieces,
joining only through points of E. Parenthesization is immaterial
because all that is needed here is a representative. -/
public inductive Sewn (E : Set ℂ) (X : Set C(I,ℂ)) : C(I,ℂ) → Prop
  | single {γ : C(I,ℂ)} : γ ∈ X → Sewn E X γ
  | join {γ η : C(I,ℂ)} (v : Sewn E X γ) (w : Sewn E X η) (q : γ 1 = η 0) (u : γ 1 ∈ E) :
    Sewn E X (splice γ η q)

/-- A family realized by lifts of its own members and joins through
the additional inverse marks. -/
@[expose] public def Realized (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (X : Set C(I,ℂ)) : Prop :=
  ∀ ⦃γ⦄, γ ∈ X → Horizontal (labels m x) γ ∧
    ∃ η, Same (labels m x) γ η ∧ Sewn (extra m x P 1) ((projectPath x P) ⁻¹' X) η

public theorem splice_zero (q : γ 1 = η 0) : splice γ η q 0 = γ 0 := by
  unfold splice
  exact Path.source _

public theorem splice_one (q : γ 1 = η 0) : splice γ η q 1 = η 1 := by
  unfold splice
  exact Path.target _

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
