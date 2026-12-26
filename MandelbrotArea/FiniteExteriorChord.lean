module

public import MandelbrotArea.FiniteExteriorRaw

/-!
# A full period excludes all primary chords in a unique family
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
 {u₀ t₀ j₀ i₀ : ℕ}

/-- A family containing at most one class between any two distinct
ordered endpoints, with no peripheral loops. No requirement that
these classes have simultaneously disjoint representatives. -/
public structure Chords (M : Set ℂ) (X : Set C(I,ℂ)) : Prop where
  marked : ∀ ⦃γ⦄, γ ∈ X → Horizontal M γ
  distinct : ∀ ⦃γ⦄, γ ∈ X → γ 0 ≠ γ 1
  unique : ∀ ⦃γ η⦄, γ ∈ X → η ∈ X → γ 0 = η 0 → γ 1 = η 1 → Same M γ η

/-- In any such family no chord admits a full-period primary lift
whose filled class is again in the family. -/
public theorem MarkedBlock.no_chord (h : MarkedBlock r b m n x ψ φ s G k P)
    {X : Set C(I,ℂ)} (d : Chords (labels m x) X) (y : γ ∈ X) (z : η ∈ X)
    (e : ∀ t, (P ∘ quad x)^[m+1] (η t) = γ t) : False := by
  obtain ⟨i,j⟩ := h.cycle.period_ends (d.marked z).1 (d.marked z).2.1 e
  exact h.no_return (Nat.succ_pos m) (d.marked y) (d.distinct y) (d.unique z y i j) e

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
