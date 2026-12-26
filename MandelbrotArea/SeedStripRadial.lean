module

public import MandelbrotArea.SeedStripBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Local hypotheses on the diagram in inverted coordinates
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
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v w : I}
  {C₀ C₁ : ℝ × ℝ → ℂ} {ε : ℝ} {B₀ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ))}
  {a₀ : ℝ} {T₀ : ℂ ≃ₜ ℂ}

/-- In a coordinate centered at the mark, short nonzero radial
contractions of points of the complement remain in the complement.
This condition only concerns the behavior near one mark. -/
@[expose] public def RadialAt (K : Set ℂ) (z : ℂ) : Prop :=
  ∃ (f g : ℂ → ℂ) (w : ℂ) (δ : ℝ), w ≠ 0 ∧ 0 < δ ∧
    HasDerivAt f w z ∧ f z = 0 ∧ (∀ᶠ y in 𝓝 z, g (f y) = y) ∧
    ContinuousOn g (ball 0 δ) ∧ ∀ y ∈ ball 0 δ, g y ∉ K →
      ∀ t : ℝ, t ∈ Ioc 0 1 → g ((t:ℂ) * y) ∉ K

/-- Abstract local hypotheses on the compact diagram in the inverted
plane. Away from the marks one can follow an open edge up to a mark.
Locally it has connected sides whose closures both contain the edge. -/
public structure Framed (M K : Set ℂ) : Prop where
  compact : IsCompact K
  arcs : ∀ z ∈ K, z ∉ M → ∃ E ⊆ K \ M, IsPreconnected E ∧ z ∈ E ∧ (closure E ∩ M).Nonempty
  sides : ∀ z ∈ K, z ∉ M → ∃ V ∈ 𝓝 z, ∃ A B : Set ℂ, A ⊆ Kᶜ ∧ B ⊆ Kᶜ ∧
    IsPreconnected A ∧ IsPreconnected B ∧ V \ K ⊆ A ∪ B ∧
    V ∩ K ⊆ closure A ∩ closure B
  radial : ∀ z ∈ M, RadialAt K z

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
