module

public import MandelbrotArea.SeedStripDiagram

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Distance doubling directly from a diagram and its realizations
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

/-- Every path class has some representative in the diagram.
No compatibility between these witnesses and the representatives
used to realize the lift-and-join relation is required. -/
@[expose] public def Depicts (M K : Set ℂ) (X : Set C(I,ℂ)) : Prop :=
  ∀ ⦃γ⦄, γ ∈ X → ∃ η, Same M γ η ∧ ∀ t, η t ∈ K

public theorem Depicts.avoids (y : Depicts M K X) (d : Disjoint K (slit α))
    (e : γ ∈ X) : Skips M (slit α) γ := by
  obtain ⟨η,f,u⟩ := y e
  exact ⟨η,f,fun t _ _ => disjoint_left.mp d (u t)⟩

/-- The length estimate directly from a finite diagram and the
realizations of the paths it depicts. No seed, disjoint access
system or uniqueness condition is supplied as an input. -/
public theorem MarkedBlock.steps_of_diagram (h : MarkedBlock r b m n x ψ φ s G k P)
    (v : labels m x ⊆ K) (i : (a₀:ℂ) ∉ K)
    (o : Framed (invertAt a₀ '' labels m x) (invertAt a₀ '' K))
    (z : Depicts (labels m x) K X) (y : Realized m x P X)
    (d : a ∈ labels m x) (e : c ∈ labels m x) (ne : a ≠ c)
    (u : Steps (strand x P X (5*(m+1))) a l c) : 32 ≤ l := by
  obtain ⟨α,g,t,j,p⟩ := seed_for_diagram h.cycle.labels_size.1 v ⟨a,d⟩ i o
  obtain ⟨β,w,f⟩ := h.cycle.rays h.pos g.1 t
  subst α
  exact h.steps_of_ribbon w j g y (fun _ m => z.avoids p m) d e ne u

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
