module

public import MandelbrotArea.SeedStripSteps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# One cut in a graph of lifted paths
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
/-- A finite walk omitting the specified vertex, including at the ends. -/
public inductive Away {A : Type*} (R : A → A → Prop) (o a : A) : A → Prop
  | refl : a ≠ o → Away R o a a
  | next {b c : A} : Away R o a b → R b c → c ≠ o → Away R o a c

/-- Vertices on a detour around the middle of a two-step walk
give a diagonal, with different labels at its ends. -/
@[expose] public def Diagonals {A : Type*} (R : A → A → Prop) (f : A → A) : Prop :=
  ∀ ⦃a b c⦄, R a b → R b c → a ≠ c → Away R b a c → R a c ∧ f a ≠ f c

/-- A map of undirected graphs with one distinguished vertex.
After its deletion no connected component identifies distinct vertices. -/
public structure SingleCut {A : Type*} (R S : A → A → Prop) (f : A → A) (o : A) : Prop where
  back : ∀ ⦃a c⦄, R a c → R c a
  unique : ∀ ⦃a⦄, f a = f o → a = o
  inject : ∀ ⦃a c⦄, Away R o a c → f a = f c → a = c
  send : ∀ ⦃a c⦄, R a c → S (f a) (f c)
  lift : ∀ ⦃a c⦄, S (f a) c → ∃ z, R a z ∧ f z = c

/-- The graph of lifts of paths which pass all sufficiently late ray tests. -/
@[expose] public def webGraph (m : ℕ) (x : ℂ) (P : ℂ ≃ₜ ℂ) (β : ℕ → C(ℝ,ℂ))
    (j : ℕ) : ℂ → ℂ → Prop :=
  strand x P (late (labels m x) β) j

public theorem pushed_zero (x : ℂ) (P : ℂ ≃ₜ ℂ) (a : ℂ) :
    (P ∘ quad x) a = P x ↔ a = 0 := by
  simp [quad]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
