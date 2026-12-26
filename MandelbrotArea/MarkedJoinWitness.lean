module

public import MandelbrotArea.MarkedJoinBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lift an avoidance witness with its inverse labels fixed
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

public theorem Same.shrink (v : Same U γ η) (p : V ⊆ U) : Same V γ η := by
  apply JoinedIn.mono v
  rintro ξ ⟨a,b,c⟩
  exact ⟨a,b,fun t i j q => c t i j (p q)⟩

public theorem Skips.change (v : Skips M S γ) (q : Same M η γ) : Skips M S η := by
  obtain ⟨ρ,l,d⟩ := v
  exact ⟨ρ,q.trans l,d⟩

public theorem Rays.no_extra (h : Rays m x P β) (i j : ℕ)
    (v : z ∈ extra m x P j) : z ∉ slit (β (i+j)) := by
  rintro ⟨t,p,rfl⟩
  have u : (P ∘ quad x)^[j] (β (i+j) t) ∈ labels m x := v.1
  rw [h.project i j (le_of_lt p)] at u
  exact (h.marked _).avoid t p u

/-- An avoidance witness for the projection lifts relative to the full
inverse marked set. The retained labels are a subset by cyclicity. -/
public theorem Rays.pull (h : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (i j : ℕ) (q : Skips (labels m x) (slit (β i)) ((projectPath x P)^[j] γ)) :
    Skips (labels m x) (slit (β (i+j))) γ := by
  obtain ⟨η,d,v⟩ := q
  obtain ⟨ξ,e,g⟩ := w.lift_iterate p j d
  refine ⟨ξ,e.shrink (fun _ t => w.maps.iterate j t),?_⟩
  rintro t l r ⟨s,k,y⟩
  apply v t l r
  refine ⟨s,k,?_⟩
  rw [← g,project_iterate,← y,h.project i j (le_of_lt k)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
