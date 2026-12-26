module

public import MandelbrotArea.SlitFoldFill
public import MandelbrotArea.SlitFoldCaps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compare two folded paths with the same ordered endpoints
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

/-- After applying any map of the unmarked plane into a domain with
room for compact continua, two horizontal paths with the same ends
are in the same marked class. The map need not fix those ends. -/
public theorem ChartRoom.same (cU : ChartRoom U) (u : U ⊆ Mᶜ)
    (d : C(ℂ,ℂ)) (k : MapsTo d Mᶜ U) (f : M.Finite)
    (a : Horizontal M γ) (b' : Horizontal M η) (g : γ 0 = η 0) (e : γ 1 = η 1) :
    Same M (d.comp γ) (d.comp η) := by
  obtain ⟨v,p,r,A,l⟩ := initial_bridge f a b' g
  obtain ⟨t,q,s,B,l'⟩ := initial_bridge f a.back b'.back (by simpa [reverseMarks] using e)
  apply cU.compare u d k a b' l l'.turn p
  · change v.val < 1 - t.val
    linarith
  · change 1 - t.val < 1
    change 0 < t.val at q
    linarith

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
