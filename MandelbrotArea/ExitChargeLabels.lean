module

public import MandelbrotArea.ExitChargeBasic

/-!
# Projected lane labels and uniqueness of the physical exit class
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {m j : ℕ} {S : Layout (Fin (m+1))}
  {γ ξ : C(I,ℂ)} {X : Set C(I,ℂ)} {l₀ : Lane S × Bool}

public theorem Lane.projected_labels
    (w : Lane.carries l₀ ((projectPath x P)^[j] γ))
    (l : γ 0 = a) (r : γ 1 = b) :
    S.chart (Lane.source l₀) 0 = (P ∘ quad x)^[j] a ∧
    S.chart (Lane.target l₀) 0 = (P ∘ quad x)^[j] b := by
  obtain ⟨s,t⟩ := Lane.carries_ends w
  rw [project_iterate,l] at s
  rw [project_iterate,r] at t
  exact ⟨s.symm,t.symm⟩

public theorem ExitPath.same (v : ExitPath S x P j X a b γ)
    (w : ExitPath S x P j X a b ξ) (t : DistinctEndsUp m x P X j)
    (u : (P ∘ quad x)^[j] a ≠ (P ∘ quad x)^[j] b) :
    Same (markSet m x P j) γ ξ := by
  refine t v.projected w.projected (v.left.trans w.left.symm) (v.right.trans w.right.symm) ?_
  rw [v.left,v.right]
  exact fun h ↦ u (congrArg ((P ∘ quad x)^[j]) h)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
