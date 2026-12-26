module

public import MandelbrotArea.PhysicalSheetBasic

/-!
# Projecting capped paths through the physical iterate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {j : ℕ} {x a b : ℂ} {P : ℂ ≃ₜ ℂ} {M U V : Set ℂ} {γ η ρ : C(I,ℂ)}

public theorem OpenCap.project (h : OpenCap ((P ∘ quad x)^[j] ⁻¹' M)
    ((P ∘ quad x)^[j] ⁻¹' U) a γ) :
    OpenCap M U ((P ∘ quad x)^[j] a) ((projectPath x P)^[j] γ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [project_iterate,h.start]
  · intro t
    rw [project_iterate]
    exact h.inside t
  · intro t p
    rw [project_iterate]
    exact h.miss t p

public theorem CapJoin.project (h : CapJoin ((P ∘ quad x)^[j] ⁻¹' M)
    ((P ∘ quad x)^[j] ⁻¹' U) ((P ∘ quad x)^[j] ⁻¹' V) a b γ η ρ) :
    CapJoin M U V ((P ∘ quad x)^[j] a) ((P ∘ quad x)^[j] b)
      ((projectPath x P)^[j] γ) ((projectPath x P)^[j] η) ((projectPath x P)^[j] ρ) := by
  refine ⟨h.first.project,h.last.project,?_,?_,?_⟩
  · rw [project_iterate,project_iterate,h.start]
  · rw [project_iterate,project_iterate,h.finish]
  · intro t
    rw [project_iterate]
    exact h.miss t

public theorem CapJoin.project_path (h : CapJoin ((P ∘ quad x)^[j] ⁻¹' M)
    ((P ∘ quad x)^[j] ⁻¹' U) ((P ∘ quad x)^[j] ⁻¹' V) a b γ η ρ) :
    (projectPath x P)^[j] h.path = h.project.path := by
  have e : ((projectPath x P)^[j] (splice γ η h.start)) 1 =
      ((projectPath x P)^[j] (backPath ρ)) 0 := by
    rw [project_iterate,project_iterate,h.meet]
  have rev : (projectPath x P)^[j] (backPath ρ) = backPath ((projectPath x P)^[j] ρ) := by
    refine ContinuousMap.ext fun t => ?_
    rw [project_iterate]
    exact (project_iterate x P j ρ (unitInterval.symm t)).symm
  exact (project_splice x P j h.meet e).trans
    (splice_eq (project_splice x P j h.start h.project.start) rev)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
