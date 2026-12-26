module

public import MandelbrotArea.PhysicalSheetBasic

/-!
# Projecting marked homotopies while retaining every inverse mark
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {M : Set ℂ} {γ η τ : C(I,ℂ)}

public theorem push_same (e : Same ((P ∘ quad x)^[j] ⁻¹' M) γ η) :
    Same M ((projectPath x P)^[j] γ) ((projectPath x P)^[j] η) := by
  obtain ⟨F,c,a,b,l,r,k⟩ := e.square
  refine same_square ((P ∘ quad x)^[j] ∘ F) ((push_cont x P j).comp c)
    ?_ ?_ ?_ ?_ k
  · intro t
    rw [comp_apply, a, project_iterate]
  · intro t
    rw [comp_apply, b, project_iterate]
  · intro u
    rw [comp_apply, l, project_iterate]
  · intro u
    rw [comp_apply, r, project_iterate]

/-- Project a representative in the preimage of an arbitrary neighborhood.
The converse lifts a small representative with all inverse marks retained. -/
public theorem push_peripheral (h : Cycles m x P) (p : 0 < m) :
    Peripheral ((P ∘ quad x)^[j] ⁻¹' labels m x) τ ↔
      Peripheral (labels m x) ((projectPath x P)^[j] τ) := by
  refine ⟨?_, h.peripheral p j⟩
  intro d W u
  rw [project_iterate] at u
  obtain ⟨η,e,a⟩ := d _ ((push_cont x P j).continuousAt.preimage_mem_nhds u)
  refine ⟨(projectPath x P)^[j] η, push_same e, ?_⟩
  intro t
  rw [project_iterate]
  exact a t

end MandelbrotArea.Periods.Renorm.Coverage.Surface
