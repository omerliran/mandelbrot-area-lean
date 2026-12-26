module

public import MandelbrotArea.SewBlockBasic

/-!
# Projecting a physical block through one change of marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m j : ℕ} {γ : C(I,ℂ)} {ω : List C(I,ℂ)}

public theorem SewBlock.project {X : Set C(I,ℂ)}
    (v : SewBlock (markSet m x P (j+1) \ markSet m x P j) ω γ)
    (occ : ∀ ξ ∈ ω, (projectPath x P)^[j+1] ξ ∈ X) :
    Sewn (extra m x P 1) ((projectPath x P) ⁻¹' X)
      ((projectPath x P)^[j] γ) := by
  simp only [iterate_succ_apply'] at occ
  induction v with
  | single ξ => exact .single (occ ξ List.mem_cons_self)
  | @cons ξ η w _ q t ih =>
    have seam : ((projectPath x P)^[j] ξ) 1 = ((projectPath x P)^[j] η) 0 := by
      rw [project_iterate,project_iterate,q]
    rw [project_splice x P j q seam]
    refine .join ?_ (ih fun ρ h ↦ occ ρ (List.mem_cons_of_mem _ h)) seam ?_
    · exact .single (occ ξ List.mem_cons_self)
    rw [project_iterate]
    refine ⟨?_,t.2⟩
    change (P ∘ quad x) ((P ∘ quad x)^[j] (ξ 1)) ∈ labels m x
    rw [← iterate_succ_apply' (P ∘ quad x)]
    exact t.1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
