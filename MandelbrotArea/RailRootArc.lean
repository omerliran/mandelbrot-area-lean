module

public import MandelbrotArea.RailRootBasic

/-!
# A transported root descends to an injective arc
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a x y : ℂ} {γ : C(I,ℂ)}

public theorem RootStep.on_range (h : RootStep a γ x y) (i : Injective γ) :
    ∃ F : ℂ → ℂ, BranchOn a (range γ) F ∧ F (γ 0) = x ∧ F (γ 1) = y := by
  obtain ⟨ρ, start, finish, sq⟩ := h
  let F := ρ ∘ invFun γ
  have e (t : I) : F (γ t) = ρ t := congrArg ρ (leftInverse_invFun i t)
  refine ⟨F, ⟨?_, ?_⟩, (e 0).trans start, (e 1).trans finish⟩
  · have emb := (γ.continuous.isClosedEmbedding i).isEmbedding.isInducing
    rw [← image_univ, emb.continuousOn_image_iff, show F ∘ γ = ρ from funext e]
    exact ρ.continuous.continuousOn
  · rintro _ ⟨t, rfl⟩
    rw [e, sq]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
