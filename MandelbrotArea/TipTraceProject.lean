module

public import MandelbrotArea.TipTraceBasic

/-!
# Projecting a moving middle and its initial tip track
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ} {M U V : Set ℂ}
  {η ξ : C(I,ℂ)} {F : I × I → ℂ}

public theorem TipSquare.project
    (t : TipSquare ((P ∘ quad x)^[j] ⁻¹' M)ᶜ ((P ∘ quad x)^[j] ⁻¹' U)
      ((P ∘ quad x)^[j] ⁻¹' V) η ξ F) :
    TipSquare Mᶜ U V ((projectPath x P)^[j] η) ((projectPath x P)^[j] ξ) ((P ∘ quad x)^[j] ∘ F) :=
  ⟨(push_cont x P j).comp t.cont,
    fun u => (congrArg (P ∘ quad x)^[j] (t.start u)).trans (project_iterate x P j η u).symm,
    fun u => (congrArg (P ∘ quad x)^[j] (t.finish u)).trans (project_iterate x P j ξ u).symm,
    t.first,t.last,t.inside⟩

public theorem TipSquare.project_track
    (t : TipSquare ((P ∘ quad x)^[j] ⁻¹' M)ᶜ ((P ∘ quad x)^[j] ⁻¹' U)
      ((P ∘ quad x)^[j] ⁻¹' V) η ξ F) :
    t.project.track = (projectPath x P)^[j] t.track :=
  ContinuousMap.ext fun u => (project_iterate x P j t.track u).symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
