module

public import MandelbrotArea.SlitFoldBasic
import Mathlib.Analysis.Complex.Tietze

/-!
# Filling a compact connected boundary inside one disk chart
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {U : Set ℂ} {A₀ : I × I → ℂ}

/-- The chart containing the boundary image inherits the Tietze extension
property of the open unit disk, so the entire filling stays in that chart. -/
public theorem ChartRoom.extend (h : ChartRoom U) {L : Set (I × I)} (c : IsClosed L)
    (k : IsConnected L) (f : ContinuousOn A₀ L) (g : MapsTo A₀ L U) :
    ∃ A₁ : I × I → ℂ, Continuous A₁ ∧ EqOn A₁ A₀ L ∧ ∀ z, A₁ z ∈ U := by
  obtain ⟨V, sub, inside, φ, chart⟩ := h (A₀ '' L) g.image_subset
    (c.isCompact.image_of_continuousOn f) (k.image A₀ f)
  obtain ⟨e⟩ := chart.homeo
  let _ : TietzeExtension.{0,0} ↥disk := Set.instTietzeExtensionUnitBall (𝕜 := ℂ) (E := ℂ)
  let _ : TietzeExtension.{0,0} ↥V := TietzeExtension.of_homeo e.symm
  let F : C(L,ℂ) := ⟨L.domRestrict A₀, f.domRestrict⟩
  have mem : ∀ z, F z ∈ V := fun z ↦ inside (mem_image_of_mem _ z.property)
  obtain ⟨A₁, stay, eq⟩ := F.exists_forall_mem_restrict_eq c mem
  exact ⟨A₁, A₁.continuous, fun z hz ↦ DFunLike.congr_fun eq ⟨z,hz⟩,
    fun z ↦ sub (stay z)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
