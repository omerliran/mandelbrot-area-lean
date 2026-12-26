module

public import MandelbrotArea.HitGapBasic

/-!
# Testing a strip map on the image of an open gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {B : Layout Idx} {F : ℂ → ℂ} {x : ℂ} {n : ℕ}
  {ρ : ℂ → ℝ} {ζ : I → ℂ}

public theorem StripMap.test_on (g : StripMap F) (j : MapsTo ζ (Ioo 0 1) (band 1))
    (u₀ : ∀ v ∈ Ioo (0:I) 1, stripWeight F (ζ v) ≤ ρ (F (ζ v))) :
    StripTest F (ζ '' Ioo 0 1) ρ := by
  refine ⟨g.reg.mono j.image_subset,?_⟩
  rintro _ ⟨v,m,rfl⟩
  have h := mul_le_mul_of_nonneg_right (u₀ v m) (stripJac_nonneg F (ζ v))
  rwa [g.cancel (j m),stripJac_in F (j m)] at h

public theorem PhysicalSheet.strip_map (g : PhysicalSheet B (quad x)^[n] F)
    (j : Disjoint B.region (rawPost x n)) (i : Idx) :
    StripMap (F ∘ (B.side i).lift) := by
  obtain ⟨a,b⟩ := g.regular fun r p q =>
    disjoint_right.mp j (mem_rawPost.mpr ⟨r,⟨p,q⟩,rfl⟩)
  exact (B.side i).physical_map a b

end MandelbrotArea.Periods.Renorm.Coverage.Surface
