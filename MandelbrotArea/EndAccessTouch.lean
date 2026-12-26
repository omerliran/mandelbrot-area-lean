module

public import MandelbrotArea.EndAccessBasic

/-!
# Pulling back relative neighborhoods and intersecting their images
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U W Z : Set ℂ} {f g : ℂ → ℂ} {z w : ℂ}

public theorem Reached.pull (h : Reached U f Z (g z)) (a : AnalyticAt ℂ g z)
    (d : deriv g z ≠ 0) (i : ∀ᶠ y in 𝓝 z, g y ∈ Z → y ∈ W) :
    Reached U (f ∘ g) W z := by
  refine ⟨h.limit,fun N m ↦ ?_⟩
  have b : g '' (N ∩ {y | g y ∈ Z → y ∈ W}) ∈ 𝓝 (g z) := by
    rw [← a.hasStrictDerivAt.map_nhds_eq d]
    exact Filter.image_mem_map (inter_mem m i)
  refine mem_of_superset (h.covers _ b) ?_
  rintro _ ⟨_,⟨⟨y,⟨l,j⟩,rfl⟩,t⟩,rfl⟩
  exact ⟨y,⟨l,j t⟩,rfl⟩

public theorem Reached.meet (h : Reached U f Z z) (k : Reached U g W w)
    (e : f z = g w) {A B : Set ℂ} (a : A ∈ 𝓝 z) (b : B ∈ 𝓝 w) :
    ((f '' (A ∩ Z)) ∩ (g '' (B ∩ W))).Nonempty := by
  have : (𝓝[U] (f z)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h.limit
  have j := k.covers B b
  rw [← e] at j
  exact Filter.nonempty_of_mem (inter_mem (h.covers A a) j)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
