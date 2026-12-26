module

public import MandelbrotArea.BaseDiagonalBasic

/-!
# Separate late tests and a common window for a base edge
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i : ℕ} {x a c : ℂ} {P : ℂ ≃ₜ ℂ} {β : ℕ → C(ℝ,ℂ)}
  {M S : Set ℂ} {γ : C(I,ℂ)} {D₁ : C(ℂ,ℂ)}

/-- Every mark other than the initial one has a neighborhood missing the ray. -/
public theorem Rays.near_free (v : Rays m x P β) (z : c ∈ labels m x)
    (q : c ≠ β i 0) : (slit (β i))ᶜ ∈ 𝓝 c := by
  have out : c ∉ β i '' Ici 0 := by
    rintro ⟨s, hs, e⟩
    rcases eq_or_lt_of_le (show 0 ≤ s from hs) with rfl | pos
    · exact q e.symm
    exact (v.marked i).avoid s pos (e.symm ▸ z)
  exact mem_of_superset ((ray_closed (v.escape i)).isOpen_compl.mem_nhds out)
    (compl_subset_compl.mpr (image_mono Ioi_subset_Ici_self))

/-- Sweeping provides the first representative. Its class still admits the
separate avoidance witness for the additional test. -/
public theorem DualArc.of_tests (d : Swept M β i m D₁)
    (v : γ ∈ tests M β i m) (q : Skips M S γ) :
    DualArc M (uncut M β i m) S (γ 0) (γ 1) := by
  have h := d.same v
  exact ⟨D₁.comp γ, h.zero, h.one, fun t l r => d.away (v.1.2.2.2.2 t l r), q.change h.symm⟩

public theorem webGraph.dual (h : webGraph m x P β 0 a c) :
    ∀ᶠ i in atTop, ∀ᶠ l in atTop, ∀ D : C(ℂ,ℂ), Swept (labels m x) β i m D →
      DualArc (labels m x) (uncut (labels m x) β i m) (slit (β l)) a c := by
  obtain ⟨_, γ, rfl, rfl, g⟩ := h
  change γ ∈ late (labels m x) β at g
  filter_upwards [late.tests g m] with i hi
  filter_upwards [g.2] with l hl
  exact fun _ d => DualArc.of_tests d hi hl

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
