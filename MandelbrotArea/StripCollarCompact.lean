module

public import MandelbrotArea.StripCollarBasic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A uniform upper collar over a compact real interval
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {V : Set ℂ}

/-- Local inclusion on the upper side of the real line gives a positive
uniform height over each compact base interval. -/
public theorem compact_base (h : ∀ x ∈ axis, ∀ᶠ z in 𝓝 x, 0 < z.im → z ∈ V) (p : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Icc (0:ℝ) p, ∀ y ∈ Ioo (0:ℝ) η, (t:ℂ) + (y:ℂ) * Complex.I ∈ V := by
  have sub : Complex.ofReal '' Icc (0:ℝ) p ⊆ interior {z : ℂ | 0 < z.im → z ∈ V} := by
    rintro _ ⟨t, _, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (h _ (Complex.ofReal_im t))
  obtain ⟨η, pos, inc⟩ := (isCompact_Icc.image Complex.continuous_ofReal
    ).exists_thickening_subset_open isOpen_interior sub
  refine ⟨η, pos, ?_⟩
  intro t ht y hy
  have near : (t:ℂ) + (y:ℂ) * Complex.I ∈ thickening η (Complex.ofReal '' Icc (0:ℝ) p) := by
    refine mem_thickening_iff.mpr ⟨_, mem_image_of_mem _ ht, ?_⟩
    simpa [dist_eq_norm, norm_mul, abs_of_pos hy.1] using hy.2
  exact interior_subset (inc near) (by simpa using hy.1)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
