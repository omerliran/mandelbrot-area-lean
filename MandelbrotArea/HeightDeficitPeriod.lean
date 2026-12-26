module

public import MandelbrotArea.HeightDeficitBasic

/-!
# Moving a horizontal coordinate by whole periods preserves height
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {f : ℂ → ℂ} {p q t : ℝ}

public theorem StripShift.close_height (d : StripShift f 1 p q) (h₀ : t ∈ Ioo 0 1)
    (u v : ℝ) : ∃ w : ℝ, |w-v| ≤ p ∧ (f (hline t u)).im = (f (hline t w)).im := by
  obtain ⟨n, hw, -⟩ := existsUnique_add_zsmul_mem_Ico d.pos u v
  rw [zsmul_eq_mul] at hw
  refine ⟨u + (n:ℝ)*p, ?_, ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
    exact sub_le_iff_le_add'.mpr hw.2.le
  · have e : hline t (u + (n:ℝ)*p) = hline t u + (n:ℂ)*(p:ℂ) := by
      apply Complex.ext <;> simp
    rw [e, d.int_step (hline_in h₀ u) n]
    simp

end MandelbrotArea.Periods.Renorm.Coverage.Surface
