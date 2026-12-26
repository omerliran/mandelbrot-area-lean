module

public import MandelbrotArea.StripFluxBasic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating a half-open strip window on the closed Cartesian rectangle
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {s : ℝ}

public theorem trimWindow_integral (h : 0 < s) (p : ℝ) (f : ℂ → ℂ) :
    (∫ z in trimWindow p s, f z) = ∫ x in tile p s, f (xy x) := by
  have pre : xy ⁻¹' trimWindow p s = Ico 0 p ×ˢ Ioo s (1/2) := by
    ext x
    simp only [mem_preimage, trimWindow, mem_inter_iff, window, band, mem_ofPred_eq,
      xy_re, xy_im, mem_prod, mem_Ioo]
    exact ⟨fun q => ⟨q.1.2, q.2, q.1.1.2⟩, fun q => ⟨⟨⟨h.trans q.2.1, q.2.2⟩, q.1⟩, q.2.1⟩⟩
  have seams : volume.restrict (xy ⁻¹' trimWindow p s) = volume.restrict (tile p s) := by
    rw [pre, tile, ← Icc_prod_Icc]
    change (volume.prod volume).restrict _ = (volume.prod volume).restrict _
    rw [← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ico_ae_eq_Icc, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have eq : xy = Complex.measurableEquivRealProd.symm := xy_eq
  have mp : MeasurePreserving xy volume volume := by
    rw [eq]
    exact Complex.volume_preserving_equiv_real_prod.symm _
  have emb : MeasurableEmbedding xy := by
    rw [eq]
    exact Complex.measurableEquivRealProd.symm.measurableEmbedding
  rw [← mp.setIntegral_preimage_emb emb f, seams]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
