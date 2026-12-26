module

public import MandelbrotArea.StripFluxBasic

/-!
# Cartesian divergence of the strip field
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {G : ℂ → ℂ}

public theorem xy_flux (t : ℝ × ℝ) (h : DifferentiableAt ℝ G (xy t)) :
    DifferentiableAt ℝ (G ∘ xy) t ∧
    DifferentiableAt ℝ (fun x => Complex.I * G (xy x)) t := by
  rw [xy_eq] at h ⊢
  have a := h.comp t Complex.equivRealProdCLM.symm.differentiableAt
  exact ⟨a,a.const_mul Complex.I⟩

public theorem xy_div (t : ℝ × ℝ) (h : DifferentiableAt ℝ G (xy t)) :
    fderiv ℝ (G ∘ xy) t (1,0) +
      fderiv ℝ (fun x => Complex.I * G (xy x)) t (0,1) = Faber.bar G (xy t) := by
  rw [xy_eq] at h ⊢
  have a := h.hasFDerivAt.comp t Complex.equivRealProdCLM.symm.hasFDerivAt
  have b := (a.const_mul Complex.I).fderiv
  simp only [comp_apply] at b
  rw [a.fderiv,b]
  rfl

end MandelbrotArea.Periods.Renorm.Coverage.Surface
