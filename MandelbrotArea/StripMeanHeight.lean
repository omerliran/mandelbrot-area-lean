module

public import MandelbrotArea.StripMeanBasic

/-!
# Horizontal height integrals on a strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {f : ℂ → ℂ} {h H p q t : ℝ}

public theorem StripShift.integral_im (d : StripShift f h p q) (v : t ∈ Ioo 0 h) :
    heightIntegral f p t = (∫ x : ℝ in 0..p, f ((x:ℂ)+(t:ℂ)*Complex.I)).im :=
  Complex.imCLM.intervalIntegral_comp_comm ((d.cont v).intervalIntegrable _ _)

public theorem StripShift.pos_integral (d : StripShift f h p q) (v : t ∈ Ioo 0 h)
    (l : ∀ x : ℝ, 0 < (f ((x:ℂ)+(t:ℂ)*Complex.I)).im) :
    0 < heightIntegral f p t :=
  intervalIntegral.integral_pos d.pos (Complex.continuous_im.comp (d.cont v)).continuousOn
    (fun x _ => (l x).le) ⟨0, left_mem_Icc.mpr d.pos.le, l 0⟩

public theorem StripShift.le_integral (d : StripShift f h p q) (v : t ∈ Ioo 0 h)
    (l : ∀ x : ℝ, (f ((x:ℂ)+(t:ℂ)*Complex.I)).im ≤ H) :
    heightIntegral f p t ≤ p * H := by
  calc
    heightIntegral f p t ≤ ∫ _ : ℝ in 0..p, H :=
      intervalIntegral.integral_mono_on d.pos.le
        ((Complex.continuous_im.comp (d.cont v)).intervalIntegrable _ _)
        intervalIntegrable_const (fun x _ => l x)
    _ = p * H := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
