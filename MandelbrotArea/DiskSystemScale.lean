module

public import MandelbrotArea.DiskSystemInitial
import MandelbrotArea.ReturnFrameDisk
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Normalization of a separated return

Scale both charts by the same nonzero quadratic coefficient. Undoing this
scale recovers the original disks and turns the chart derivative formula
into the exact square relation in normalized coordinates.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {U V : Set ℂ} {c : ℂ} {ψ φ g : ℂ → ℂ}

private lemma scale_disk (h : DiskMap g U) (v : dyn c m ≠ 0) :
    DiskMap (fun w => dyn c m * g w) ((fun w => dyn c m * g w) '' disk) ∧
      physical m c '' ((fun w => dyn c m * g w) '' disk) = U := by
  refine ⟨DiskMap.of_bij (fun w p => analyticAt_const.mul (h.analytic w p))
    (InjOn.bijOn_image fun _ p _ q e => h.bij.injOn p q (mul_left_cancel₀ v e)),?_⟩
  rw [image_image]
  simpa only [physical,mul_div_cancel_left₀ _ v] using h.bij.image_eq

/-- Normalize the two charts while preserving the physical tower. -/
public theorem ApartReturn.frame (h : ApartReturn m c U V) :
    ∃ ψ φ, Frame m c ψ φ ∧ physical m c '' (ψ '' disk) = U ∧
      physical m c '' (φ '' disk) = V := by
  obtain ⟨α,β,t⟩ := h.returnMap.charts
  obtain ⟨a,e⟩ := scale_disk t.source t.nonzero
  obtain ⟨b,d⟩ := scale_disk t.target t.nonzero
  refine ⟨_,_,⟨t.nonzero,a,b,by simp [t.center],?_,?_,?_⟩,e,d⟩
  · intro w p
    rw [normalized,mul_div_cancel_left₀ _ t.nonzero,t.equation w p]
  · rw [e]
    exact h.tower
  rw [e,d]
  exact h.outside

/-- The normalized target derivative is the square of the source derivative. -/
public lemma Frame.radius (h : Frame m c ψ φ) : deriv φ 0 = deriv ψ 0 ^ 2 := by
  have t : Renorm.Charts c m (physical m c '' (ψ '' disk)) (physical m c '' (φ '' disk))
      (physical m c ∘ ψ) (physical m c ∘ φ) := by
    refine ⟨physical_map h.source h.ne,physical_map h.target h.ne,by simp [h.zero,physical],?_⟩
    intro w hw
    rw [comp_apply,comp_apply,← h.equation w hw,physical,physical,normalized,
      mul_div_cancel_left₀ _ h.ne]
  have der (f : ℂ → ℂ) : deriv (physical m c ∘ f) 0 = deriv f 0 / dyn c m := by
    simp only [comp_def,physical,deriv_div_const]
  have e := t.derivative
  rw [der,der] at e
  apply (div_left_inj' h.ne).mp
  rw [e,div_pow,pow_two (dyn c m),← div_div,mul_div_cancel₀ _ h.ne]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
