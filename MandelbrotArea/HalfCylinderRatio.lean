module

public import MandelbrotArea.HalfCylinderBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rank as a function of strip height
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {L₀ R₀ z : ℂ}

public theorem Ends.strip_rank (d : Ends L₀ R₀) (a : z ∈ band 1) :
    rankAt L₀ R₀ (unchannel L₀ R₀ z) = Real.cos (π*z.im) / Real.sin (π*z.im) := by
  rw [rankAt,unchannel,d.back (unfold_up a).le,unfoldLevel,Complex.exp_re,Complex.exp_im,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simp [Complex.mul_im]

public theorem Ends.low_pos (d : Ends L₀ R₀) (a : z ∈ band (1/2)) :
    0 < rankAt L₀ R₀ (unchannel L₀ R₀ z) := by
  have lo := mul_pos Real.pi_pos a.1
  have hi := mul_lt_mul_of_pos_left a.2 Real.pi_pos
  rw [mul_one_div] at hi
  rw [d.strip_rank (band_thin (half_lt_self zero_lt_one).le a)]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans lo,hi⟩)
    (Real.sin_pos_of_pos_of_lt_pi lo (hi.trans (half_lt_self Real.pi_pos)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
