module

public import MandelbrotArea.AnnulusTurnRing

/-!
# Horizontal periods as circles of a specified radius
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

private theorem wind_hline (s t : ℝ) :
    wind (hline s t) = (Real.exp (2*π*s):ℂ) * wind (t:ℂ) := by
  have e : -(2 * (π:ℂ) * Complex.I) * ((s:ℂ) * Complex.I) = 2 * (π:ℂ) * s := by
    rw [neg_mul,mul_mul_mul_comm,Complex.I_mul_I,mul_neg_one,neg_neg]
  rw [wind,hline,mul_add,e,add_comm,Complex.exp_add,Complex.ofReal_exp,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,wind]

public theorem collar_lap (g : ℂ → ℂ) (s : ℝ) :
    lap (g ∘ wind) s = turnAt g (Real.exp (2*π*s)) := by
  funext u
  rw [lap,comp_apply,wind_hline,turnAt]

public theorem ring_lap (g : ℂ → ℂ) (R s : ℝ) :
    lap (ringMap g R) s = turnAt g (R*Real.exp (2*π*s)) := by
  funext u
  rw [lap,ringMap,wind_hline,turnAt,Complex.ofReal_mul,mul_assoc (R:ℂ)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
