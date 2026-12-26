module

public import MandelbrotArea.ShoreAxisBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Changing the pole in a real coordinate on the circle
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {b : ℂ} {A : Set ℂ} {l r t : ℝ}

public theorem arcPoint_flatten (q : ‖b‖ = 1) (i : t ≠ r) :
    flatten (arcPoint b r) (arcPoint b t) = (((r*t+1)/(r-t) : ℝ):ℂ) := by
  have ne : (r:ℂ) - t ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne i.symm)
  rw [flatten,div_eq_iff (sub_ne_zero.mpr ((arcPoint_inj q).ne i.symm)),
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_sub,arcPoint,arcPoint,bend,bend]
  field_simp [arcPoint_ne r,arcPoint_ne t,ne]
  linear_combination -2 * b * Complex.I * ((r:ℂ)-t) * Complex.I_sq

public theorem Segment.cross (d : Segment b A l r) (i : t ≠ r) :
    target (arcPoint b l) (arcPoint b r) (arcPoint b t) =
      ((((r^2+1)*(t-l))/((r-t)*(r-l)) : ℝ):ℂ) := by
  rw [target,arcPoint_flatten d.pole i,arcPoint_flatten d.pole d.proper.ne,
    ← Complex.ofReal_sub]
  congr 1
  field_simp [sub_ne_zero.mpr i.symm,sub_ne_zero.mpr d.proper.ne.symm]
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
