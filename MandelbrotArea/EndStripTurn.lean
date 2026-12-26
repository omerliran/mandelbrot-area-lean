module

public import MandelbrotArea.EndStripBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-!
# Integer periods of the collar coordinate
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

public theorem wind_eq (x y : ℂ) : wind x = wind y ↔ ∃ n : ℤ, x = y + (n:ℂ) := by
  rw [wind,wind,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,e⟩
    refine ⟨-n,?_⟩
    have nz : -(2 * π * Complex.I) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    apply mul_left_cancel₀ nz
    rw [e,Int.cast_neg]
    ring
  rintro ⟨n,rfl⟩
  refine ⟨-n,?_⟩
  rw [Int.cast_neg]
  ring

public theorem wind_add (z : ℂ) (n : ℤ) : wind (z + (n:ℂ)) = wind z :=
  (wind_eq _ _).mpr ⟨n,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
