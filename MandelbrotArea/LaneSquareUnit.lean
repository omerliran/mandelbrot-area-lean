module

public import MandelbrotArea.LaneSquareBasic

/-!
# Uniqueness of the positive radius, direction and rim
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {t r : I} {x y : ℂ}

public theorem unit_ray_eq (x₁ : ‖x‖ = 1) (y₁ : ‖y‖ = 1) (s : 0 < t)
    (e : (t.val : ℂ) * x = (r.val : ℂ) * y) :
    t = r ∧ x = y := by
  have h := congrArg norm e
  rw [norm_mul, norm_mul, x₁, y₁, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg t.property.1, Real.norm_of_nonneg r.property.1] at h
  rw [← h] at e
  exact ⟨Subtype.ext h, mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (show 0 < t.val from s).ne') e⟩

public theorem rimTime_inj : Injective rimTime := by
  intro a b
  cases a <;> cases b <;> simp [rimTime]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
