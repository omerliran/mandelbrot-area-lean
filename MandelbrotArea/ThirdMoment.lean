module

public import MandelbrotArea.CubicPair
public import MandelbrotArea.CubicTail
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Period three and the third radial moment

Only rational operations, conjugation, π, the roots of a fixed cubic
and finitely many Horn values occur in the evaluation. The unweighted
sum retains the contributions of periods four and above.
-/

open Filter Metric Function MeasureTheory Finset MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

open scoped ComplexConjugate

namespace Label
open ProductSeries
variable (a : Label)

public theorem x_ne : a.x ≠ 0 := by
  have h : a.q ≠ 0 := left_ne_zero_of_mul (a.q_relation ▸
    (by norm_num : (11:ℂ) ≠ 0))
  exact div_ne_zero (neg_ne_zero.mpr h) (mul_ne_zero a.p_ne a.s_ne)

public theorem y_ne : a.y ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero a.p_ne (pow_ne_zero _ a.s_ne))

public theorem absolute {h g d m : ℕ} (t : h+2*d=g+m) :
    Summable (Horn.term (top h g d m) (bottom h d m) (a.x*conj a.x)
      (a.y*conj a.y) (a.y*(conj a.x)^2)) ∧
    Summable (Horn.term (top h g d m) (bottom h d m) (conj a.x*a.x)
      (conj a.y*a.y) (conj a.y*a.x^2)) :=
  ⟨horn_summable a.bounds (conj_small a.bounds) a.y_ne (by simpa using a.x_ne) t,
    horn_summable (conj_small a.bounds) a.bounds (by simpa using a.y_ne) a.x_ne t⟩

public theorem branch_evaluation :
    (volume.real a.comp.val : ℂ) = evaluation a.x a.y a.u a.v := by
  rw [← a.mass_sum.tsum_eq,Complex.ofReal_tsum]
  exact (evaluation_sum a.bounds a.u a.v).tsum_eq

end Label

@[expose] public def third : ℝ :=
  (∑ a : Label, ProductSeries.evaluation a.x a.y a.u a.v).re

public theorem third_eq : Periods.area 3 = third := by
  rw [Label.area_three,third]
  simp_rw [← Label.branch_evaluation,← Complex.ofReal_sum,Complex.ofReal_re]

public theorem integral_eq : (∫ a in domain, ‖2*a+1‖^2) = third := by
  rw [← third_eq,Periods.area,layer_three,Three.area]

public theorem third_moment : moment 3 = (3:ℂ)*π/4 + 2*third := by
  rw [moment_finite (by decide : 0 < 3),Nat.prime_three.divisors,← third_eq]
  norm_num [signedArea,Periods.area,layer_one,Interior.cardioid_area]
  ring

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2*((7*π/16 + third + ∑' n : ℕ, Periods.area (n+4) : ℝ) : ℂ) := by
  have e := moment_formula 0
  simp only [moment,pow_zero,one_mul,signedArea,dvd_zero,↓reduceIte] at e
  rw [e]
  have h : (∑' q, Periods.area q) = volume.real M - volume.real exceptional := period_sum.tsum_eq
  have k : (∑' n : ℕ, Periods.area (n+4)) =
      volume.real M - volume.real exceptional - (7*π/16+third) := by
    rw [← integral_eq]
    exact later_sum.tsum_eq
  rw [h,k,add_sub_cancel]

public theorem exterior :
    F 1 = 9/16 - (third + (∑' n : ℕ, Periods.area (n+4)) + volume.real exceptional) / π := by
  rw [← integral_eq]
  exact Periods.F_one

end
end MandelbrotArea.Three
