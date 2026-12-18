module

public import MandelbrotArea.SquareDenominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted radial sum using no mixed quadratic terms
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

open PolynomialGrid MeasureTheory Periods ArithmeticTerm

public theorem inside : zeta Circuit.inside = volume.real attracting :=
  value Circuit.inside inside_sum

public theorem outside : zeta Circuit.outside = 36 - volume.real M :=
  value Circuit.outside outside_sum

public theorem inside_abs : Summable (point Circuit.inside) :=
  absolute Circuit.inside inside_sum.summable

public theorem outside_abs : Summable (point Circuit.outside) :=
  absolute Circuit.outside outside_sum.summable

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2 * (zeta Circuit.inside:ℂ) := by
  have h := moment_zero
  simp only [moment,pow_zero,one_mul] at h
  rw [h,inside]

public theorem area : volume.real M = 36 - zeta Circuit.outside := by
  rw [outside,sub_sub_cancel]

public theorem at_one : F 1 = 1 - (36 - zeta Circuit.outside)/π := by
  rw [← area,area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne',sub_sub_cancel]

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (zeta Circuit.inside)) := by
  rw [inside,attracting,← Grid.sum_area]
  exact lambert_endpoint

public theorem interior : (∑' q, volume.real (layer q)) = zeta Circuit.inside := by
  rw [inside,Grid.sum_area,attracting]

public theorem gap : volume.real exceptional =
    36 - zeta Circuit.outside - zeta Circuit.inside := by
  rw [← area,← interior,period_sum.tsum_eq,sub_sub_cancel]

public theorem null_iff : volume exceptional = 0 ↔
    zeta Circuit.outside + zeta Circuit.inside = 36 := by
  have e := measure_ne_top_of_subset (show exceptional ⊆ M from sdiff_subset) Interior.finite_M
  rw [← measureReal_eq_zero_iff e,gap]
  constructor <;> intro <;> linarith

end
end MandelbrotArea.Factors.Separated
