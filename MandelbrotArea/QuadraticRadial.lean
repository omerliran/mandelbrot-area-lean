module

public import MandelbrotArea.FactorValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted sum and the exterior area from quadratic factors
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

open PolynomialGrid MeasureTheory Periods ArithmeticTerm
variable {d : ℕ → ℕ} {a : ℝ}

@[expose] public def Z (q : Data d) :=
  Register.value q.p finSumFinEquiv (.inl 2)

public theorem quadratic (q : Data d) (h : HasSum (jump d) a) :
    Z q = a :=
  Register.evaluate q.p finSumFinEquiv _ (weighted q.spec h)

public theorem summable (q : Data d) (h : Summable (jump d)) :
    Summable (Register.zeta q.p finSumFinEquiv (.inl 2)) :=
  (Register.zeta_sum q.p finSumFinEquiv _ (weighted q.spec h.hasSum)).summable

public theorem inside : Z Circuit.inside = volume.real attracting :=
  quadratic Circuit.inside inside_sum

public theorem outside : Z Circuit.outside = 36 - volume.real M :=
  quadratic Circuit.outside outside_sum

public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2 * (Z Circuit.inside:ℂ) := by
  have h := moment_zero
  simp only [moment,pow_zero,one_mul] at h
  rw [h,inside]

public theorem area : volume.real M = 36 - Z Circuit.outside := by rw [outside,sub_sub_cancel]

public theorem at_one : F 1 = 1 - (36 - Z Circuit.outside)/π := by
  rw [← area,area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne',sub_sub_cancel]

public theorem gap : volume.real exceptional =
    36 - Z Circuit.outside - Z Circuit.inside := by
  rw [← area,inside,attracting,← Grid.sum_area,period_sum.tsum_eq,sub_sub_cancel]

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (Z Circuit.inside)) := by
  rw [inside,attracting,← Grid.sum_area]
  exact lambert_endpoint

end
end MandelbrotArea.Factors
