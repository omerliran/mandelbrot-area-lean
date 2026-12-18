module

public import MandelbrotArea.QuarticHorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One quartic Horn value for the unweighted radial sum
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

/-- The data depend on the grid program. Its correctness proofs have no effect on
the polynomial or the evaluation point. -/
@[expose] public def radialData : Data :=
  make programDouble certified_double (budget_lt.trans_le (by linarith [in_lower]))

public theorem at_one : radialData.H 1 = ((2 * volume.real attracting:ℝ):ℂ) :=
  make_value _ _ _

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -radialData.H 1 := by
  have h := moment_zero
  simp only [moment,pow_zero,one_mul] at h
  rw [at_one,h]
  push_cast
  ring

public theorem attracting_value : volume.real attracting = (radialData.H 1).re/2 := by
  rw [at_one,Complex.ofReal_re]
  ring

public theorem periods : (∑' q, volume.real (layer q)) = (radialData.H 1).re/2 := by
  rw [← attracting_value,attracting,← Grid.sum_area]

public theorem limit :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 ((radialData.H 1).re/2)) := by
  rw [← periods]
  exact lambert_endpoint

@[expose] public def exteriorData : Data :=
  make (f:=fun n ↦ 128*countF n) (multiply_map programF 128)
    (a:=128*F 1) (by have q := certified_F.times 128; push_cast at q; exact q)
    (budget_lt.trans_le (by linarith [F_lower]))

public theorem exterior : F 1 = (exteriorData.H 1).re/128 := by
  have h : exteriorData.H 1 = ((128*F 1:ℝ):ℂ) := make_value _ _ _
  rw [h,Complex.ofReal_re]
  ring

public theorem full_area : volume.real M = π*(1-(exteriorData.H 1).re/128) := by
  rw [← exterior,area_endpoint]

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
