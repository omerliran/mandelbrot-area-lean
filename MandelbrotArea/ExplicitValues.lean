module

public import MandelbrotArea.CompiledSlots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact special values at an explicit integer polynomial

The polynomial and argument use only the finite arithmetic programs
and the integer circuits. Both series converge absolutely over the
whole closed unit polydisk.
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

open MeasureTheory Periods

/-- One multivariate Horn value for the unweighted sum of all radial limits. -/
public theorem radial_sum :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -16 / (π:ℂ)^2 * H inside.Q 1 :=
  PolynomialGrid.unweighted inside

public theorem closed_values :
    Regular inside.Q ∧ Regular outside.Q ∧
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -16 / (π:ℂ)^2 * H inside.Q 1 ∧
      volume.real attracting = PolynomialGrid.corner inside.Q ∧
      volume.real M = 36 - PolynomialGrid.corner outside.Q ∧
      F 1 = 1 - (36 - PolynomialGrid.corner outside.Q) / π ∧
      volume.real exceptional = 36 - PolynomialGrid.corner outside.Q - PolynomialGrid.corner inside.Q :=
  ⟨(total inside).1,(whole outside).1,radial_sum,(total inside).2,
    (whole outside).2,endpoint outside,gap inside outside⟩

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 (PolynomialGrid.corner inside.Q)) :=
  lambert_value inside

public theorem remaining_identity :
    volume.real exceptional = 0 ↔
    (H outside.Q 1).re + (H inside.Q 1).re = (9/2)*π^2 := by
  rw [gap inside outside,PolynomialGrid.corner,PolynomialGrid.corner]
  have p : (0:ℝ) < π^2 := pow_pos Real.pi_pos _
  field_simp
  constructor <;> intro e <;> linarith

end
end MandelbrotArea.Circuit
