module

public import MandelbrotArea.TraceEnergy
public import MandelbrotArea.Synthesis
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted radial sum in terms of the residues of a single sequence of rational functions
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open MeasureTheory

public theorem row_total : HasSum row (volume.real attracting / π) :=
  total_mass.prod_fiberwise row_sum

public theorem row_nonneg (n : ℕ) : 0 ≤ row n := by
  unfold row
  exact Finset.sum_nonneg fun _ _ ↦ by unfold mass; positivity

public theorem layers :
    (∑' q, volume.real (layer q)) = π * ∑' n, row n := by
  rw [Grid.sum_area,row_total.tsum_eq,mul_div_cancel₀ _ Real.pi_pos.ne',attracting]

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -2 * (π:ℂ) * (∑' n, row n : ℝ) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e]
  have t : volume.real attracting = π * ∑' n, row n := by
    rw [row_total.tsum_eq,mul_div_cancel₀ _ Real.pi_pos.ne']
  rw [t]
  push_cast
  ring

public theorem lambert : Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1)
    (𝓝 (π * ∑' n, row n)) := by
  rw [← layers]
  exact lambert_endpoint

public theorem gap :
    Tendsto gridGap atTop (𝓝 (π * (1-F 1-∑' n, row n))) := by
  have b := layers
  rw [period_sum.tsum_eq,area_endpoint] at b
  rw [show π * (1-F 1-∑' n, row n) = volume.real exceptional by linarith]
  exact gap_converges

public theorem null_iff : volume exceptional = 0 ↔ F 1 + ∑' n, row n = 1 := by
  rw [← gap_zero_iff]
  have b := gap
  constructor
  · intro t
    have y := tendsto_nhds_unique b t
    linarith [(mul_eq_zero.mp y).resolve_left Real.pi_pos.ne']
  intro l
  rwa [show 1-F 1-∑' n, row n = 0 by linarith,mul_zero] at b

end
end MandelbrotArea.Periods.Susceptibility
