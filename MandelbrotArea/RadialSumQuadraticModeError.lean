module

public import MandelbrotArea.RadialSumQuadraticModeArea
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

/-!
# A sixth power of the attachment order in each area error
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

public theorem area_error (g : BoundedCollar U δ M)
    (d : 16*(j:ℝ)*ratio v ≤ δ) :
    |modeArea U v j-modelArea U v j| ≤ 2880*π*M^2*j^2*discount 6 v := by
  rcases Nat.eq_zero_or_pos j with rfl|l
  · simp [mode_eq,modelArea]
  have m := g.positive
  have t := ratio_positive v
  have h := branch_contact U v
  rw [mode_eq,modelArea,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ π*j by positivity)]
  have a := sq_variation (coeff (extended (target (U,v))) j)
    (predicted U v (parentBranch U v) j)
  have b := a.trans (mul_le_mul (discrepancy h g l d)
    (add_le_add (child_coeff h g l d) (predicted_cap h g l)) (by positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_left b (show 0 ≤ π*j by positivity)).trans_eq ?_
  rw [show (6:ℕ) = 2*3 by decide,← ratio_power]
  ring

public theorem area_bound (g : BoundedCollar U δ M)
    (d : 16*(j:ℝ)*ratio v ≤ δ) :
    modeArea U v j ≤ 196*π*M^2*j*discount 4 v := by
  rcases Nat.eq_zero_or_pos j with rfl|l
  · simp [mode_eq]
  rw [mode_eq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (child_coeff (branch_contact U v) g l d) 2) (show 0 ≤ π*j by positivity)).trans_eq ?_
  rw [show (4:ℕ) = 2*2 by decide,← ratio_power]
  ring

public theorem model_bound (U : ↑components) (v : Turn) (j : ℕ) :
    modelArea U v j ≤ 16*π*j*rootWeight U v := by
  rcases Nat.eq_zero_or_pos j with rfl|l
  · simp [modelArea]
  have b : 0 ≤ rootWeight U v := sq_nonneg _
  rw [area_predicted]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (transition_coeff (branch_contact U v) l) 2)
      (show 0 ≤ π*j*rootWeight U v by positivity)).trans_eq ?_
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
