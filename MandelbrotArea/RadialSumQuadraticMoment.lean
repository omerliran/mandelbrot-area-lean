module

public import MandelbrotArea.RadialSumQuadraticTransitionMoment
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
# The contact moment and the second predicted coefficient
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

/-- Difference of the first three moments of a holomorphic function. -/
@[expose] public def contactMoment (f : ℂ → ℂ) :=
  coeff f 3-2*coeff f 2+coeff f 1

public theorem moment_response (U : ↑components) (v : Turn) :
    contactMoment (response U v) =
      -2*(rootWeight U v:ℂ)*coeff (transition v (parentBranch U v)) 2 := by
  simp only [contactMoment,response_mode]
  have e := transition_moment (branch_contact U v) 1
  norm_num at e
  linear_combination (rootWeight U v:ℂ)*e

public theorem moment_sum (U : ↑components) :
    HasSum (fun v ↦ contactMoment (response U v)) (contactMoment (pooled U)) :=
  ((pooled_coeff U 3).sub ((pooled_coeff U 2).mul_left 2)).add (pooled_coeff U 1)

public lemma moment_estimate (U : ↑components) (v : Turn) :
    ‖contactMoment (response U v)‖ ≤ 8*rootWeight U v := by
  have a : 0 ≤ rootWeight U v := sq_nonneg _
  rw [moment_response,norm_mul,norm_mul,norm_neg,Complex.norm_two,
    Complex.norm_real,Real.norm_of_nonneg a]
  exact (mul_le_mul_of_nonneg_left (transition_coeff (branch_contact U v)
    (show 0 < 2 by decide)) (by positivity : 0 ≤ 2*rootWeight U v)).trans_eq (by ring)

public theorem moment_chart (U : ↑components) (v : Turn) :
    contactMoment (response U v) =
      2*predicted U v (parentBranch U v) 2 * conj (velocity (target (U,v)) 1) := by
  rw [moment_response,root_weight,← ratio_power v 2,predicted,
    velocity_contact (branch_contact U v),Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [map_mul,map_neg,Complex.conj_ofReal]
  ring

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
