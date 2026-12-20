module

public import MandelbrotArea.RadialSumQuadraticChildCoefficients
public import MandelbrotArea.RadialSumLogDiskParseval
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
# Area of the true and approximating charts mode by mode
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

/-- Actual and predicted contributions to area at a single index. -/
@[expose] public def modeArea (U : ↑components) (v : Turn) (j : ℕ) :=
  centerTerm (central (target (U,v))) j

@[expose] public def modelArea (U : ↑components) (v : Turn) (j : ℕ) :=
  π*j*‖predicted U v (parentBranch U v) j‖^2

public lemma mode_eq (U : ↑components) (v : Turn) (j : ℕ) :
    modeArea U v j = π*j*‖coeff (extended (target (U,v))) j‖^2 := by
  rw [modeArea,centerTerm,LogDisk.coefficient_eq]

public lemma area_predicted (U : ↑components) (v : Turn) (j : ℕ) :
    modelArea U v j =
      π*j*rootWeight U v*‖coeff (transition v (parentBranch U v)) j‖^2 := by
  rw [modelArea,root_weight,predicted,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (ratio_positive v).le,mul_pow,mul_pow,ratio_power]
  ring

public theorem mode_sum (U : ↑components) (v : Turn) :
    HasSum (modeArea U v) (volume.real (target (U,v)).val) :=
  Collar.area_sum (target (U,v))

public lemma sq_variation (a b : ℂ) :
    |‖a‖^2-‖b‖^2| ≤ ‖a-b‖*(‖a‖+‖b‖) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖a‖+‖b‖ by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
