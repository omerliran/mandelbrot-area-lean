module

public import MandelbrotArea.RadialSumQuadraticEarlyTotal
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
# Second differences of Taylor coefficients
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

public lemma coefficient_sub (u : AnalyticAt ℂ f 0) (w : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun z ↦ f z-g z) n = coeff f n-coeff g n := by
  rw [coeff,iteratedDeriv_fun_sub u.contDiffAt w.contDiffAt,sub_div]
  rfl

public lemma coefficient_scale (u : AnalyticAt ℂ f 0) (a : ℂ) (n : ℕ) :
    coeff (fun z ↦ a*f z) n = a*coeff f n := by
  rw [coeff,iteratedDeriv_const_mul a u.contDiffAt,mul_div_assoc]
  rfl

public lemma coefficient_double_shift (u : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (fun z ↦ (1-z)^2*f z) (n+2) =
      coeff f (n+2)-2*coeff f (n+1)+coeff f n := by
  have q : AnalyticAt ℂ (fun z ↦ z^1*f z) 0 := (analyticAt_id.pow 1).mul u
  have r : AnalyticAt ℂ (fun z ↦ z^2*f z) 0 := (analyticAt_id.pow 2).mul u
  have y : AnalyticAt ℂ (fun z ↦ 2*(z^1*f z)) 0 := analyticAt_const.mul q
  have t : AnalyticAt ℂ (fun z ↦ f z-2*(z^1*f z)) 0 := u.sub y
  rw [show (fun z ↦ (1-z)^2*f z) = (fun z ↦ f z-2*(z^1*f z)+z^2*f z)
    by funext z; ring,coeff_add t r,coefficient_sub u y,
    coefficient_scale q,coeff_shift u 1,coeff_shift u 2]
  simp

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
