module

public import MandelbrotArea.RadialSumQuadraticSecondDifference
public import MandelbrotArea.RadialSumQuadraticPooledCoefficient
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
# Recovering every transition mode by a second difference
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

/-- Each positive frequency of the transition is a second difference
of frequencies of the mean-one profile, with a correction at the first. -/
public theorem transition_moment (h : Contact U V v.val (orderOf v.val) R) (n : ℕ) :
    2 * coeff (transition v R) (n+1) =
      -(if n = 0 then 1 else 0) -
      (coeff (profile v R) (n+2)-2*coeff (profile v R) (n+1)+coeff (profile v R) n) := by
  have a := transition_analytic h 0 (mem_ball_self one_pos)
  have b := (profile_regular h).2 0 (mem_ball_self one_pos)
  have d : AnalyticAt ℂ (fun z ↦ z^1*transition v R z) 0 := (analyticAt_id.pow 1).mul a
  have p : AnalyticAt ℂ (fun z : ℂ ↦ 1-z^2) 0 := by fun_prop
  have y : AnalyticAt ℂ (fun z ↦ (1-z)^2*profile v R z) 0 :=
    ((analyticAt_const.sub analyticAt_id).pow 2).mul b
  have e : (fun z ↦ 2*(z^1*transition v R z)) =ᶠ[𝓝 0]
      (fun z ↦ 1-z^2-(1-z)^2*profile v R z) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z l
    rw [pow_one,← mul_assoc,profile_transition h l]
  have s := coeff_congr e (n+2)
  rw [coefficient_scale d,coeff_shift a 1,coefficient_sub p y,coefficient_double_shift b] at s
  have F : coeff (fun z : ℂ ↦ 1-z^2) (n+2) = -(if n = 0 then 1 else 0) := by
    have v : AnalyticAt ℂ (fun z : ℂ ↦ z^2) 0 := analyticAt_id.pow 2
    rw [coefficient_sub analyticAt_const v,coeff,coeff,iteratedDeriv_const,
      iteratedDeriv_fun_pow_zero]
    by_cases k : n = 0
    · norm_num [k]
    simp [k]
  rw [F] at s
  simpa using s

public lemma response_mode (U : ↑components) (v : Turn) (n : ℕ) :
    coeff (response U v) n =
      (rootWeight U v:ℂ)*coeff (profile v (parentBranch U v)) n := by
  have b := (profile_regular (branch_contact U v)).2 0 (mem_ball_self one_pos)
  rw [show response U v = (fun z ↦ (rootWeight U v:ℂ)*profile v (parentBranch U v) z) by
    funext z; exact mul_comm _ _,coefficient_scale b]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
