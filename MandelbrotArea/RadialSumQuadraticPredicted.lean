module

public import MandelbrotArea.RadialSumQuadraticChartAverage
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
# The discrepancy in each positive Taylor coefficient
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

/-- Leading child coefficient. The only child data are the coefficients
of the normalized transition, which can be recovered from the profile. -/
@[expose] public def predicted (U : ↑components) (v : Turn) (R : ℂ → ℂ) (j : ℕ) :=
  (ratio v:ℂ)*velocity U v.val*coeff (transition v R) j

public theorem chartError_exact (h : Contact U V v.val (orderOf v.val) R)
    (l : 0 < j) :
    coeff (chartError U V v R) j = coeff (extended V) j - predicted U v R j := by
  have u := at_circle V (show ‖(0:ℂ)‖ ≤ 1 by simp)
  have y := transition_analytic h 0 (mem_ball_self one_pos)
  have a : AnalyticAt ℂ (fun z ↦ extended V z-extended U v.val) 0 := u.sub analyticAt_const
  have b : AnalyticAt ℂ (fun z ↦ (ratio v:ℂ)*velocity U v.val*transition v R z) 0 :=
    analyticAt_const.mul y
  unfold coeff chartError predicted
  rw [iteratedDeriv_fun_sub a.contDiffAt b.contDiffAt,iteratedDeriv_fun_sub u.contDiffAt
      analyticAt_const.contDiffAt,iteratedDeriv_const,ite_eq_right l.ne',sub_zero,
      iteratedDeriv_const_mul _ y.contDiffAt]
  unfold coeff
  ring

public lemma inner_radius (l : 0 < j) :
    0 ≤ 1-1/(2*(j:ℝ)) ∧ 1-1/(2*(j:ℝ)) < 1 ∧
    1/2 ≤ (1-1/(2*(j:ℝ)))^j := by
  have q : (1:ℝ) ≤ j := by exact_mod_cast l
  have n : 0 < (j:ℝ) := by positivity
  have d : 1/(2*(j:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨sub_nonneg.mpr d,sub_lt_self _ (by positivity),?_⟩
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith only [d]) j)
  field_simp
  linarith

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
