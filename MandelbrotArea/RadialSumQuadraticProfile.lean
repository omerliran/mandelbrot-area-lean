module

public import MandelbrotArea.RadialSumQuadraticSchur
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
# The contact value at a boundary point and the mean on every inner circle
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

public lemma schur_endpoint (h : Contact U V v.val (orderOf v.val) R) :
    1-schur v R 1 ≠ 0 := by
  rw [schur]
  have q := shift_ne (remainder_root h)
  have a : 1-(remainder v R 1-1)/(remainder v R 1+1) = 2/(remainder v R 1+1) := by
    field_simp
    ring
  rw [a]
  exact div_ne_zero (by norm_num) q

public theorem profile_root (h : Contact U V v.val (orderOf v.val) R) :
    profile v R 1 = invariant U v := by
  rw [profile,one_mul,invariant_eq h]
  apply (div_eq_iff (schur_endpoint h)).mpr
  unfold schur
  have p := shift_ne (remainder_root h)
  field_simp
  ring

public theorem profile_regular (h : Contact U V v.val (orderOf v.val) R) :
    AnalyticAt ℂ (profile v R) 1 ∧ AnalyticOnNhd ℂ (profile v R) (ball 0 1) := by
  have H {z : ℂ} (a : AnalyticAt ℂ (schur v R) z) (b : 1-z*schur v R z ≠ 0) :
      AnalyticAt ℂ (profile v R) z :=
    (analyticAt_const.add (analyticAt_id.mul a)).div
      (analyticAt_const.sub (analyticAt_id.mul a)) b
  constructor
  · have t := (remainder_regular h).1
    exact H ((t.sub analyticAt_const).div (t.add analyticAt_const) (shift_ne (remainder_root h)))
      (by rw [one_mul]; exact schur_endpoint h)
  intro z e
  exact H (schur_analytic h z e) (sub_ne_zero.mpr (fun g ↦ (schur_product h e).ne
    (by rw [← g,norm_one])))

public theorem profile_mean (h : Contact U V v.val (orderOf v.val) R)
    (o : |r| < 1) : Real.circleAverage (profile v R) 0 r = 1 := by
  have H : Real.circleAverage (profile v R) 0 r = profile v R 0 :=
    DiffContOnCl.circleAverage ((profile_regular h).2.differentiableOn.diffContOnCl_ball
      (closedBall_subset_ball o))
  rw [H]
  simp [profile]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
