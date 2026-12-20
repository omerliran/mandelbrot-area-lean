module

public import MandelbrotArea.RadialSumQuadraticParentTaylor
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
# Exact remainder after linearizing the Cayley transform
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

public theorem transition_analytic (h : Contact U V v.val (orderOf v.val) R) :
    AnalyticOnNhd ℂ (transition v R) (ball 0 1) := by
  intro z e
  have a := h.analytic _ e
  exact (analyticAt_const.mul (a.sub analyticAt_const)).div
    (analyticAt_const.mul (a.add analyticAt_const))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ratio_positive v).ne') (transition_ne h e).2)

public lemma transition_residue (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    2*(R z-v.val-(ratio v:ℂ)*v.val*transition v R z) =
      (ratio v:ℂ)*transition v R z*(R z-v.val) := by
  have p := (transition_ne h e).2
  have q := Complex.ofReal_ne_zero.mpr (ratio_positive v).ne'
  unfold transition
  field_simp
  ring

public lemma transition_difference (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) (a : ratio v*‖transition v R z‖ ≤ 1) :
    ‖R z-v.val-(ratio v:ℂ)*v.val*transition v R z‖ ≤
      (ratio v*‖transition v R z‖)^2 := by
  have b := congrArg norm (transition_residue h e)
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_two,Complex.norm_real,
    Real.norm_of_nonneg (ratio_positive v).le] at b
  have c := mul_le_mul_of_nonneg_left (transition_room h e a)
    (mul_nonneg (ratio_positive v).le (norm_nonneg (transition v R z)))
  linarith only [b,c]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
