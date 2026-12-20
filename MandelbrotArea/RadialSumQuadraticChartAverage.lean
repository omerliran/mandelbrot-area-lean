module

public import MandelbrotArea.RadialSumQuadraticSquare
public import MandelbrotArea.RadialSumQuadraticMajorant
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
# A coefficient error bound from the real part of the transition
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

public lemma transition_range (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) : 0 ≤ (transition v R z).re := by
  linarith only [transition_square h e,mul_nonneg (sub_nonneg.mpr
    (mem_ball_zero_iff.mp e).le) (sq_nonneg ‖transition v R z‖)]

public lemma transition_start (h : Contact U V v.val (orderOf v.val) R) :
    (transition v R 0).re ≤ 2 := by
  have y := transition_bound h (mem_ball_self one_pos)
  rw [norm_zero,sub_zero,one_mul,sub_zero,norm_one,mul_one] at y
  exact (Complex.re_le_norm _).trans y

public theorem chartError_coeff (h : Contact U V v.val (orderOf v.val) R)
    (g : BoundedCollar U δ M) (a : 0 ≤ r) (p : r < 1)
    (d : 8/(1-r)*ratio v ≤ δ) (j : ℕ) :
    ‖coeff (chartError U V v R) j‖ * r^j ≤ 40*M*ratio v^2/(1-r) := by
  have P := g.positive
  have Y := sub_pos.mpr p
  refine (coeff_majorant (chartError_analytic h) (transition_analytic h) a p
    (B:=20*M*ratio v^2/(1-r)) ?_ j).trans ?_
  · intro z l
    have k := transition_square h (mem_ball_zero_iff.mpr (l.trans_lt p))
    rw [l] at k
    refine (chartError_inner h g p d l.le).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ Y]
    linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ 5*M*ratio v^2 by positivity)]
  exact (mul_le_mul_of_nonneg_left (transition_start h) (by positivity)).trans_eq (by ring)

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
