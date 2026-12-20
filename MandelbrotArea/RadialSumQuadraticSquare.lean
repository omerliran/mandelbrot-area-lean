module

public import MandelbrotArea.RadialSumQuadraticChartError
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
# A harmonic majorant of the square of the transition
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

public lemma transition_identity (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    (remainder v R z + (1+z)/(1-z)).re * ‖transition v R z‖^2 = 2*(transition v R z).re := by
  have b := congrArg (fun u ↦ (u*conj (transition v R z)).re) (transition_inverse h e)
  simp only [mul_assoc,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.normSq_eq_norm_sq,mul_zero,sub_zero,Complex.re_ofNat,Complex.im_ofNat,
    Complex.conj_re,zero_mul] at b
  exact b

public lemma poisson_floor (e : z ∈ ball (0:ℂ) 1) :
    1-‖z‖ ≤ 2*((1+z)/(1-z)).re := by
  have p := mem_ball_zero_iff.mp e
  have n := norm_sub_le (1:ℂ) z
  rw [norm_one] at n
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n 2)
    (sub_nonneg.mpr p.le)
  have b : 0 < ‖1-z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    fun x ↦ p.ne (by rw [← x,norm_one])))
  rw [half_real,norm_one,one_pow,← mul_div_assoc,le_div_iff₀ b]
  linarith only [l,mul_nonneg (sq_nonneg (1-‖z‖)) (show 0 ≤ 1+‖z‖ by positivity)]

public theorem transition_square (h : Contact U V v.val (orderOf v.val) R)
    (e : z ∈ ball (0:ℂ) 1) :
    (1-‖z‖)*‖transition v R z‖^2 ≤ 4*(transition v R z).re := by
  have b := transition_identity h e
  rw [Complex.add_re] at b
  have l : 1-‖z‖ ≤ 2*((remainder v R z).re+((1+z)/(1-z)).re) := by
    linarith only [poisson_floor e,remainder_open h e]
  linarith only [b,mul_le_mul_of_nonneg_right l (sq_nonneg ‖transition v R z‖)]

end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
