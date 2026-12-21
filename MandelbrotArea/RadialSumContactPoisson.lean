module

public import MandelbrotArea.RadialSumContactPole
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

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
/-!
# Poisson majorization on an inner disk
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

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}

namespace Spread
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

variable {e : Edge} {h g₀ : ℂ → ℂ}

namespace Prefix
variable {u : ℝ}

@[expose] public def weighted (f : ℂ → ℂ) (u r : ℝ) (z : ℂ) :=
  ((1-u^2*r^2)/‖pole u z‖^2) • f z

public lemma poisson (h : AnalyticOnNhd ℂ f (ball 0 1))
    (a : 0 < r) (b : r < 1) (p : 0 ≤ u) (l : u ≤ 1) :
    (∫ x in Ioo (-π) π, weighted f u r (circleMap 0 r x)) = (2*π) • f (u*r^2:ℝ) := by
  apply Pushforward.circle_constant
  have d : DiffContOnCl ℂ f (ball 0 r) :=
    (h.differentiableOn.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball b))).diffContOnCl
  apply Eq.trans _ (d.circleAverage_poissonKernel_smul' (sample a b p l))
  apply Real.circleAverage_congr_sphere
  intro z m
  have e : ‖z‖ = r := by simpa [abs_of_pos a] using m
  rw [weighted,← pole_kernel a p e]

public lemma weight_integrable (h : AnalyticOnNhd ℂ f (ball 0 1))
    (a : 0 < r) (b : r < 1) (p : 0 ≤ u) (l : u ≤ 1) :
    IntegrableOn (fun x ↦ weighted f u r (circleMap 0 r x)) (Ioo (-π) π) := by
  have y : Continuous (fun x ↦ pole u (circleMap 0 r x)) :=
    continuous_const.sub (continuous_const.mul (continuous_circleMap _ _))
  have c : Continuous (fun x ↦ weighted f u r (circleMap 0 r x)) :=
    (continuous_const.div (y.norm.pow 2)
      (fun x ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (pole_ne p l (arc_point a.le b x))))).smul
      (arc_continuous a.le b h)
  exact c.integrableOn_Icc.mono_set Ioo_subset_Icc_self

public lemma mean_le (h : AnalyticOnNhd ℂ f (ball 0 1)) (v : AnalyticOnNhd ℂ g (ball 0 1))
    (d : ∀ z ∈ ball (0:ℂ) 1, ‖g z‖^2 ≤ (f z).re)
    (a : 0 < r) (b : r < 1) (p : 0 ≤ u) (l : u ≤ 1) :
    (1-u^2*r^2)*(∫ x in -π..π, ‖primitive g u (circleMap 0 r x)‖^2) ≤
      2*π*(f (u*r^2:ℝ)).re := by
  have t := weight_integrable h a b p l
  have k := ((arc_continuous a.le b (analytic_primitive v p l)).norm.pow 2).integrableOn_Icc
    (a:=-π) (b:=π) (μ:=volume)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul,← smul_eq_mul (2*π),← Complex.smul_re,← poisson h a b p l,
    ← show (∫ x in Ioo (-π) π, (weighted f u r (circleMap 0 r x)).re) =
      (∫ x in Ioo (-π) π, weighted f u r (circleMap 0 r x)).re from integral_re t]
  refine setIntegral_mono_on (Integrable.const_mul (k.mono_set Ioo_subset_Icc_self) _)
    t.re measurableSet_Ioo ?_
  intro x _
  have y := arc_point a.le b x
  have z : 0 ≤ 1-u^2*r^2 := by
    have m := mul_le_of_le_one_left a.le l
    rw [← mul_pow]
    nlinarith only [mul_nonneg p a.le,m.trans b.le]
  rw [weighted,Complex.smul_re,smul_eq_mul,primitive,norm_div,div_pow,
    ← mul_div_assoc,mul_comm _ (‖g _‖^2),mul_div_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left (d _ y) (div_nonneg z (sq_nonneg _))

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
