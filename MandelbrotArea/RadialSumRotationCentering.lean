module

public import MandelbrotArea.RadialSumRotationPositive
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Centering the rotation variable preserves every nonconstant Laurent derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

open Real (circleAverage)

public theorem zero_mean (j : ℕ) (h : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    circleAverage (normPair j f) 0 1 = 0 := by
  let F := fun k ↦ mode j k (energy j f k)
  have y (a : ℂ) (t : ‖a‖ = 1) :
      HasSum (fun k ↦ F k a) (normPair j f a) := by
    refine (parseval _ h t).congr_fun fun k ↦ ?_
    rw [show F k a = energy j f k * a^j * conj (a^k) from rfl]
    ring
  have v : Summable (fun k ↦ ‖energy j f k‖) := by
    simpa [F,mode] using (y _ norm_one).summable.norm
  have c (k : ℕ) : Continuous (F k) := by unfold F mode; fun_prop
  have b (k : ℕ) (z : ℂ) (t : ‖z‖ = 1) : ‖F k z‖ ≤ ‖energy j f k‖ := by
    simp [F,mode,t]
  have w : ContinuousOn (normPair j f) (Metric.sphere 0 1) := by
    refine (continuousOn_tsum (f:=F) (s:=Metric.sphere (0:ℂ) 1)
      (fun i ↦ (c i).continuousOn) v (fun i z e ↦ b i z (mem_sphere_zero_iff_norm.mp e))).congr ?_
    exact fun z l ↦ (y z (mem_sphere_zero_iff_norm.mp l)).tsum_eq.symm
  refine (Moving.integrate_series v c w y b).unique (hasSum_zero.congr_fun fun k ↦ ?_)
  rw [show F k = mode j k (energy j f k) from rfl,Moving.average_mode]
  split
  next e => simp [energy,e]
  rfl

@[expose] public def baseline (p : ℕ) (F : ℂ → ℂ) := circleAverage (mean p F) 0 1

@[expose] public def centered (F : ℂ → ℂ) (n : ℕ) :=
  ∑ p ∈ n.divisors, coefficient p (n/p) * (kernel p (n/p) F - baseline p F)

public lemma centered_eq {F : ℂ → ℂ} (h : ∀ p, baseline p F = 0) : centered F = group F := by
  funext n
  simp [centered,group,contribution,h]

public lemma axis_base (p : ℕ) : baseline p Product.axis = 0 := by
  have y : mean p Product.axis =ᶠ[codiscreteWithin (Metric.sphere (0:ℂ) |(1:ℝ)|)]
      (fun _ ↦ 0) := by
    rw [abs_one]
    filter_upwards [self_mem_codiscreteWithin _,compl_singleton_mem_codiscreteWithin (1:ℂ)]
      with a h l
    rw [mean_axis p (mem_sphere_zero_iff_norm.mp h),ite_eq_right (show a ≠ 1 from l)]
  rw [baseline,Real.circleAverage_congr_codiscreteWithin y one_ne_zero,Real.circleAverage_const]

public lemma inverse_base (p j : ℕ) : baseline p (inverseMoment j) = 0 := by
  have y : EqOn (mean p (inverseMoment j))
      (fun a ↦ scale j • normPair (shift j p) (regular j p) a) (Metric.sphere (0:ℂ) |(1:ℝ)|) :=
    fun a h ↦ inverse_mean j p (a:=a) (by simpa using h)
  rw [baseline,Real.circleAverage_congr_sphere y,Real.circleAverage_fun_smul,
    zero_mean _ (regular_holomorphic _ _),smul_zero]

public lemma positive_base (p j : ℕ) : baseline p (·^j) = 0 := by
  have y : EqOn (mean p (·^j))
      (fun a ↦ (-scale j) • normPair 0 (straight p j) a) (Metric.sphere (0:ℂ) |(1:ℝ)|) :=
    fun a _ ↦ straight_mean p j a
  rw [baseline,Real.circleAverage_congr_sphere y,Real.circleAverage_fun_smul,
    zero_mean _ (straight_holomorphic _ _),smul_zero]

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
