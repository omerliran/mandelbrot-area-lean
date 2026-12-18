module

public import MandelbrotArea.RadialSumAveraging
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
/-!
# Maximum principle and second moment for disk averages
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Stationary

open scoped Pointwise
variable {φ ψ : ℂ → ℝ} {t d : ℝ}

public lemma mean_scale (d : ℝ) :
    mean a t (fun z ↦ d * φ z) = d * mean a t φ := by
  rw [mean,integral_const_mul,mean,mul_left_comm]

public lemma mean_bound (h : Continuous φ) (p : 0 ≤ t)
    (u : ∀ z ∈ closedBall a t, φ z ≤ d) : mean a t φ ≤ d :=
  (mean_mono h continuous_const a p u).trans_eq (mean_const _ _ _)

public lemma le_mean (h : Continuous φ) (p : 0 ≤ t)
    (u : ∀ z ∈ closedBall a t, d ≤ φ z) : d ≤ mean a t φ :=
  (mean_const _ _ _).symm.trans_le (mean_mono continuous_const h a p u)

public theorem mean_maximum (h : Continuous φ) (p : 0 < t)
    (u : ∀ z, φ z ≤ 1) (e : mean a t φ = 1) :
    ∀ z ∈ closedBall a t, φ z = 1 := by
  have v : mean a t (fun z ↦ 1-φ z) = 0 := by
    rw [mean_sub continuous_const h,mean_const,e,sub_self]
  rw [disk_mean p] at v
  have g : Continuous (fun z ↦ 1-φ z) := continuous_const.sub h
  have b := (integral_eq_zero_iff_of_nonneg (f:=fun z ↦ 1-φ z)
    (fun z ↦ sub_nonneg.mpr (u z))
    (g.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall a t))).mp
      ((mul_eq_zero.mp v).resolve_left (by positivity))
  have l : closedBall a t ⊆ closure (_root_.interior (closedBall a t)) := by
    rw [interior_closedBall _ p.ne',closure_ball _ p.ne']
  have w := Measure.eqOn_of_ae_eq b g.continuousOn continuous_const.continuousOn l
  exact fun z o ↦ (sub_eq_zero.mp (w o)).symm

public theorem square_mean (h : Continuous φ) (p : 0 ≤ t) :
    (mean a t φ)^2 ≤ mean a t (fun w ↦ (φ w)^2) := by
  let b := mean a t φ
  have g := mean_mono (φ:=fun z ↦ 2*b*φ z - b^2) (ψ:=fun z ↦ (φ z)^2)
    (by fun_prop) (by fun_prop) a p (fun z _ ↦ by nlinarith [sq_nonneg (φ z-b)])
  rw [mean_sub (φ:=fun z ↦ 2*b*φ z) (ψ:=fun _ ↦ b^2) (by fun_prop) continuous_const,mean_const,mean_scale] at g
  unfold b at g
  linarith

end Stationary

end
end MandelbrotArea.Periods.RadialSum
