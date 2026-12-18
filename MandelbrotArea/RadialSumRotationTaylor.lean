module

public import MandelbrotArea.RadialSumRotationGeometric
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
# Polynomial dependence of normalized Taylor coefficients on the exponent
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

public theorem powers (h : AnalyticAt ℂ f 0) (u : f 0 = 1) (j : ℕ) :
    Degree j (fun k ↦ coeff (fun z ↦ f z^k) j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _|j
    · rw [Degree]
      intro n
      simp [Reversion.zero,u]
    rw [Degree]
    have v (i : ℕ) (e : i ∈ Finset.range (j+1)) :=
      ((ih i (Finset.mem_range.mp e)).mono
        (Nat.le_of_lt_succ (Finset.mem_range.mp e))).scale (coeff f (j+1-i))
    refine (Degree.sum _ v).congr fun k ↦ ?_
    dsimp only [delta]
    simp only [pow_succ (f _),coeff_mul (h.fun_pow k) h]
    rw [Finset.sum_range_succ,Nat.sub_self,Reversion.zero,u,mul_one,add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

public theorem divided_powers (h : AnalyticAt ℂ f 0) (u : f 0 = 1) (j : ℕ) :
    Degree j (fun k ↦ (j+1:ℂ)*coeff (fun z ↦ f z^(k+1)) (j+1)/(k+1:ℂ)) := by
  have v (i : ℕ) (e : i ∈ Finset.range (j+1)) :=
    ((powers h u i).mono (Nat.le_of_lt_succ (Finset.mem_range.mp e))).scale
      (coeff (deriv f) (j-i))
  refine (Degree.sum _ v).congr fun k ↦ ?_
  have d : deriv (fun z ↦ f z^(k+1)) =ᶠ[𝓝 0]
      (fun z ↦ (k+1:ℂ)*(f z^k*deriv f z)) := by
    filter_upwards [h.eventually_analyticAt] with z e
    rw [(e.differentiableAt.hasDerivAt.fun_pow (k+1)).deriv,Nat.add_sub_cancel,Nat.cast_succ,mul_assoc]
  rw [← Reversion.diff,coeff_congr d,Reversion.scale ((h.fun_pow k).fun_mul h.deriv),
    mul_div_cancel_left₀ _ (by exact_mod_cast Nat.succ_ne_zero k),
    coeff_mul (h.fun_pow k) h.deriv]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

public theorem scaled_powers (h : AnalyticAt ℂ f 0) (u : f 0 = ((2:ℂ)^n)⁻¹) (j : ℕ) :
    Degree j (fun k ↦ (2:ℂ)^(n*(k+1)) * ((j+1:ℂ)*coeff (fun z ↦ f z^(k+1)) (j+1) /
      (↑(n*(k+1)):ℂ))) := by
  have d : AnalyticAt ℂ (fun z ↦ (2:ℂ)^n * f z) 0 := analyticAt_const.fun_mul h
  have v := divided_powers d (by rw [u,mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]) j
  refine (v.scale (n:ℂ)⁻¹).congr fun k ↦ ?_
  simp only [mul_pow (2^n) (f _),Reversion.scale (h.fun_pow (k+1)),Nat.cast_mul,Nat.cast_succ,
    pow_mul (2:ℂ),div_eq_mul_inv,mul_inv]
  ring

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
