module

public import MandelbrotArea.RadialSumLogRegular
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
# The exact logarithmic derivative trace at parameter zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

public lemma center_ne {a : ↑centers} (t : 1 < p) (h : a ∈ exactCenters p) : a.val ≠ 0 := by
  intro d
  have b := exactCenter_iff.mp h
  rw [d,duration,minimalPeriod_eq_one_iff_isFixedPt.mpr
    (show IsFixedPt (quad 0) 0 by simp [IsFixedPt,quad])] at b
  omega

public lemma polar_kernel {a : ↑centers} (u : a ∈ Susceptibility.roots n)
    (h : c ≠ a.val) :
    polar (n+1) (numerator (n+1) a.val) (c-a.val) =
      kernel n a (fun z ↦ (c-z)⁻¹) := by
  have d : AnalyticAt ℂ (fun z ↦ (c-z)⁻¹) a.val :=
    (analyticAt_const.fun_sub analyticAt_id).fun_inv (sub_ne_zero.mpr h)
  rw [polar_coeff (numerator_analytic _ _) (sub_ne_zero.mpr h)]
  have l := tested_root a u d
  simp only [tested,sub_add_eq_sub_sub] at l
  exact l

public theorem at_zero {a : ↑centers} (u : a ∈ Susceptibility.roots n) (b : a.val ≠ 0) :
    ContinuousAt (fun c ↦ kernel n a (fun z ↦ (c-z)⁻¹)) 0 := by
  have z := (polar_analytic (n+1) (numerator (n+1) a.val) (sub_ne_zero.mpr b.symm)).continuousAt
  apply (z.comp_of_eq (show ContinuousAt (fun c : ℂ ↦ c-a.val) 0 from
    continuousAt_id.sub continuousAt_const) rfl).congr
  filter_upwards [eventually_ne_nhds b.symm] with c h
  exact polar_kernel u h

public theorem sum_kernel (t : 1 < p) (v : p ∣ n+1) :
    ∑ a ∈ exactCenters p, kernel n a (fun z ↦ (0-z)⁻¹) =
      2*(count p:ℂ)*(2:ℂ)⁻¹^(n+1) := by
  have h := power_limit t ((n+1)/p)
  rw [Nat.mul_div_cancel' v] at h
  have b : Tendsto (fun c ↦ ∑ a ∈ exactCenters p, kernel n a (fun z ↦ (c-z)⁻¹))
      (𝓝[≠] (0:ℂ)) (𝓝 (∑ a ∈ exactCenters p, kernel n a (fun z ↦ (0-z)⁻¹))) := by
    refine tendsto_finsetSum _ fun a l ↦ ?_
    have r := root_iff.mpr (show duration a.val ∣ n+1 by rwa [exactCenter_iff.mp l])
    exact (at_zero r (center_ne t l)).continuousWithinAt
  exact tendsto_nhds_unique b (h.congr' ((eventually_allowed (by omega : 0 < p)).mono
    (fun _ a ↦ regular_kernel a v)))

/-- Negative logarithmic derivative of the inverse multiplier chart. -/
@[expose] public def logRate (U : ↑components) (w : ℂ) :=
  (0-extended U w)⁻¹ * deriv (extended U) w

public theorem log_sum (t : 1 < p) (v : 0 < k) :
    (p:ℂ) * ∑ U ∈ Collar.block p, coeff (logRate U) (k-1) =
      2*(count p:ℂ)*(2:ℂ)⁻¹^(p*k) := by
  have a : 0 < p := by omega
  have u := Nat.mul_pos a v
  have e : p ∣ p*k-1+1 := by rw [Nat.sub_add_cancel u]; exact dvd_mul_right _ _
  have h := sum_kernel t e
  rw [Nat.sub_add_cancel u,TracePair.Means.centers_eq,
    Finset.sum_image Tip.inject_central.injOn] at h
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl ?_).trans h
  intro U l
  rw [kernel,Tip.length_eq,Collar.mem_block.mp l,Nat.sub_add_cancel u,
    Nat.mul_div_cancel_left _ a]
  congr 1
  apply coeff_congr
  filter_upwards [Tip.near_center U,(Tip.near_center U).deriv] with w x y
  rw [logRate,x,y]

end LogMean

end
end MandelbrotArea.Periods.RadialSum
