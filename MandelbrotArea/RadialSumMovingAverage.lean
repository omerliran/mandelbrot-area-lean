module

public import MandelbrotArea.RadialSumMovingImplicit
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
import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Exact circle integration of Green modes, including the outer circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Moving

open Susceptibility
open Lauricella (K)

open scoped Classical
open Real (circleAverage)

public theorem integrate_series {ι : Type*} {F : ι → ℂ → ℂ} {u : ι → ℝ}
    (h : Summable u) (c : ∀ i, Continuous (F i))
    (g : ContinuousOn f (Metric.sphere 0 1))
    (e : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i ↦ F i z) (f z))
    (b : ∀ i z, ‖z‖ = 1 → ‖F i z‖ ≤ u i) :
    HasSum (fun i ↦ circleAverage (F i) 0 1) (circleAverage f 0 1) := by
  have y := (tendstoUniformlyOn_tsum (f:=F) h (s:=Metric.sphere (0:ℂ) 1)
    (fun i z l ↦ b i z (mem_sphere_zero_iff_norm.mp l))).congr_right
      (g:=f) (fun z l ↦ (e z (mem_sphere_zero_iff_norm.mp l)).tsum_eq)
  change Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, circleAverage (F i) 0 1) atTop
    (𝓝 (circleAverage f 0 1))
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp y (ε/2) (half_pos p)] with s v
  have a := continuous_finsetSum s (f:=F) (fun i _ ↦ c i)
  have A := a.continuousOn (s:=Metric.sphere 0 1)
  rw [dist_comm,dist_eq_norm,← Real.circleAverage_fun_sum
    (fun i _ ↦ (c i).continuousOn.circleIntegrable zero_le_one),
    ← Real.circleAverage_fun_sub (g.circleIntegrable zero_le_one)
      (A.circleIntegrable zero_le_one)]
  refine lt_of_le_of_lt (Real.norm_circleAverage_le_circleAverage_norm.trans
    (Real.circleAverage_mono_on_of_le_circle ?_ ?_)) (half_lt_self p)
  · exact (g.sub A).norm.circleIntegrable zero_le_one
  intro z l
  rw [abs_one] at l
  simpa only [dist_eq_norm] using (v z l).le

public lemma average_exp (c : ℂ) (n : ℕ) :
    circleAverage (fun z ↦ c * z^n) 0 1 = if n = 0 then c else 0 := by
  have a : Differentiable ℂ (fun z : ℂ ↦ c * z^n) := by fun_prop
  rw [a.diffContOnCl.circleAverage]
  by_cases e : n = 0
  · simp [e]
  simp [e,zero_pow]

public theorem average_mode (i j : ℕ) (c : ℂ) :
    circleAverage (mode i j c) 0 1 = if i = j then c else 0 := by
  rcases le_or_gt j i with h|h
  · have d := average_exp c (i-j)
    simp only [Nat.sub_eq_zero_iff_le,show i ≤ j ↔ i = j by omega] at d
    refine (Real.circleAverage_congr_sphere ?_).trans d
    intro z l
    have a : ‖z‖ = 1 := by simpa using l
    have t : z ≠ 0 := by rintro rfl; simp at a
    rw [mode,map_pow,← Complex.inv_eq_conj a,inv_pow,mul_assoc,
      ← pow_sub₀ _ t h]
  rw [ite_eq_right h.ne]
  have d := average_exp c (j-i)
  rw [ite_eq_right (by omega : j-i ≠ 0)] at d
  refine (Real.circleAverage_congr_sphere ?_).trans
    (Real.circleAverage_zero_one_congr_inv.trans d)
  intro z l
  have a : ‖z‖ = 1 := by simpa using l
  have t : z ≠ 0 := by rintro rfl; simp at a
  change mode i j c z = c * z⁻¹ ^ (j-i)
  rw [mode,map_pow,← Complex.inv_eq_conj a,inv_pow,mul_assoc,
    inv_pow,pow_sub₀ _ t h.le,mul_inv_rev,inv_inv]

public theorem flux_cont (U : ↑components) :
    ContinuousOn (flux (extended U)) (Metric.sphere 0 1) := by
  intro z h
  have a := at_circle U (mem_sphere_zero_iff_norm.mp h).le
  exact (((continuousAt_const.mul continuousAt_id).mul a.deriv.continuousAt).mul
    (Complex.continuous_conj.continuousAt.comp a.continuousAt)).continuousWithinAt

public theorem flux_mean (U : ↑components) :
    circleAverage (flux (extended U)) 0 1 = (volume.real U.val : ℂ) := by
  have v := Collar.spec U
  have b := lt_add_of_pos_right (1:ℝ) v.pos
  let F := fun i : ℕ × ℕ ↦ mode i.1 i.2 (pair (extended U) i)
  have y := pair_weight v.analytic (s:=1) zero_le_one b
  simp only [one_pow,mul_one] at y
  have c : ∀ i, Continuous (F i) := by intro i; unfold F mode; fun_prop
  have e := integrate_series y c (flux_cont U)
    (fun z l ↦ pair_modes v.analytic (l.trans_lt b)) (fun i z l ↦ by
      simp [F,mode,l])
  simp only [F,average_mode] at e
  exact e.unique (diagonal_total U)

end TracePair.Moving

end
end MandelbrotArea.Periods.RadialSum
