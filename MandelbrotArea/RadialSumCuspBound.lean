module

public import MandelbrotArea.RadialSumCuspSlope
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
# Poisson envelope for individual modes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

@[expose] public def smooth (y : ℝ) (z : ℂ) := (1+y*(1-z.re))⁻¹

public lemma smooth_cont (h : 0 ≤ y) :
    ContinuousOn (smooth y) (Metric.sphere 0 1) := by
  intro z e
  have d := mul_nonneg h (angle (show ‖z‖=1 by simpa using e))
  have a : 0 < 1+y*(1-z.re) := by positivity
  unfold smooth
  fun_prop (disch:=exact a.ne')

public lemma geom (h : x ∈ Ico 0 1) :
    circleAverage (fun z : ℂ ↦ ‖(1-(x:ℂ)*z)⁻¹‖^2) 0 1 = (1-x^2)⁻¹ := by
  have e (z : ℂ) (a : ‖z‖=1) :
      HasSum (fun i : ℕ ↦ (x:ℂ)^i*z^i) (1-(x:ℂ)*z)⁻¹ := by
    have w : ‖(x:ℂ)*z‖ < 1 := by
      rw [norm_mul,a,mul_one,Complex.norm_real,Real.norm_of_nonneg h.1];exact h.2
    exact (hasSum_geometric_of_norm_lt_one w).congr_fun fun _ ↦ (mul_pow _ _ _).symm
  have a := Rotation.cross (f:=fun z ↦ (1-(x:ℂ)*z)⁻¹) (g:=fun z ↦ (1-(x:ℂ)*z)⁻¹)
    (A:=fun i ↦ (x:ℂ)^i) (B:=fun i ↦ (x:ℂ)^i) e e
  have b := Complex.hasSum_ofReal.mpr (hasSum_geometric_of_lt_one (sq_nonneg x)
    (pow_lt_one₀ h.1 h.2 (by decide)))
  have u := (a.unique (b.congr_fun (fun k ↦ by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg h.1,pow_right_comm])))
  have d : ContinuousOn (fun z : ℂ ↦ (1-(x:ℂ)*z)⁻¹) (Metric.sphere 0 1) := by
    intro z l
    have w : ‖(x:ℂ)*z‖ < 1 := by
      rw [norm_mul,show ‖z‖=1 by simpa using l,mul_one,Complex.norm_real,
        Real.norm_of_nonneg h.1];exact h.2
    have i : 1-(x:ℂ)*z ≠ 0 := sub_ne_zero.mpr (by
      intro i;rw [←i,norm_one] at w;exact w.false)
    fun_prop (disch:=exact i)
  have r := congrArg Complex.reCLM u
  rw [←Complex.reCLM.circleAverage_comp_comm
    (ContinuousOn.circleIntegrable (f:=fun z ↦ (1-(x:ℂ)*z)⁻¹ * conj (1-(x:ℂ)*z)⁻¹)
    zero_le_one (d.mul d.star))] at r
  simpa only [comp_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.reCLM_apply,Complex.ofReal_re] using r

public lemma normalize_smooth (e : ‖z‖=1) (v : ℝ) (b : 0 < v)
    (d : v^2=1+2*y) :
    smooth y z = (4/(v+1)^2) * ‖(1-((↑((v-1)/(v+1)):ℂ))*z)⁻¹‖^2 := by
  rw [smooth,norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,e,one_pow,mul_one,
    one_mul,Complex.conj_re,Complex.re_ofReal_mul]
  have a : 1+((v-1)/(v+1))*((v-1)/(v+1))-2*((v-1)/(v+1)*z.re) =
      4/(v+1)^2 * (1+y*(1-z.re)) := by
    field_simp
    linear_combination 2*(1-z.re)*d
  rw [a,mul_inv,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

public theorem smooth_average (h : 0 ≤ y) :
    circleAverage (smooth y) 0 1 = (Real.sqrt (1+2*y))⁻¹ := by
  let v := Real.sqrt (1+2*y)
  have d : v^2=1+2*y := Real.sq_sqrt (by positivity)
  have b : 0 < v := Real.sqrt_pos_of_pos (by positivity)
  have e : (v-1)/(v+1) ∈ Ico (0:ℝ) 1 := by
    refine ⟨div_nonneg (by nlinarith) (by positivity),(div_lt_one (by positivity)).mpr ?_⟩
    linarith
  have c := Real.circleAverage_congr_sphere (c:=0) (R:=1)
    (f₁:=smooth y) (f₂:=fun z ↦ (4/(v+1)^2) * ‖(1-((↑((v-1)/(v+1)):ℂ))*z)⁻¹‖^2)
    (fun z a ↦ normalize_smooth (by simpa using a) v b d)
  simp only [←smul_eq_mul,Real.circleAverage_fun_smul] at c
  simp only [smul_eq_mul] at c
  rw [c,geom e]
  change 4/(v+1)^2*(1-((v-1)/(v+1))^2)⁻¹ = v⁻¹
  have k : 0 < 1-((v-1)/(v+1))^2 := sub_pos.mpr (pow_lt_one₀ e.1 e.2 (by decide))
  field_simp
  ring_nf
  exact mul_inv_cancel₀ b.ne'

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
