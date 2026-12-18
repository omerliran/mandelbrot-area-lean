module

public import MandelbrotArea.RadialSumDeformIndex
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
# Complete first traces and the critical-orbit polynomial at any fixed excess degree
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Deform

open Susceptibility
open Lauricella (K)
open Rotation

open Means (chartPower)

public lemma complete_one (t : 0 < q) (m : ℕ) :
    complete q 1 m =
      ∑ a ∈ Susceptibility.roots (q-1),
        coeff (fun z ↦ (inverseBranch a).g z ^ m) (q/duration a) := by
  rw [complete,decompose_centers t]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Means.centers_eq,Finset.sum_image Tip.inject_central.injOn,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Tip.length_eq,Collar.mem_block.mp U.property,mul_one]

public theorem complete_channel (t : 0 < q) (j : ℕ) :
    complete q 1 (j+1) = (j+1:ℂ) * Project.channel (q-1) j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [complete_one t,Project.channel,Nat.succ_eq_add_one,Nat.add_sub_cancel,all_tests,
    tests_supported (f:=fun x ↦ x^j) (fun _ _ ↦ analyticAt_id.fun_pow _),← mul_div_assoc,
    eq_div_iff (show (n+1:ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)]
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a h ↦ ?_
  rw [tested_root (f:=fun x ↦ x^j) a h (analyticAt_id.fun_pow _),mul_comm]
  exact (power_kernel h j).symm

public theorem complete_zero (h : j+1 < q) : complete q 1 (j+1) = 0 := by
  rw [complete_channel (by omega) j,Project.channel_early (by omega),mul_zero]

public lemma first_chart (m q : ℕ) :
    chartPower 1 q m = coeff (fun z ↦ extended Affine.first z ^ m) q := by
  rw [← Moving.term_trace,Moving.term_eq]
  change ∑ U ∈ (Collar.block 1).attach, coeff (fun z ↦ extended U.val z ^ m) q = _
  rw [Finset.sum_attach _ (fun U ↦ coeff (fun z ↦ extended U z ^ m) q),main_block,
    Finset.sum_singleton]

public lemma main_low (h : q < m) : chartPower 1 q m = 0 := by
  have e : (fun z ↦ extended Affine.first z ^ m) =ᶠ[𝓝 0]
      (fun z ↦ z^m * ((2-z)/4)^m) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z d
    rw [main_value Affine.first_period (mem_ball_zero_iff.mp d).le,mul_div_assoc,mul_pow]
  have v : AnalyticAt ℂ (fun z : ℂ ↦ ((2-z)/4)^m) 0 := by fun_prop
  rw [first_chart,coeff_congr e,coeff_shift v,ite_eq_right h.not_ge]

public lemma prime_complete (t : q.Prime) (m k : ℕ) :
    complete q k m = chartPower 1 (q*k) m + chartPower q k m := by
  rw [complete,Nat.Prime.divisors t,Finset.sum_pair t.ne_one.symm,Nat.div_one,
    Nat.mul_div_cancel_left _ t.pos]

public lemma prime_above (t : q.Prime) (h : q < j+1) :
    chartPower q 1 (j+1) = (j+1:ℂ) * Project.channel (q-1) j := by
  have e := complete_channel t.pos j
  rwa [prime_complete t,mul_one,main_low h,zero_add] at e

public theorem prime_polynomial (t : q.Prime) (h : 2*(m+1) ≤ q) :
    chartPower q 1 (q+m+1) = (↑(q+m)+1:ℂ) *
      ((↑((Offset.model m).eval ((q-1:ℕ):ℚ)):ℂ) / (-2:ℂ)^(q-1)) := by
  have u : 2*(m+1) ≤ q-1+1 := by omega
  rw [prime_above t (by omega),Offset.eventual u,Offset.normalized,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_neg,Rat.cast_ofNat,Project.input_eq,
    show q-1+(m+1)=q+m by omega,mul_div_cancel_left₀ _ (by norm_num)]

public lemma bulb (h : period U = 2) (m q : ℕ) :
    coeff (fun z ↦ extended U z ^ m) q =
      (-1:ℂ)^m * ((m.choose q:ℂ) * (-1/4:ℂ)^q) := by
  have e : (fun z ↦ extended U z ^ m) =ᶠ[𝓝 0]
      (fun z ↦ (-1:ℂ)^m * (1+(-1/4:ℂ)*z)^m) := by
    filter_upwards [Tip.two_at h] with z d
    rw [d,← mul_pow]
    congr 1
    ring
  rw [coeff_congr e,Reversion.scale (Tip.linear_at _ _),Tip.linear_coeff]

public lemma second_chart (m q : ℕ) :
    chartPower 2 q m = (-1:ℂ)^m * ((m.choose q:ℂ) * (-1/4:ℂ)^q) := by
  have a := LogMean.low_counts.2
  rw [Arithmetic.count_eq,Fintype.card_coe] at a
  rw [← Moving.term_trace,Moving.term_eq]
  change ∑ U ∈ (Collar.block 2).attach, coeff (fun z ↦ extended U.val z ^ m) q = _
  rw [Finset.sum_attach _ (fun U ↦ coeff (fun z ↦ extended U z ^ m) q)]
  rw [Finset.sum_congr (s₂:=Collar.block 2) (g:=fun _ ↦ (-1:ℂ)^m *
    ((m.choose q:ℂ) * (-1/4:ℂ)^q)) rfl (fun _ l ↦ bulb (Collar.mem_block.mp l) m q),
    Finset.sum_const,a,one_smul]

public lemma main_above (h : m ≤ 2*q) :
    chartPower 1 (2*q) m = (1/2:ℂ)^m * ((m.choose (2*q-m):ℂ)*(-1/2:ℂ)^(2*q-m)) := by
  have a := Tip.cardioid_power m (2*q-m)
  rwa [Nat.sub_add_cancel h,← first_chart] at a

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
