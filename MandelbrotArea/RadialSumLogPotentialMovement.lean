module

public import MandelbrotArea.RadialSumLogPotentialDifference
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
# Effects of moving each center on its logarithmic potential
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

namespace Post.Potential

open Gap

@[expose] public def shift (z a c : ℂ) := Complex.log ((z-c)/(z-a))

@[expose] public def profile (z : ℂ) (U : ↑components) (t : ℂ) :=
  shift z (central U).val (deformed U t)

@[expose] public def original (z : ℂ) (U : ↑components) (w : ℂ) :=
  shift z (central U).val (extended U w)

public theorem shift_analytic (e : z ≠ a) : AnalyticAt ℂ (shift z a) a :=
  ((analyticAt_const.fun_sub analyticAt_id).fun_div analyticAt_const (sub_ne_zero.mpr e)).clog
    (slit (sub_ne_zero.mpr e))

public theorem profile_analytic (h : legal z) (t : 1 < period U) :
    AnalyticAt ℂ (profile z U) 0 :=
  (shift_analytic (h _)).comp_of_eq (deformed_analytic t) ((deformed_zero t).trans (central_value U))

public lemma profile_zero (h : legal z) (t : 1 < period U) : profile z U 0 = 0 := by
  rw [profile,shift,deformed_zero t,central_value,div_self (sub_ne_zero.mpr (h _)),
    Complex.log_one]

public lemma original_deriv (h : legal z) (U : ↑components) :
    deriv (original z U) =ᶠ[𝓝 0] fun w ↦ -pole z (extended U w)*deriv (extended U) w := by
  have a := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have u := sub_ne_zero.mpr (h (central U))
  have q : (z-extended U 0)/(z-(central U).val) ∈ Complex.slitPlane := by
    rw [central_value]; exact slit u
  have l := ((analyticAt_const.fun_sub a).fun_div analyticAt_const u).continuousAt.eventually
    (Complex.isOpen_slitPlane.eventually_mem q)
  filter_upwards [a.eventually_analyticAt,l] with w e b
  have d := ((e.differentiableAt.hasDerivAt.const_sub z).div_const (z-(central U).val)).clog b
  unfold original shift
  rw [d.deriv,pole,div_div_div_cancel_right₀ u]
  ring

@[expose] public def testAt (z : ℂ) (n : ℕ) (c : ℂ) := (pole 0 c)^(n+1) * pole z c

public theorem weighted (h : legal z) (t : 1 < period U) (e : period U*(k+1)=n+1) :
    coeff (profile z U) (k+1) = (-1:ℂ)^n * Test.entry (testAt z n) U k := by
  have a : (fun w ↦ profile z U (w*density U w)) =ᶠ[𝓝 0] original z U := by
    filter_upwards [substitution t] with w b
    rw [profile,b,original]
  have d := Reversion.invert (density_analytic U) (density_nonzero t) (profile_analytic h t) a k
  have j := analyticChart U (by simp : ‖(0:ℂ)‖ < 1)
  have p : z ≠ extended U 0 := by rw [central_value]; exact h _
  have v : AnalyticAt ℂ (Test.rate (testAt z n) U) 0 :=
    ((((pole_analytic (origin_ne t).symm).comp j).fun_pow _).fun_mul
      ((pole_analytic p).comp j)).fun_mul j.deriv
  have l : (fun w ↦ deriv (original z U) w * (density U w)⁻¹^(k+1)) =ᶠ[𝓝 0]
      (fun w ↦ (-1:ℂ)^n * Test.rate (testAt z n) U w) := by
    filter_upwards [original_deriv h U] with w b
    rw [b,density,← inv_pow,← pow_mul,e,Test.rate,testAt,show pole 0 (extended U w) = (0-extended U w)⁻¹ from rfl,zero_sub,inv_neg,
      neg_eq_neg_one_mul ((extended U w)⁻¹),mul_pow,pow_succ (-1:ℂ) n]
    have s : ((-1:ℂ)^n)^2 = 1 := by
      rw [← pow_mul,mul_comm n,pow_mul,neg_one_sq,one_pow]
    linear_combination (extended U w)⁻¹^(n+1) * pole z (extended U w) * deriv (extended U) w * s
  rw [coeff_congr l,Reversion.scale v] at d
  have r : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Test.entry,← mul_div_assoc,eq_div_iff r,mul_comm]
  exact d

@[expose] public def sumAt (z : ℂ) (n : ℕ) :=
  ∑ p ∈ n.divisors.erase 1, ∑ U ∈ Collar.block p, coeff (profile z U) (n/p)

public theorem trace_coeff (h : legal z) (n : ℕ) :
    coeff (divided z (Gap.combined n)) n = (n+1:ℂ)*sumAt z (n+1) := by
  rw [all_coeff h,sumAt,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p a ↦ ?_
  obtain ⟨y,b⟩ := Finset.mem_erase.mp a
  have d := Nat.dvd_of_mem_divisors b
  have t := divisor_pos b
  rw [TracePair.Means.centers_eq,Finset.sum_image Tip.inject_central.injOn,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U u ↦ ?_
  have l := Collar.mem_block.mp u
  have s := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) d) t
  have e : period U * ((n+1)/p-1+1) = n+1 := by
    rw [l,Nat.sub_add_cancel s,Nat.mul_div_cancel' d]
  have v := weighted h (by omega : 1 < period U) e
  rw [Nat.sub_add_cancel s] at v
  rw [v,show poleJet n (central U) (n+1) z = kernel n (central U) (testAt z n) from rfl,
    channel_eq d t u (testAt z n),Test.channel,l]
  ring

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
