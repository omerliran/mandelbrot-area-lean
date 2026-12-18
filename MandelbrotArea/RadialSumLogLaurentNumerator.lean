module

public import MandelbrotArea.RadialSumLogLaurentBivariate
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
# Finitely many terms determine each Laurent numerator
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

namespace Post.Laurent

@[expose] public def initial (m : ℕ) : ℕ → ℂ
  | 0 => coeff (sequence 0) m
  | n+1 => coeff (sequence (n+1)) m - coeff (fun c ↦ 2*root c*sequence n c) m

public lemma cut (h : m+2 ≤ n) : initial m n = 0 := by
  cases n with
  | zero => omega
  | succ n => rw [initial,stable (by omega),sub_self]

public lemma step (m n : ℕ) :
    initial m (n+1) = coeff (sequence (n+1)) m -
      ∑ i ∈ Finset.range (m+1), 2*coeff root (m-i)*coeff (sequence n) i := by
  have h : (fun c ↦ 2*root c * sequence n c) =
      (fun c ↦ sequence n c * (2*root c)) := by funext c; rw [mul_comm]
  rw [initial,h,coeff_mul (sequence_analytic n) (analyticAt_const.fun_mul analytic_root)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Reversion.scale analytic_root,mul_comm]

@[expose] public def numerator (m : ℕ) (z : ℂ) :=
  ∑ i ∈ Finset.range (m+2), initial m i * z^i

public lemma numerator_analytic (m : ℕ) (z : ℂ) : AnalyticAt ℂ (numerator m) z :=
  Finset.analyticAt_fun_sum _ (fun _ _ ↦ analyticAt_const.fun_mul (analyticAt_id.fun_pow _))

public lemma numerator_coeff (m n : ℕ) : coeff (numerator m) n = initial m n := by
  unfold numerator
  rw [sum_coeff _ (fun i z ↦ initial m i*z^i)
    (fun _ _ ↦ analyticAt_const.fun_mul (analyticAt_id.fun_pow _))]
  have a (i : ℕ) : AnalyticAt ℂ (fun z : ℂ ↦ z^i) 0 := analyticAt_id.fun_pow _
  simp_rw [Reversion.scale (a _),Potential.monomial,mul_ite,mul_one,mul_zero]
  by_cases d : n < m+2
  · simp [d]
  simp [d,cut (not_lt.mp d)]

@[expose] public def part (m : ℕ) (z : ℂ) : ℂ :=
  (numerator m z + z * ∑ i : Fin m, 2*coeff root (m-i.val)*part i.val z)/(1-2*z)
termination_by m
decreasing_by exact i.isLt

public lemma part_analytic (m : ℕ) : AnalyticOnNhd ℂ (part m) zone := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro z a
    conv => arg 2; ext c; rw [part]
    exact ((numerator_analytic _ _).fun_add (analyticAt_id.fun_mul (Finset.analyticAt_fun_sum _
      fun i _ ↦ analyticAt_const.fun_mul (ih i.val i.isLt _ a)))).fun_div
      (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)) (Inverted.ne_two a)

public lemma part_identity (m : ℕ) (a : z ∈ zone) :
    part m z = numerator m z + z * ∑ i ∈ Finset.range (m+1),
      2*coeff root (m-i)*part i z := by
  have e := part.eq_1 m z
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2*coeff root (m-i)*part i z),
    eq_div_iff (Inverted.ne_two a)] at e
  rw [Finset.sum_range_succ,Nat.sub_self,Reversion.zero,root_zero]
  linear_combination e

public theorem part_coeff (m n : ℕ) :
    coeff (part m) n = coeff (sequence n) m := by
  induction n generalizing m with
  | zero =>
    rw [Reversion.zero,part_identity m inside_zero,zero_mul,add_zero,← Reversion.zero (numerator m),
      numerator_coeff,initial]
  | succ n ih =>
    let H (i : ℕ) (z : ℂ) := 2*coeff root (m-i)*part i z
    have a (i : ℕ) : AnalyticAt ℂ (H i) 0 :=
      analyticAt_const.fun_mul (part_analytic i _ inside_zero)
    have g := Finset.analyticAt_fun_sum (Finset.range (m+1)) (fun i _ ↦ a i)
    have v : AnalyticAt ℂ (fun z ↦ z * ∑ i ∈ Finset.range (m+1), H i z) 0 :=
      analyticAt_id.fun_mul g
    have t : part m =ᶠ[𝓝 0] fun z ↦ numerator m z + z * ∑ i ∈ Finset.range (m+1), H i z := by
      filter_upwards [zone_open.eventually_mem inside_zero] with z b
      exact part_identity m b
    rw [coeff_congr t,coeff_add (numerator_analytic _ _) v,numerator_coeff,step,
      Reversion.shift g,sum_coeff _ H (fun i _ ↦ a i)]
    have e (i : ℕ) : coeff (H i) n = 2*coeff root (m-i)*coeff (sequence n) i := by
      unfold H
      rw [Reversion.scale (part_analytic _ _ inside_zero),ih]
    simp only [e,sub_add_cancel]

public lemma part_series (m : ℕ) :
    PowerSeries.coeff m orbit = PowerSeries.mk (coeff (part m)) := by
  ext n
  rw [orbit,collect_eq,PowerSeries.coeff_mk,part_coeff]

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
