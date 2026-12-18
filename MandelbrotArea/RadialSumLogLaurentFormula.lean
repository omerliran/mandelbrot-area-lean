module

public import MandelbrotArea.RadialSumLogLaurentCubic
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
# The negative Laurent coefficients are differences of two finite models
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

open Gap

public theorem first_part (M : Motion (n+1)) (m : ℕ) :
    coeff M.repelling (n+1+m+1) = coeff (trace (n+1)) (m+1) := by
  rw [show n+1+m+1=m+1+(n+1) by omega,after_gap]
  apply coeff_congr
  filter_upwards [same M] with c h
  rw [regular,trace,h]

public theorem formula (m n : ℕ) :
    (m+1:ℂ)*Inverted.total m (n+1) =
      (m+1:ℂ)*(2:ℂ)^(m+1) * coeff (main m) (n+1+m+1) - coeff (dual (m+1)) (n+1) := by
  obtain ⟨M⟩ := has_motion (Nat.succ_pos n)
  have a := combined M (n+1+m+1)
  rw [first_part,main_fixed,Inverted.full_channel] at a
  have b := trace_coeff (m+1) (n+1)
  rw [Nat.cast_succ,Nat.cast_succ] at b
  apply mul_left_cancel₀ (Inverted.number n)
  linear_combination (m+1:ℂ)*a - b

public lemma dual_zero (m : ℕ) : dual m 0 = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [dual,Finset.sum_eq_zero (fun i _ ↦ show dual i.val 0 * part (m-i.val) 0 = 0 by
      rw [ih _ i.isLt,zero_mul]),sub_zero,← Reversion.zero (part m),part_coeff]
    cases m with
    | zero => simp
    | succ m =>
      have d : sequence 0 = fun _ ↦ 1 := rfl
      rw [d,const_coeff,mul_zero,zero_div]

@[expose] public def polynomial (m : ℕ) (z : ℂ) :=
  ∑ n ∈ Finset.range (m+2), coeff (main m) n * z^n

public lemma polynomial_analytic (m : ℕ) (z : ℂ) : AnalyticAt ℂ (polynomial m) z :=
  Finset.analyticAt_fun_sum _ (fun _ _ ↦ analyticAt_const.fun_mul (analyticAt_id.fun_pow _))

public lemma sum_identity (m : ℕ) (z : ℂ) (a : z ∈ zone)
    (h : HasSum (fun n ↦ coeff (main m) n * z^n) (main m z))
    (d : HasSum (fun n ↦ coeff (dual (m+1)) n * z^n) (dual (m+1) z)) :
    z^(m+1) * ((m+1:ℂ)*Inverted.whole m z + dual (m+1) z) =
      (m+1:ℂ)*(2:ℂ)^(m+1) * (main m z - polynomial m z) := by
  have t := ((Inverted.by_degree m a).mul_left (m+1:ℂ)).add d
  have l := (hasSum_nat_add_iff' 1).mpr t
  have q0 : Inverted.total m 0 = 0 := by simp [Inverted.total]
  simp only [Finset.sum_range_one,q0,zero_mul,mul_zero,zero_add,Reversion.zero,dual_zero,sub_zero] at l
  have q := ((hasSum_nat_add_iff' (m+2)).mpr h).mul_left ((m+1:ℂ)*(2:ℂ)^(m+1))
  refine (l.mul_left (z^(m+1))).unique (q.congr_fun fun n ↦ ?_)
  rw [show n+(m+2)=n+1+m+1 by omega,show z^(n+1+m+1)=z^(n+1)*z^(m+1) by
    rw [← pow_add]; congr 1]
  linear_combination z^(n+1)*z^(m+1)*formula m n

end Post.Laurent

end LogMean

end
end MandelbrotArea.Periods.RadialSum
