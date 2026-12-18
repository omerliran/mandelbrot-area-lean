module

public import MandelbrotArea.RadialSumCompareDiscount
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
# Bounds for every closed trace in the first and later channels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Compare

open Susceptibility Rotation Forward Transfer Deform Disk
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma trace_zero (h : 0 < n) (t : 0 < m) (v : 3*m < 2^n) :
    (Transfer.trace 0 n m:ℝ) = ∑ i ∈ Finset.range m,
      (stair m (n*(i+1))-stair m (n*(i+1)+1)) := by
  have a := trace_stair h t v
  rw [trace_one] at a
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_natCast] using a)

public lemma estimate_range (t : 0 < m) (e : n ≤ d) :
    0 ≤ stair m d - stair m (d+1) ∧ stair m d - stair m (d+1) ≤ stair m n :=
  ⟨sub_nonneg.mpr (stair_antitone t (Nat.le_succ _)),
   (sub_le_self _ (stair_nonneg _ _)).trans (stair_antitone t e)⟩

public lemma factor_le (h : 0 < n) (m : ℕ) :
    (m:ℝ)/n ≤ (m:ℝ) := div_le_self (by positivity) (by exact_mod_cast h)

public theorem leading (h : 0 < n) (t : 0 < m) (v : 3*m < 2^n) :
    scaledTrace n m 0 ≤ (m:ℝ)^2 * stair m n := by
  have y : (Transfer.trace 0 n m:ℝ) ≤ (m:ℝ)*stair m n := by
    rw [trace_zero h t v,←nsmul_eq_mul]
    simpa only [Finset.card_range] using (Finset.sum_le_card_nsmul (Finset.range m)
      (fun i ↦ stair m (n*(i+1))-stair m (n*(i+1)+1)) (stair m n)
      (fun i _ ↦ (estimate_range t (Nat.le_mul_of_pos_right n (Nat.succ_pos i))).2))
  rw [scaledTrace,pow_zero,mul_one,mul_div_right_comm]
  exact (mul_le_mul (factor_le h m) y (by positivity) (by positivity)).trans_eq (by ring)

public theorem first_error (t : 0 < q) (v : 3*(q+r) < 2^q) :
    |scaledTrace q (q+r) 0 - Band.main q r| ≤
      (↑(q+r):ℝ)^2 * stair (q+r) (q+q) := by
  let m := q+r
  have e : 0 < m := by unfold m;omega
  let f i := stair m (q*(i+1))-stair m (q*(i+1)+1)
  have b : (m:ℝ)/q * f 0 = Band.main q r := by
    unfold f m
    rw [zero_add,mul_one,mul_comm,← mul_div_assoc,mul_comm,main_step t]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast t.ne' : (q:ℝ) ≠ 0)
  have a : |(∑ i ∈ Finset.range m, f i)-f 0| ≤ (m:ℝ)*stair m (q+q) := by
    have u : (∑ i ∈ Finset.range m, if i=0 then f 0 else 0) = f 0 := by simp [e.ne']
    rw [←u,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have d (i : ℕ) (_ : i ∈ Finset.range m) :
        |f i - (if i=0 then f 0 else 0)| ≤ stair m (q+q) := by
      by_cases z : i=0
      · rw [ite_eq_left z,z,sub_self,abs_zero]
        exact stair_nonneg _ _
      have g := estimate_range e (show q+q ≤ q*(i+1) by rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _)
      unfold f
      rw [ite_eq_right z,sub_zero,abs_of_nonneg g.1]
      exact g.2
    simpa only [Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.range m) _ (stair m (q+q)) d
  rw [scaledTrace,pow_zero,mul_one,mul_div_right_comm,trace_zero t e v,← b,←mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (↑(q+r):ℝ)/q)]
  exact (mul_le_mul (factor_le t m) a (abs_nonneg _) (by positivity)).trans_eq (by unfold m;ring)

end TracePair.Compare

end
end MandelbrotArea.Periods.RadialSum
