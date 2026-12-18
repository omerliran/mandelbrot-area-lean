module

public import MandelbrotArea.RadialSumApery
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
/-!
# Exact unweighted sums over all nontrivial root angles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open Polynomial
variable {F : ℂ → ℝ} {A : ℝ}

@[expose] public def factor := (apery-fourth)/fourth
@[expose] public def base := ((apery-1)/2)/fourth

public lemma factor_lt_one : factor < 1 := by
  rw [factor,div_lt_iff₀ positive]
  linarith [discounted]

public lemma sum_turns (h : 0 < q) (F : ℂ → ℝ) :
    F 1 + ∑ w ∈ nontrivial q, F w = ∑ i ∈ Finset.range q, F (rotor q ^ i) := by
  have t : (1:ℂ) ∈ nthRootsFinset q 1 := (mem_nthRootsFinset h _).mpr (one_pow _)
  rw [nontrivial,Finset.add_sum_erase _ _ t]
  symm
  refine Finset.sum_bij (fun k _ ↦ rotor q ^ k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k _
    rw [mem_nthRootsFinset h,pow_right_comm,(primitive h).pow_eq_one,one_pow]
  · exact fun _ a _ b e ↦ (primitive h).pow_inj (Finset.mem_range.mp a) (Finset.mem_range.mp b) e
  · have : NeZero q := ⟨h.ne'⟩
    intro w e
    obtain ⟨k,r,v⟩ := (primitive h).eq_pow_of_pow_eq_one ((mem_nthRootsFinset h _).mp e)
    exact ⟨k,Finset.mem_range.mpr r,v⟩

public theorem weights : HasSum weight factor := by
  suffices r : HasSum (fun w : Turn ↦ weight w * 1) factor by simpa using r
  apply primitive_filter (F:=fun _ ↦ 1) (by simp)
  refine (third_value.sub fourth_value).congr_fun ?_
  intro q
  rcases q.eq_zero_or_pos with rfl|h
  · simp
  have t := sum_turns h (fun _ ↦ 1)
  rw [Finset.sum_const (s:=Finset.range q),Finset.card_range,nsmul_eq_mul,mul_one] at t
  have u : (∑ _w ∈ nontrivial q, (1:ℝ)) = q - 1 := by linarith
  rw [u]
  field_simp

@[expose] public def slope (w : ℂ) := ‖1-w‖^2/4

public lemma slope_eq (h : ‖w‖ = 1) : slope w = 1/2-w.re/2 := by
  rw [slope,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,h,one_mul,Complex.conj_re]
  ring

public lemma slope_sum (h : 1 < q) :
    (∑ w ∈ nontrivial q, slope w) = q/2 := by
  have p := zero_lt_one.trans h
  have t := sum_turns p slope
  rw [show slope 1 = 0 by simp [slope],zero_add] at t
  rw [t]
  simp_rw [fun k ↦ slope_eq (unit p k)]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      ← Finset.sum_div,← Complex.re_sum,rotor_sum h,Complex.zero_re]
  ring

public theorem slopes :
    HasSum (fun w : Turn ↦ weight w * slope w.val) base := by
  apply primitive_filter (fun w ↦ by unfold slope; positivity)
  refine ((third_value.sub (hasSum_ite_eq (1:ℕ) (1:ℝ))).div_const 2).congr_fun ?_
  intro q
  rcases q.eq_zero_or_pos with rfl|h
  · simp
  rcases eq_or_lt_of_le (show 1 ≤ q from h) with e|y
  · subst q
    have t := sum_turns one_pos slope
    rw [Finset.sum_range_one,pow_zero] at t
    simp only [Nat.cast_one,one_pow,div_one,ite_true]
    linarith
  rw [slope_sum y,ite_eq_right y.ne',sub_zero]
  field_simp

end Affine

end
end MandelbrotArea.Periods.RadialSum
