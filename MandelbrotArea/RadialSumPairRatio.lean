module

public import MandelbrotArea.RadialSumPairEnvelope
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
# Polynomial quotients force geometric or polynomial behavior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair

open Susceptibility
open Lauricella (K)

namespace Means

open Bornology

open Polynomial
namespace Edge

public theorem bound {P : ℝ[X]} (b : P.natDegree ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      (|P.coeff m| * x-C)*x^m ≤ x * |P.eval x| ∧ x * |P.eval x| ≤ (|P.coeff m| * x+C)*x^m := by
  let C := ∑ i ∈ Finset.range m, |P.coeff i|
  refine ⟨C,Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _),fun x h ↦ ?_⟩
  have t : 0 ≤ x := zero_le_one.trans h
  have y : x * |P.eval x - P.coeff m*x^m| ≤ C*x^m := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le b),Finset.sum_range_succ,add_sub_cancel_right]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) t).trans ?_
    unfold C
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i u ↦ ?_
    rw [abs_mul,abs_pow,abs_of_nonneg t,mul_left_comm,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (Finset.mem_range.mp u)) (abs_nonneg _)
  have e := (mul_le_mul_of_nonneg_left
    (abs_abs_sub_abs_le_abs_sub (P.eval x) (P.coeff m*x^m)) t).trans y
  have y (z : ℝ) : x * |z| = |x*z| := by rw [abs_mul,abs_of_nonneg t]
  rw [abs_mul (P.coeff m),abs_pow,abs_of_nonneg t,y] at e
  have r := abs_le.mp e
  constructor <;> linarith only [r.1,r.2]

variable {v : ℕ → ℝ} {A B C D : ℝ}

public theorem forbids (h : Edge v) (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C)
    (t : A+B ≠ 0)
    (l : ∀ᶠ i : ℕ in atTop, (A*i-C)*v i ≤ (B*i+D)*v (i+1))
    (u : ∀ᶠ i : ℕ in atTop, (B*i-D)*v (i+1) ≤ (A*i+C)*v i) :
    False := by
  rcases lt_or_ge A B with e|e
  · have p : 0 < B := a.trans_lt e
    obtain ⟨r,m,n⟩ := exists_between ((div_lt_one p).mpr e)
    have w : 0 < r := (div_nonneg a b).trans_lt m
    have y : 0 < r*B-A := sub_pos.mpr ((div_lt_iff₀ p).mp m)
    apply h.no_geometric w n
    filter_upwards [u,tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((C+r*D)/(r*B-A))),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (D/B))] with i v1 v2 v3
    have z : 0 < B*i-D := by linarith [(div_lt_iff₀ p).mp v3]
    apply le_of_mul_le_mul_left _ z
    refine v1.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(div_lt_iff₀ y).mp v2]) (h.pos i).le
  have w : 0 < A := by by_contra! z; apply t; linarith
  obtain ⟨q,m⟩ := exists_nat_gt (2*(C+D)/A)
  apply h.no_polynomial q
  filter_upwards [l,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*C/A)),eventually_gt_atTop 0] with i y z r
  have g := (div_lt_iff₀ w).mp z
  have p : 0 < (i:ℝ) := by exact_mod_cast r
  have f : 0 < A*i-C := by linarith
  have b : (i:ℝ)*(B*i+D) ≤ (A*i-C)*(i+q) := by
    nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (i:ℝ)),
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ w).mp m).le p.le,
      mul_le_mul_of_nonneg_right g.le (Nat.cast_nonneg (α:=ℝ) q)]
  apply le_of_mul_le_mul_left _ f
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left y p.le).trans
    (by rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_of_nonneg_right b (h.pos _).le)

end Edge

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
