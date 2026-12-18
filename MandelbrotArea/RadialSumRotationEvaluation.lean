module

public import MandelbrotArea.RadialSumRotationDependence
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
# Closed evaluation of every inverse power moment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

@[expose] public def sequence (j n k : ℕ) :=
  (k+1:ℂ) * (4:ℂ)^(n*(k+1)) * combined j n (k+1)

public theorem sequence_degree (j n : ℕ) : Degree (2*j+1) (sequence j n) := by
  have a (p : ℕ) (e : p ∈ n.divisors) :=
    row_degree j (divisor_pos e) (Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp e).2)
        (Nat.dvd_of_mem_divisors e)) (divisor_pos e))
  have b (p : ℕ) (e : p ∈ n.divisors) :=
    ((a p e).mul (a p e).reflected).scale (unitary p (n/p))
  rw [show 2*j+1=1+(j+j) by omega]
  refine (Degree.linear.mul (Degree.sum _ b)).congr fun k ↦ ?_
  rw [sequence,combined,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p e ↦ ?_
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors e),map_mul,map_pow,map_ofNat,coupled,
    show (4:ℂ)=2*2 by norm_num,mul_pow]
  ring

@[expose] public def decay (n : ℕ) := ((4:ℂ)^n)⁻¹

public lemma decay_small (t : 0 < n) : ‖decay n‖ < 1 := by
  rw [decay,norm_inv,norm_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) t.ne')

public theorem combined_sum (j : ℕ) (t : 0 < n) :
    HasSum (fun k : ℕ ↦ (k:ℂ) * combined j n k)
      (decay n * evaluate (2*j+1) (sequence j n) (decay n)) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  refine ((finite_sum (sequence_degree j n) (decay_small t)).mul_left _).congr_fun fun k ↦ ?_
  rw [sequence,Nat.cast_succ,decay,pow_mul,pow_succ]
  have a : (4:ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  rw [mul_assoc,← mul_pow,one_div,mul_inv_cancel₀ a,one_pow,mul_one]

@[expose] public def result (j n : ℕ) :=
  boundary j n +
    ((weight n:ℂ) * scale j) * (decay n * evaluate (2*j+1) (sequence j n) (decay n))

public theorem result_eq (j n : ℕ) : group (inverseMoment j) n = result j n := by
  rcases Nat.eq_zero_or_pos n with rfl|t
  · have h (k : ℕ) : sequence j 0 k = 0 := by simp [sequence,combined]
    have y (m : ℕ) : evaluate m (fun _ ↦ 0) 1 = 0 := by
      cases m <;> simp [evaluate]
    simp [group,result,boundary,decay,funext h,y]
  have d := (combined_sum j t).mul_left ((weight n:ℂ) * scale j)
  rw [result,add_comm,← sub_eq_iff_eq_add]
  exact (group_sum j n).unique (d.congr_fun fun _ ↦ by rw [mul_assoc])

@[expose] public def inverseValue (j : ℕ) :=
  ∑ n ∈ Finset.range (cutoff j+1), result j n

public theorem inverse_evaluation (j : ℕ) :
    HasSum (group (inverseMoment j)) (inverseValue j) := by
  rw [inverseValue,Finset.sum_congr rfl (fun n _ ↦ (result_eq j n).symm)]
  exact finitely_many j

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
