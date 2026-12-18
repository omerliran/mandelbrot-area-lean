module

public import MandelbrotArea.RadialSumDeformGroup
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
# Inverse moments at a general complex argument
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

variable {v : ℂ}

@[expose] public def ratio (s : ℂ) (n : ℕ) := (s/4)^n

public lemma ratio_small (u : 0 < n) (h : ‖z‖ < 4) : ‖ratio z n‖ < 1 := by
  rw [ratio,norm_pow]
  refine pow_lt_one₀ (norm_nonneg _) ?_ u.ne'
  rw [norm_div,Complex.norm_ofNat]
  exact (div_lt_one (by norm_num : (0:ℝ)<4)).mpr h

public theorem combined_sum (j : ℕ) (u : 0 < n) (h : ‖z‖ < 4) :
    HasSum (fun k : ℕ ↦ z ^ (n*k) * k * combined j n k)
      (ratio z n * evaluate (2*j+1) (Rotation.sequence j n) (ratio z n)) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero]
  refine ((finite_sum (sequence_degree j n) (ratio_small u h)).mul_left _).congr_fun fun k ↦ ?_
  rw [Rotation.sequence,Nat.cast_succ,mul_left_comm (ratio z n),← pow_succ',ratio,← pow_mul,div_pow]
  have b : (4:ℂ)^(n*(k+1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

@[expose] public def result (j n : ℕ) (s : ℂ) :=
  if n = 0 then 0 else
    boundary j n s + ((Rotation.weight n:ℂ) * Rotation.scale j) *
      (ratio s n * evaluate (2*j+1) (Rotation.sequence j n) (ratio s n))

public theorem result_eq (j n : ℕ) (t : Inside a) (u : ‖v‖ = 1) :
    moment n (inverseMoment j) a v = result j n (argument a v) := by
  rcases Nat.eq_zero_or_pos n with rfl|b
  · simp [moment,result]
  have h : ‖argument a v‖ < 4 := (argument_inside t u).2.trans_lt (by norm_num)
  have d := (combined_sum j b h).mul_left ((Rotation.weight n:ℂ) * Rotation.scale j)
  rw [result,ite_eq_right b.ne',add_comm,← sub_eq_iff_eq_add]
  exact (group_sum j n t u).unique d

@[expose] public def inverseValue (j : ℕ) (s : ℂ) :=
  ∑ n ∈ Finset.range (cutoff j+1), result j n s

public theorem inverse_evaluation (j : ℕ) (t : Inside a) (u : ‖v‖ = 1) :
    HasSum (fun n ↦ moment n (inverseMoment j) a v) (inverseValue j (argument a v)) := by
  rw [inverseValue,Finset.sum_congr rfl (fun n _ ↦ (result_eq j n t u).symm)]
  exact hasSum_sum_of_ne_finset_zero fun _ e ↦
    inverse_support t u (Nat.lt_of_succ_le (Nat.not_lt.mp (mt Finset.mem_range.mpr e)))

public lemma evaluate_analytic (d : ℕ) (A : ℕ → ℂ) (h : z ≠ 1) :
    AnalyticAt ℂ (evaluate d A) z := by
  induction d generalizing A with
  | zero =>
    change AnalyticAt ℂ (fun x ↦ evaluate _ A x) z
    simp only [evaluate]
    exact analyticAt_const.fun_mul ((analyticAt_const.fun_sub analyticAt_id).fun_inv
      (sub_ne_zero.mpr (Ne.symm h)))
  | succ d ih =>
    change AnalyticAt ℂ (fun x ↦ evaluate _ A x) z
    simp only [evaluate]
    exact (analyticAt_const.fun_add (analyticAt_id.fun_mul (ih _))).fun_mul
      ((analyticAt_const.fun_sub analyticAt_id).fun_inv (sub_ne_zero.mpr (Ne.symm h)))

end TracePair.Deform

end
end MandelbrotArea.Periods.RadialSum
