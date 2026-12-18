module

public import MandelbrotArea.RadialSumPairComplete
public import MandelbrotArea.AttractDecay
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
# A nonzero first-order contribution from every large period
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

public theorem derivative_bound (h : c ∈ M) (n : ℕ) :
    ‖deriv (critical n) c‖ ≤ 5^n := by
  induction n with
  | zero => simp [critical]
  | succ n ih =>
    rw [param_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,pow_succ']
    have t := mul_le_mul (critical_bound h n) ih (norm_nonneg _) (by norm_num)
    nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 5 by norm_num) (n:=n)]

public theorem slope_size (h : c ∈ M) (n : ℕ) :
    ‖centerDerivative c n‖ ≤ 32^(n+1) := by
  have v : ‖dyn c n‖ ≤ 4^n := by
    simpa only [Nat.add_zero,show dyn c 0 = 1 by rfl,norm_one,mul_one] using
      Renorm.dyn_bound h 0 n
  have t := mul_le_mul v (derivative_bound h n) (norm_nonneg _) (by positivity)
  rw [← mul_pow] at t
  rw [centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,
    mul_assoc,pow_succ']
  exact mul_le_mul (by norm_num) (t.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))
    (by positivity) (by norm_num)

public theorem first_le (u : Node p) :
    ((2:ℝ)^(10*p))⁻¹ ≤ ‖column 1 u‖^2 := by
  let a := central u.val
  have v := index_spec a
  have h := slope_size (component_sub _ (center_mem a)) (index a)
  have b : index a + 1 = p := by
    have t := period_pos u.val
    rw [Collar.mem_block.mp u.property] at t
    rw [show index a = p-1 from mark_time u,Nat.sub_add_cancel t]
  rw [b] at h
  change _ ≤ ‖coefficient a 1‖^2
  rw [coefficient_one,norm_inv,inv_pow]
  apply inv_anti₀ (pow_pos (norm_pos_iff.mpr (centerDerivative_ne v.1 v.2)) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [← pow_mul,mul_comm p 2,pow_mul,pow_mul]
  norm_num

public theorem slope_lower (t : 3 ≤ p) :
    ((2:ℝ)^(10*p))⁻¹ ≤ contribution p 1 := by
  have h := count_lower t
  rw [Arithmetic.count_eq] at h
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.succ_pos _) h)
  rw [contribution,Nat.cast_one,one_mul]
  exact (first_le u).trans (Finset.single_le_sum (f:=fun i ↦ ‖column 1 i‖^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u))

end Means

end TracePair

end
end MandelbrotArea.Periods.RadialSum
