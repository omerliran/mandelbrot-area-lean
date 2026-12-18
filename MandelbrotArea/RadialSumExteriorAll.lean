module

public import MandelbrotArea.RadialSumExteriorMoments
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
# A single Laurent expansion for all exact cycles outside the parameter disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Exterior

open Susceptibility
open Lauricella (K)

@[expose] public def sample (c w : ℂ) (j p : ℕ) :=
  slope p j w * c⁻¹^(j+1)

public lemma column_sum (c : ℂ) (l : ‖w‖ ≤ 1) (j : ℕ) :
    HasSum (sample c w j) (velocity j w * c⁻¹^(j+1)) := by
  rw [velocity,Finset.sum_mul]
  apply hasSum_sum_of_ne_finset_zero
  intro p e
  simp only [Finset.mem_range,not_lt,level] at e
  rw [sample,zero_slope p j l e,zero_mul]

public lemma row_sum (a : 2 < ‖c‖) (l : ‖w‖ ≤ 1) (p : ℕ) :
    HasSum (fun j ↦ sample c w j p) (block p c w) := by
  have y (U : ↑components) (_ : U ∈ Collar.block p) :=
    (geometric ((chart_bound U l).trans_lt a)).mul_right (deriv (extended U) w)
  refine (hasSum_sum y).congr_fun fun j ↦ ?_
  rw [sample,slope,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

public lemma finite_norm (c : ℂ) (l : ‖w‖ ≤ 1) (j : ℕ) :
    HasSum (fun p ↦ ‖sample c w j p‖)
      (∑ p ∈ Finset.range (level j), ‖sample c w j p‖) := by
  apply hasSum_sum_of_ne_finset_zero
  intro p e
  simp only [Finset.mem_range,not_lt,level] at e
  rw [sample,zero_slope p j l e,zero_mul,norm_zero]

public lemma shifted (n : ℕ) (h : 0 ≤ r) (v : r < 1) :
    Summable (fun j : ℕ ↦ ((j:ℝ)+1)^n * r^(j+1)) := by
  have t := (summable_pow_mul_geometric_of_norm_lt_one n (r:=r)
    (by rwa [Real.norm_of_nonneg h])).comp_injective (show Injective Nat.succ from fun _ _ ↦ Nat.succ.inj)
  simpa only [comp_def,Nat.cast_succ,Nat.succ_eq_add_one] using t

public theorem absolute (a : 2 < ‖c‖) (l : ‖w‖ ≤ 1) :
    Summable (uncurry (sample c w)) := by
  have d : 0 < ‖c‖ := by linarith
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
  refine ⟨fun j ↦ (finite_norm c l j).summable,
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) ?_
      ((shifted 2 (r:=2/‖c‖) (by positivity) ((div_lt_one d).mpr a)).mul_left 9)⟩
  intro j
  change (∑' p, ‖sample c w j p‖) ≤ _
  rw [(finite_norm c l j).tsum_eq]
  simp only [sample,norm_mul,norm_pow,norm_inv,← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (weight_bound j l) (by positivity)).trans_eq ?_
  rw [div_eq_mul_inv,mul_pow]
  ring

@[expose] public def total (c w : ℂ) :=
  ∑' p, resolvent p c w / p

public lemma full (a : 2 < ‖c‖) (l : ‖w‖ ≤ 1) :
    HasSum (fun p ↦ block p c w) (total c w) := by
  have e (p : ℕ) : block p c w = resolvent p c w / p := by
    rcases p with _|p
    · simp [block,empty]
    exact formula a (Nat.succ_pos p) l
  have s := (absolute a l).prod_symm.hasSum.prod_fiberwise (row_sum a l)
  unfold total
  simp_rw [← e]
  exact s.summable.hasSum

public theorem expansion (a : 2 < ‖c‖) (l : ‖w‖ ≤ 1) :
    HasSum (fun j ↦ velocity j w * c⁻¹^(j+1)) (total c w) := by
  have s := absolute a l
  have y := s.prod_symm.hasSum.prod_fiberwise (row_sum a l)
  have e : total c w = ∑' i, uncurry (sample c w) i :=
    ((full a l).unique y).trans (Equiv.tsum_eq (Equiv.prodComm _ _) _)
  rw [e]
  exact s.hasSum.prod_fiberwise (column_sum c l)

end TracePair.Exterior

end
end MandelbrotArea.Periods.RadialSum
