module

public import MandelbrotArea.RadialSumOffsetMajorant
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
# Laurent expansion of the rational row function at infinity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Offset

open Susceptibility
open LogMean.Post.Laurent (First Double)
open LogMean.Post
open Project (channel allPairs)

open Polynomial
open scoped Classical

public lemma outside (n : ℕ) (h : radius < ‖w‖) :
    (Project.minimal n).eval w ≠ 0 := by
  intro e
  have v := Multiset.mem_toFinset.mpr ((mem_roots (Project.monic n).ne_zero).mpr e)
  rw [Project.sites] at v
  change w ∈ (Project.pairs n).image Project.site at v
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp v
  exact (not_lt.mpr (site_bound t)) h

@[expose] public def state (n : ℕ) (w : ℂ) :=
  aeval Project.shift (Project.difference (Project.minimal n) w) (allPairs n)

public lemma state_eq (n : ℕ) (w : ℂ) (j : ℕ) :
    state n w (j+1) - w*state n w j = -((Project.minimal n).eval w * allPairs n j) := by
  have t := Project.difference_mul (Project.minimal n) w
  rw [mul_comm] at t
  have u := congrArg (fun P : ℂ[X] ↦ aeval Project.shift P (allPairs n) j) t
  simp only [_root_.map_mul,Module.End.mul_apply,_root_.map_sub,LinearMap.sub_apply,
    aeval_C,Module.algebraMap_end_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,aeval_X] at u
  rw [Project.recurrence,Pi.zero_apply,zero_sub] at u
  exact u

public lemma state_sum (n : ℕ) (h : radius < ‖w‖) :
    Summable (fun j ↦ state n w j * w⁻¹ ^ j) := by
  let P := Project.difference (Project.minimal n) w
  have d : radius*‖w⁻¹‖ < 1 := by
    rw [norm_inv,← div_eq_mul_inv]
    exact (div_lt_one (positive.trans h)).mpr h
  have v := summable_sum (s:=Finset.range (P.natDegree+1))
    (f:=fun i j ↦ P.coeff i * (allPairs n (j+i) * w⁻¹ ^ j))
    (fun i _ ↦ (sum_power n i d).mul_left _)
  refine v.congr fun j ↦ ?_
  change _ = aeval Project.shift P (allPairs n) j * _
  rw [← Project.eqn_eq,Project.eqn,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

public theorem expansion (n : ℕ) (h : radius < ‖w‖) :
    HasSum (fun j ↦ allPairs n j * w⁻¹ ^ (j+1)) (Project.fraction n w) := by
  have p := (state_sum n h).hasSum
  have t := p.sub ((hasSum_nat_add_iff' 1).mpr p)
  rw [Finset.sum_range_one,pow_zero,mul_one,sub_sub_cancel] at t
  have d := outside n h
  have v : w ≠ 0 := norm_pos_iff.mp (positive.trans h)
  rw [Project.fraction_eq,Project.numerator,Project.evaluate_eq]
  refine (t.div_const ((Project.minimal n).eval w)).congr_fun fun i ↦ ?_
  rw [sub_eq_iff_eq_add.mp (state_eq n w i),pow_succ]
  field_simp
  ring

end TracePair.Offset

end
end MandelbrotArea.Periods.RadialSum
