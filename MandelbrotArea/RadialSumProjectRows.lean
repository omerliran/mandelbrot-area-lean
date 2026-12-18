module

public import MandelbrotArea.RadialSumProjectExact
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
# An all-period identity using the reflected critical orbit alone
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Project

open Susceptibility
open Lauricella (K)

open scoped Classical

@[expose] public def row (n : ℕ) :=
  ∑ p ∈ (n+1).divisors, amount n p

@[expose] public def group (m : ℕ) :=
  ∑' t : ↑((fun y : ℕ × ℕ ↦ y.1*y.2) ⁻¹' {m}), contribution t.val.1 t.val.2

public lemma group_zero : group 0 = 0 := by
  unfold group
  rw [← tsum_zero (α:=ℝ) (β:=↑((fun y : ℕ × ℕ ↦ y.1*y.2) ⁻¹' {0}))]
  apply tsum_congr
  intro t
  have e : t.val.1 * t.val.2 = 0 := t.property
  rcases Nat.mul_eq_zero.mp e with e|e
  · rw [e,contribution,size,Finset.sum_eq_zero,mul_zero]
    intro u _
    have h := period_pos u.val
    rw [Collar.mem_block.mp u.property] at h
    exact (lt_irrefl _ h).elim
  rw [e,contribution,Nat.cast_zero,zero_mul]

public theorem row_eq (n : ℕ) : row n = group (n+1) := by
  let s := (fun y : ℕ × ℕ ↦ y.1*y.2) ⁻¹' {n+1}
  have t : group (n+1) = ∑ i ∈ (n+1).divisorsAntidiagonal, contribution i.1 i.2 := by
    rw [group,tsum_subtype s (fun i ↦ contribution i.1 i.2),tsum_eq_sum (s:=(n+1).divisorsAntidiagonal)]
    · apply Finset.sum_congr rfl
      intro i h
      exact Set.indicator_of_mem (s:=s) (Nat.mem_divisorsAntidiagonal.mp h).1 _
    intro i h
    exact Set.indicator_of_notMem (s:=s)
      (fun e ↦ h (Nat.mem_divisorsAntidiagonal.mpr ⟨e,Nat.succ_ne_zero _⟩)) _
  rw [t,Nat.sum_divisorsAntidiagonal contribution]
  exact Finset.sum_congr rfl fun _ h ↦ amount_eq (Nat.mem_divisors.mp h).1

public theorem total : HasSum row (volume.real attracting / π) := by
  have t : HasSum group (volume.real attracting / π) :=
    contribution_total.tsum_fiberwise (fun t : ℕ × ℕ ↦ t.1*t.2)
  have v := (hasSum_nat_add_iff' 1).mpr t
  rw [Finset.sum_range_one,group_zero,sub_zero] at v
  exact v.congr_fun row_eq

public theorem unweighted :
    HasSum (fun n : ℕ ↦ -2*(π:ℂ)*(row n:ℂ))
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e]
  convert (Complex.hasSum_ofReal.mpr total).mul_left (-2*(π:ℂ)) using 1
  push_cast
  field_simp

end TracePair.Project

end
end MandelbrotArea.Periods.RadialSum
