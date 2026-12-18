module

public import MandelbrotArea.RadialSumCuspBlocks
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
# Continuity of each divisor correction at the first contact
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Cusp

open Susceptibility Rotation Forward Transfer Deform Disk Endpoint
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s L : ℕ}

public lemma group_limit (t : q.Prime) (n k : ℕ) :
    Tendsto (fun x ↦ group q x n k) (𝓝[<] 1) (𝓝 (group q 1 n k)) :=
  tendsto_finsetSum _ fun _ _ ↦ endpoint_limit t _

public lemma drop_limit (t : q.Prime) (n k : ℕ) :
    Tendsto (fun x ↦ drop q x n k) (𝓝[<] 1) (𝓝 (drop q 1 n k)) :=
  (group_limit t n k).sub ((endpoint_limit t _).const_mul _)

public lemma contact_zero (t : q.Prime) : Tendsto (mode q 1) atTop (𝓝 0) := by
  have e : Tendsto (fun j : ℕ ↦ Real.sqrt j) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (e.const_div_atTop (factorBound q)) (Eventually.of_forall (mode_nonneg q 1)) ?_
  exact (eventually_gt_atTop 0).mono fun _ h ↦ contact_decay t h

public lemma group_zero (t : q.Prime) (e : 0 < n) :
    Tendsto (group q 1 n) atTop (𝓝 0) := by
  have h (i : Fin n) : Tendsto (fun k ↦ mode q 1 (n*k+i.val+1)) atTop (𝓝 0) := by
    have y : Tendsto (fun k ↦ n*k+i.val+1) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by
        have u := Nat.le_mul_of_pos_left k e
        rw [id_eq]
        omega) tendsto_id
    exact (contact_zero t).comp y
  unfold group
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (f:=fun i : Fin n ↦ fun k ↦ mode q 1 (n*k+i.val+1))
      (a:=fun _ ↦ 0) Finset.univ (fun i _ ↦ h i)

public theorem loss_limit (t : q.Prime) (e : 0 < n) :
    Tendsto (fun x ↦ loss q x n) (𝓝[<] 1) (𝓝 (loss q 1 n)) := by
  let G := fun x m ↦ ∑ i ∈ Finset.range m, drop q x n i
  have b : Tendsto (G 1) atTop (𝓝 (loss q 1 n)) :=
    (drop_sum t (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩) n).hasSum.tendsto_sum_nat
  have c (m : ℕ) : Tendsto (fun x ↦ G x m) (𝓝[<] 1) (𝓝 (G 1 m)) :=
    tendsto_finsetSum _ fun _ _ ↦ drop_limit t n _
  refine tendsto_order.mpr ⟨fun a l ↦ ?_,fun a l ↦ ?_⟩
  · obtain ⟨m,d⟩ := (b.eventually_const_lt l).exists
    filter_upwards [left,(c m).eventually_const_lt d] with x h j
    exact j.trans_le (loss_approx t ⟨h.1,h.2.le⟩ n m).1
  have u := b.add (group_zero t e)
  rw [add_zero] at u
  obtain ⟨m,d⟩ := (u.eventually_lt_const l).exists
  filter_upwards [left,((c m).add (group_limit t n m)).eventually_lt_const d] with x h j
  exact ((loss_approx t ⟨h.1,h.2.le⟩ n m).2).trans_lt j

public lemma sqrt_step (n : ℕ) :
    1 / Real.sqrt (↑(n+1):ℝ) ≤ 2*(Real.sqrt (↑(n+1):ℝ) - Real.sqrt (n:ℝ)) := by
  have p : 0 < Real.sqrt (↑(n+1):ℝ) := by positivity
  rw [div_le_iff₀ p]
  have a := Real.sq_sqrt (by positivity : 0 ≤ (↑(n+1):ℝ))
  have b := Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ))
  rw [Nat.cast_add_one] at *
  nlinarith [sq_nonneg (Real.sqrt (↑n+1:ℝ) - Real.sqrt (n:ℝ))]

public lemma group_bound (t : q.Prime) (h : x ∈ Ioo 0 1) (n : ℕ) :
    group q x n 0 ≤ 2 * factorBound q * Real.sqrt n := by
  let g := fun i : ℕ ↦ Real.sqrt i
  have y (i : ℕ) : mode q x (i+1) ≤ 2*factorBound q*(g (i+1)-g i) := by
    refine (decay t h (Nat.succ_pos _)).trans ?_
    have a := mul_le_mul_of_nonneg_left (sqrt_step i) (factor_pos t).le
    rw [←mul_div_assoc,mul_one] at a
    exact a.trans_eq (by unfold g;ring)
  rw [group,mul_zero]
  simp only [zero_add]
  refine (Finset.sum_le_sum (fun i _ ↦ y i.val)).trans ?_
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i ↦ g (i+1)-g i),Finset.sum_range_sub]
  simp [g]

public lemma loss_bound (t : q.Prime) (h : x ∈ Ioo 0 1) (n : ℕ) :
    loss q x n ≤ 2*factorBound q * Real.sqrt n := by
  have a := (loss_approx t ⟨h.1,h.2.le⟩ n 0).2
  rw [Finset.sum_range_zero,zero_add] at a
  exact a.trans (group_bound t h n)

end TracePair.Cusp

end
end MandelbrotArea.Periods.RadialSum
