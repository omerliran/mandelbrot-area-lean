module

public import MandelbrotArea.RadialSumLogVarianceRow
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
# All initial sums of the new projection fit inside the original variance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

namespace Variance

open scoped Classical

@[expose] public def support (N : ℕ) := (Finset.range N).biUnion row

public lemma support_period (h : U ∈ support n) : 2 < period U := by
  obtain ⟨m,_,e⟩ := Finset.mem_biUnion.mp h
  exact (row_iff.mp e).1

public lemma column_eq (F : Signal) (h : U ∈ support n) :
    ∑ i ∈ Finset.range ((n-1) / period U), ‖F U i‖^2 =
      ∑ m ∈ Finset.range n, if U ∈ row m then ‖read F m U‖^2 else 0 := by
  rw [← Finset.sum_filter]
  have a := period_pos U
  refine Finset.sum_bij (fun i _ ↦ period U * (i+1)) ?_ ?_ ?_ ?_
  · intro i u
    have b := (Nat.le_div_iff_mul_le a).mp (Finset.mem_range.mp u)
    have d := Nat.mul_pos a (Nat.succ_pos i)
    rw [mul_comm] at b
    simp only [Nat.succ_eq_add_one] at b d
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      row_iff.mpr ⟨support_period h,dvd_mul_right _ _,d⟩⟩
  · intro i _ j _ e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left a e)
  · intro m u
    obtain ⟨k,v⟩ := Finset.mem_filter.mp u
    obtain ⟨_,b,d⟩ := row_iff.mp v
    have r := Nat.div_pos (Nat.le_of_dvd d b) a
    have l := Finset.mem_range.mp k
    refine ⟨m/period U-1,Finset.mem_range.mpr ?_,?_⟩
    · have y : m/period U ≤ (n-1)/period U := Nat.div_le_div_right (by omega)
      omega
    rw [Nat.sub_add_cancel r,Nat.mul_div_cancel' b]
  intro i _
  rw [read,Nat.mul_div_cancel_left _ a,Nat.add_sub_cancel]

public lemma by_columns (F : Signal) (n : ℕ) :
    ∑ m ∈ Finset.range n, power F m =
      ∑ U ∈ support n, ∑ i ∈ Finset.range ((n-1)/period U), ‖F U i‖^2 := by
  have d := Finset.sum_congr (s₁:=support n) rfl (fun _ h ↦ column_eq F h)
  rw [d,Finset.sum_comm]
  refine Finset.sum_congr rfl fun m h ↦ ?_
  have b : row m ⊆ support n := fun _ u ↦ Finset.mem_biUnion.mpr ⟨m,h,u⟩
  rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr b]
  rfl

public theorem energy_bound (n : ℕ) :
    ∑ m ∈ Finset.range n, power image m ≤ ∑ m ∈ Finset.range n, power signal m := by
  rw [by_columns,by_columns]
  exact Finset.sum_le_sum fun U h ↦ transform_le
    (affine_admissible U (by have := support_period h; omega)) (signal U) _

public theorem residual_nonneg (w : ℕ → ℝ) (n : ℕ) :
    0 ≤ ∑ m ∈ Finset.range n, π * (Test.variation lens lensMean m - gain w m) := by
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  apply mul_nonneg Real.pi_pos.le
  simp_rw [← variance_eq]
  exact sub_nonneg.mpr ((Finset.sum_le_sum fun m _ ↦ gain_le w m).trans (energy_bound n))

public theorem residual_sum {w : ℕ → ℝ} (t : HasSum (gain w) x) :
    HasSum (fun m ↦ π * (Test.variation lens lensMean m - gain w m))
      ((∑' y, uncurry (Test.energy lens) y) - π * lensValue - π * x) := by
  have e := Test.variances lens_admissible lens_mean lens_total
  exact (e.sub (t.mul_left π)).congr_fun fun _ ↦ mul_sub _ _ _

public theorem extracted {w : ℕ → ℝ} (t : HasSum (gain w) x) :
    π * x ≤ ∑' m, π * Test.variation lens lensMean m := by
  have e := Test.variances lens_admissible lens_mean lens_total
  rw [e.tsum_eq]
  exact sub_nonneg.mp (ge_of_tendsto (residual_sum t).tendsto_sum_nat
    (.of_forall fun n ↦ residual_nonneg w n))

end Variance

end LogMean

end
end MandelbrotArea.Periods.RadialSum
