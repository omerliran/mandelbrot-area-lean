module

public import MandelbrotArea.RadialSumLogDiskCollect
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Log potentials of the trace polynomial and exact finite slopes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
public theorem collected (I : Finset ℕ) (s₀ : 0 ≤ s) (s₁ : s ≤ 1) :
    change (parameter I) s =
    ∑ U ∈ family I, (normMean (extended U) s - ‖extended U 0‖^2) := by
  let h := fun U : ↑components ↦ fun z : ℂ ↦ ‖extended U (√s*z)‖^2
  let D := (family I).card*offset
  have a (U : ↑components) (_ : U ∈ family I) : CircleIntegrable (h U) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      ((((mean_integrable (analytic U) s₀ s₁).norm).pow 2).mono sphere_subset_closedBall)
  have b : CircleIntegrable (fun z ↦ ∑ U ∈ family I, h U z) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact continuousOn_finsetSum _ fun U _ ↦
      (((mean_integrable (analytic U) s₀ s₁).norm).pow 2).mono sphere_subset_closedBall
  have e : EqOn (fun z ↦ potential (parameter I (√s*z)))
      (fun z ↦ D + ∑ U ∈ family I, h U z) (Metric.sphere 0 |(1:ℝ)|) :=
    fun z t ↦ parameter_moment I (inside s₀ s₁ (by simpa using (mem_sphere_zero_iff_norm.mp t).le))
  rw [change,Real.circleAverage_congr_sphere e,Real.circleAverage_fun_add
    (circleIntegrable_const _ _ _) b,Real.circleAverage_const,Real.circleAverage_fun_sum a,
    parameter_moment I (show ‖(0:ℂ)‖ ≤ 1 by simp),Finset.sum_sub_distrib]
  exact add_sub_add_left_eq_sub _ _ _

public theorem finite_change (I : Finset ℕ) (a : 0 ≤ s) (b : s ≤ 1) :
    change (parameter I) s = ∑ p ∈ I, change (moving p) s := by
  rw [collected I a b,family,Finset.sum_biUnion (disjoint I)]
  exact Finset.sum_congr rfl fun p _ ↦ (level p a b).symm

public theorem finite_slope (I : Finset ℕ) (a : 0 ≤ s) (b : s < 1) :
    slope (change (parameter I)) 1 s =
      ∑ p ∈ I, slope (change (moving p)) 1 s := by
  simp only [slope_def_field,finite_change I a b.le,finite_change I zero_le_one le_rfl]
  rw [← Finset.sum_sub_distrib,Finset.sum_div]

end
end MandelbrotArea.Periods.RadialSum.LogDisk
