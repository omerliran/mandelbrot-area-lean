module

public import MandelbrotArea.RadialSumLogDiskParseval
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fourier coefficients of averaged parameter potentials
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}

/-- The monic polynomial in the parameter at the specified multiplier.
The sector response below uses its values alone. -/
@[expose] public def moving (p : ℕ) (w z : ℂ) :=
  ∏ U ∈ Collar.block p, (z-extended U w)

/-- Angular average at squared multiplier radius s, with the
constant contribution removed before summation over periods. -/
@[expose] public def change (F : ℂ → ℂ → ℂ) (s : ℝ) :=
  circleAverage (fun z ↦ potential (F (√s*z))) 0 1 - potential (F 0)

public lemma moment (p : ℕ) (e : ‖w‖ ≤ 1) :
    potential (moving p w) =
    (Collar.block p).card*offset+∑ U ∈ Collar.block p, ‖extended U w‖^2 :=
  polynomial _ (fun U ↦ extended U w) (fun U _ ↦ TracePair.Exterior.chart_bound U e)

public theorem level (p : ℕ) (s₀ : 0 ≤ s) (s₁ : s ≤ 1) :
    change (moving p) s =
    ∑ U ∈ Collar.block p, (normMean (extended U) s - ‖extended U 0‖^2) := by
  let h := fun U : ↑components ↦ fun z : ℂ ↦ ‖extended U (√s*z)‖^2
  let D := (Collar.block p).card*offset
  have a (U : ↑components) (_ : U ∈ Collar.block p) : CircleIntegrable (h U) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      ((((mean_integrable (analytic U) s₀ s₁).norm).pow 2).mono sphere_subset_closedBall)
  have b : CircleIntegrable (fun z ↦ ∑ U ∈ Collar.block p, h U z) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact continuousOn_finsetSum _ fun U _ ↦
      (((mean_integrable (analytic U) s₀ s₁).norm).pow 2).mono sphere_subset_closedBall
  have e : EqOn (fun z ↦ potential (moving p (√s*z)))
      (fun z ↦ D + ∑ U ∈ Collar.block p, h U z) (Metric.sphere 0 |(1:ℝ)|) :=
    fun z t ↦ moment p (inside s₀ s₁ (by simpa using (mem_sphere_zero_iff_norm.mp t).le))
  rw [change,Real.circleAverage_congr_sphere e,Real.circleAverage_fun_add
    (circleIntegrable_const _ _ _) b,Real.circleAverage_const,Real.circleAverage_fun_sum a,
    moment p (show ‖(0:ℂ)‖ ≤ 1 by simp),Finset.sum_sub_distrib]
  exact add_sub_add_left_eq_sub _ _ _

@[expose] public def row (p k : ℕ) :=
  ∑ U ∈ Collar.block p, ‖coefficient (central U) (k+1)‖^2

public lemma row_nonneg (p k : ℕ) : 0 ≤ row p k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

public theorem response (p : ℕ) (s₀ : 0 ≤ s) (s₁ : s ≤ 1) :
    HasSum (fun k ↦ row p k*s^(k+1)) (change (moving p) s) := by
  rw [level p s₀ s₁]
  have h := hasSum_sum (s:=Collar.block p) (fun U _ ↦ chart_series U s₀ s₁)
  exact h.congr_fun fun k ↦ by rw [row,Finset.sum_mul]

public theorem first_moment (p : ℕ) :
    HasSum (fun k ↦ (↑k+1)*row p k) (area p/π) := by
  have a : HasSum (fun k ↦ ∑ U ∈ Collar.block p, centerTerm (central U) k)
      (∑ U ∈ Collar.block p, volume.real U.val) :=
    hasSum_sum (f:=fun U ↦ centerTerm (central U)) (fun U _ ↦ Collar.area_sum U)
  have v := (hasSum_nat_add_iff' 1).mpr a
  rw [Finset.sum_range_one,Finset.sum_eq_zero (fun U _ ↦
    show centerTerm (central U) 0 = 0 by simp [centerTerm]),sub_zero,← Collar.area_block] at v
  refine (v.div_const π).congr_fun fun k ↦ ?_
  rw [Finset.sum_div,row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U _
  rw [centerTerm,Nat.cast_succ]
  field_simp

end
end MandelbrotArea.Periods.RadialSum.LogDisk
