module

public import MandelbrotArea.RadialSumLogDiskPotential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A logarithmic formula for the second moment of a polynomial
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}

variable {ι : Type*} {I : Finset ι} {u : ι → ℂ}

/-- Multiplicities are retained, including at repeated roots. -/
public lemma circle_product (p : 0 < r) (I : Finset ι) (u : ι → ℂ) :
    Distortion.mean 0 r (fun z ↦ ∏ i ∈ I, (z-u i)) =
      ∏ i ∈ I, max r ‖u i‖ := by
  induction I using Finset.induction_on with
  | empty => simp [Distortion.mean_const _ _ _ one_ne_zero]
  | @insert i J l h =>
    have f (z : ℂ) : AnalyticAt ℂ (fun z ↦ z-u i) z := analyticAt_id.sub analyticAt_const
    have v : ∃ z : ℂ, z-u i ≠ 0 := ⟨1+u i,by simp⟩
    have g (z : ℂ) : AnalyticAt ℂ (fun z ↦ ∏ j ∈ J, (z-u j)) z :=
      J.analyticAt_fun_prod (f:=fun j z ↦ z-u j) (fun _ _ ↦ analyticAt_id.sub analyticAt_const)
    have w : ∃ z : ℂ, ∏ j ∈ J, (z-u j) ≠ 0 := by
      obtain ⟨a,e⟩ := Infinite.exists_notMem_finset (J.image u)
      exact ⟨a,Finset.prod_ne_zero_iff.mpr fun j t ↦ sub_ne_zero.mpr
        (fun d ↦ e (Finset.mem_image.mpr ⟨j,t,d.symm⟩))⟩
    simp only [Finset.prod_insert l]
    rw [Distortion.mean_mul p f v g w,Distortion.mean_linear p,dist_zero_left,h]

public lemma circular_log (p : 0 < s) (I : Finset ι) (u : ι → ℂ) :
    2*circleAverage (fun z ↦ Real.log ‖∏ i ∈ I, (z-u i)‖) 0 (√s) =
    ∑ i ∈ I, Real.log (max s (‖u i‖^2)) := by
  have a := Real.sqrt_pos.mpr p
  have j := congrArg Real.log (circle_product a I u)
  rw [Distortion.mean,Real.log_exp,
    Real.log_prod (fun i _ ↦ (a.trans_le (le_max_left _ _)).ne')] at j
  rw [j,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have U : max s (‖u i‖^2) = (max (√s) ‖u i‖)^2 := by
    rcases le_total (√s) ‖u i‖ with l|l
    · rw [max_eq_right l,max_eq_right]
      exact (Real.sq_sqrt p.le).symm.le.trans (pow_le_pow_left₀ a.le l 2)
    rw [max_eq_left l,Real.sq_sqrt p.le,max_eq_left]
    exact (pow_le_pow_left₀ (norm_nonneg _) l 2).trans_eq (Real.sq_sqrt p.le)
  rw [U,Real.log_pow]
  norm_num

/-- A parameter integral involving only values of the polynomial
computes its nonholomorphic second moment. -/
public theorem polynomial (I : Finset ι) (u : ι → ℂ) (b : ∀ i ∈ I, ‖u i‖ ≤ 2) :
    potential (fun z ↦ ∏ i ∈ I, (z-u i)) =
      I.card*offset+∑ i ∈ I, ‖u i‖^2 := by
  rw [potential]
  have h (i : ι) (_ : i ∈ I) := weight_integrable (sq_nonneg ‖u i‖)
  refine (intervalIntegral.integral_congr_ae (Eventually.of_forall fun t l ↦ ?_)).trans
    ((intervalIntegral.integral_finsetSum h).trans ?_)
  · rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 4)] at l
    exact circular_log l.1 _ _
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i l
  exact radial_log (sq_nonneg _) ((pow_le_pow_left₀ (norm_nonneg _) (b i l) 2).trans
    (by norm_num))

end
end MandelbrotArea.Periods.RadialSum.LogDisk
