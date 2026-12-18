module

public import MandelbrotArea.TreeArithmeticClasses
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing all centers below any fixed period preserves divergence
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

public lemma weight_summable (x : ↑centers) :
    Summable (fun i ↦ treeWeight i x.val) := by
  obtain ⟨r,h,t⟩ := kernel_decay x
  have u : Summable (fun i ↦ PowerSeries.coeff i (treeKernel x.val (duration x.val))) :=
    t.of_norm_bounded (fun i ↦ le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ h.le))
  apply (summable_nat_add_iff (duration x.val)).mp
  simpa only [treeWeight,Nat.add_sub_cancel] using u.mul_left
    (centerDerivative x.val (duration x.val - 1))⁻¹

public lemma conditional_weight (c a : ℂ) (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun i ↦ if P i ∧ a ∈ candidates i then treeWeight i a / (c-a) else 0) := by
  by_cases y : a ∈ centers
  · refine ((weight_summable ⟨a,y⟩).div_const (c-a)).norm.of_norm_bounded fun i ↦ ?_
    split
    · exact le_rfl
    · exact (norm_zero.le).trans (norm_nonneg _)
  have h (i : ℕ) : a ∉ candidates i := by
    intro t
    obtain ⟨j,_,k⟩ := candidate_iff.mp t
    exact y ⟨j,k⟩
  simp [h]

public lemma suppressed (c : ℂ) (S : Finset ℂ) (q m : ℕ) :
    Summable (fun i ↦ if i%q = m then
      ∑ a ∈ S ∩ candidates i, treeWeight i a / (c-a) else 0) := by
  apply (summable_sum (s:=S)
    (f:=fun a i ↦ if i%q = m ∧ a ∈ candidates i then treeWeight i a / (c-a) else 0)
    (fun a _ ↦ conditional_weight c a (fun i ↦ i%q=m))).congr
  intro i
  have d : S ∩ candidates i = S.filter (· ∈ candidates i) := by ext; simp
  rw [d,Finset.sum_filter]
  by_cases h : i%q=m <;> simp [h]

/-- One term per distinct center, with the full complex signs kept
before taking the norm of a row. -/
public theorem tree_robust {U V : Set ℂ} (s : InfiniteReturns c)
    (v : Level c q U V) (l : m < q) (S : Finset ℂ) :
    ¬ Summable (fun i ↦ if i%q = m then
      ∑ a ∈ candidates i \ S, treeWeight i a / (c-a) else 0) := by
  intro b
  apply every_class_diverges s v l
  apply (b.add (suppressed c S q m)).neg.congr_atTop
  filter_upwards [eventually_gt_atTop 0] with i k
  rcases i with _|i
  · omega
  rw [filteredMass,tree_cauchy (avoids s _)]
  split
  · rw [Finset.inter_comm S,show candidates (i+1) \ S =
        candidates (i+1) \ (candidates (i+1) ∩ S) by ext; simp,
      Finset.sum_sdiff_eq_sub Finset.inter_subset_left,sub_add_cancel]
  · simp

public theorem high_centers {U V : Set ℂ} (s : InfiniteReturns c)
    (v : Level c q U V) (l : m < q) (b : ℕ) :
    ¬ Summable (fun i ↦ if i%q = m then
      ∑ a ∈ (candidates i).filter (fun z ↦ b < duration z),
        treeWeight i a / (c-a) else 0) := by
  have d (i : ℕ) : (candidates i).filter (fun z ↦ b < duration z) =
      candidates i \ candidates b := by
    ext a
    rw [Finset.mem_filter,Finset.mem_sdiff]
    by_cases u : a ∈ candidates i
    · obtain ⟨j,_,t⟩ := candidate_iff.mp u
      let x : ↑centers := ⟨a,j,t⟩
      have r : duration a = index x+1 := cycle x
      have h : a ∈ candidates b ↔ duration a ≤ b := by
        rw [candidate_iff]
        constructor
        · rintro ⟨k,y,z⟩
          exact (Nat.le_of_dvd (Nat.succ_pos _) (isPeriodicPt_iff_minimalPeriod_dvd.mp
            (show IsPeriodicPt (quad a) (k+1) 0 from (zero_start a k).trans z))).trans y
        intro y
        exact ⟨index x,by omega,(index_spec x).1⟩
      simp [h]
    simp [u]
  simp_rw [d]
  exact tree_robust s v l _

end
end MandelbrotArea.Periods.Susceptibility
