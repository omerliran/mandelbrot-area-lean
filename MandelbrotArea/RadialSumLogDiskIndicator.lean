module

public import MandelbrotArea.RadialSumLogDiskMean
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise convergence with an exact tail discrepancy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
/-- At each attracting parameter the finite discrepancy from the
divisor weight is eventually a constant divided by N. -/
public theorem exact_tail (a : c ∈ layer p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, density n c = share n p - C/n := by
  obtain ⟨z,t⟩ := mem_test.mp a.1
  obtain ⟨N,e⟩ := eventually_atTop.1 (eventually_ideal a)
  let gap := fun i ↦ ideal p i - contrast i c
  let C := ∑ i ∈ Finset.Icc 1 N, gap i
  have y (n : ℕ) (l : N ≤ n) : (∑ i ∈ Finset.Icc 1 n, gap i) = C := by
    induction n, l using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      rw [Finset.sum_Icc_succ_top (by omega),ih,
        show gap (n+1) = 0 from sub_eq_zero.mpr (e _ (by omega)).symm,add_zero]
  refine ⟨C,Finset.sum_nonneg fun i b ↦ sub_nonneg.mpr
    (comparison a (show 0 < i from (Finset.mem_Icc.mp b).1)).2,?_⟩
  filter_upwards [eventually_ge_atTop N] with n h
  rw [← ideal_mean t.pos,← y n h,density]
  simp only [gap,Finset.sum_sub_distrib,sub_div,sub_sub_cancel]

public theorem layer_limit (a : c ∈ layer p) :
    Tendsto (fun n ↦ density n c) atTop (𝓝 1) := by
  obtain ⟨z,t⟩ := mem_test.mp a.1
  obtain ⟨C,_,h⟩ := exact_tail a
  have y : Tendsto (fun n : ℕ ↦ C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u := (share_limit t.pos).sub y
  rw [sub_zero] at u
  exact u.congr' (h.mono fun _ e ↦ e.symm)

public theorem vanishes (a : c ∉ attracting) (n : ℕ) : density n c = 0 := by
  rw [density,Finset.sum_eq_zero,zero_div]
  exact fun i e ↦ absent (show 0 < i from (Finset.mem_Icc.mp e).1)
    fun v ↦ a (mem_iUnion.mpr ⟨i,v⟩)

public theorem indicator (c : ℂ) :
    (∀ n, density n c ∈ Icc (0:ℝ) (attracting.indicator 1 c)) ∧
    Tendsto (fun n ↦ density n c) atTop (𝓝 (attracting.indicator 1 c)) := by
  by_cases h : c ∈ attracting
  · rw [Set.indicator_of_mem h,Pi.one_apply]
    rw [attracting,← union_layer] at h
    obtain ⟨p,a⟩ := mem_iUnion.mp h
    exact ⟨fun n ↦ ⟨(bounded a n).1,(bounded a n).2.trans (share_bounds n p).2⟩,layer_limit a⟩
  simp only [Set.indicator_of_notMem h,vanishes h]
  exact ⟨fun _ ↦ ⟨le_rfl,le_rfl⟩,tendsto_const_nhds⟩

end
end MandelbrotArea.Periods.RadialSum.LogDisk
