module

public import MandelbrotArea.RadialSumLogDiskCycle
public import MandelbrotArea.RadialSumMean
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite means and eventual exactness on each cycle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
/-- Mean through iterate N, with each iterate counted once. -/
@[expose] public def density (n : ℕ) (c : ℂ) :=
  (∑ i ∈ Finset.Icc 1 n, contrast i c)/(n:ℝ)

@[expose] public def ideal (p i : ℕ) : ℝ := if p ∣ i then p else 0

public lemma ideal_mean (t : 0 < p) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, ideal p i)/(n:ℝ) = share n p := by
  simp only [ideal,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,multiples n t,share]

public lemma comparison (a : c ∈ layer p) (u : 0 < n) :
    contrast n c ∈ Icc (0:ℝ) (ideal p n) := by
  obtain ⟨z,t⟩ := mem_test.mp a.1
  rw [ideal]
  split_ifs with d
  · obtain ⟨k,rfl⟩ := d
    rw [multiple a t (Nat.pos_of_mul_pos_left u)]
    have h := clip_range (‖mulAt c z p‖^k)
    exact ⟨mul_nonneg (Nat.cast_nonneg _) h.1,mul_le_of_le_one_right (Nat.cast_nonneg _) h.2⟩
  rw [off_layer u a d]
  exact ⟨le_rfl,le_rfl⟩

public lemma eventually_ideal (a : c ∈ layer p) :
    ∀ᶠ n in atTop, contrast n c = ideal p n := by
  obtain ⟨z,t⟩ := mem_test.mp a.1
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (mulAt_small t)
  have e := h.comp (Nat.tendsto_div_const_atTop t.pos.ne')
  filter_upwards [eventually_gt_atTop 0,e.eventually (gt_mem_nhds (Real.exp_pos (-1)))] with n u b
  change ‖mulAt c z p‖^(n/p) < Real.exp (-1) at b
  rw [ideal]
  split_ifs with y
  · obtain ⟨k,rfl⟩ := y
    rw [Nat.mul_div_cancel_left _ t.pos] at b
    rw [multiple a t (Nat.pos_of_mul_pos_left u),clip_inside b.le,mul_one]
  exact off_layer u a y

public theorem bounded (a : c ∈ layer p) (n : ℕ) :
    density n c ∈ Icc (0:ℝ) (share n p) := by
  obtain ⟨z,t⟩ := mem_test.mp a.1
  rw [density,← ideal_mean t.pos]
  have r (i) (l : i ∈ Finset.Icc 1 n) := comparison a (show 0 < i from (Finset.mem_Icc.mp l).1)
  exact ⟨div_nonneg (Finset.sum_nonneg (fun i l ↦ (r i l).1)) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i l ↦ (r i l).2)) (Nat.cast_nonneg _)⟩

end
end MandelbrotArea.Periods.RadialSum.LogDisk
