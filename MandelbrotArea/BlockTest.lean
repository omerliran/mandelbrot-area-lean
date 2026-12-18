module

public import MandelbrotArea.CopyTowers
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A block test for the area problem

No bound is required on an individual level. The allowed average
area ratio in the block starting at N = 2^m is proportional to N(m+1).
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def block (m : ℕ) := Finset.Ico (2^m) (2^(m+1) : ℕ)

/-- An O(N² log N) bound on sums across dyadic blocks. -/
@[expose] public def BlockBound (b : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ m in atTop,
    (∑ j ∈ block m, b j) ≤ K*((m:ℝ)+1)*(2^m:ℝ)^2

public lemma block_card (m : ℕ) : (block m).card = 2^m := by
  rw [block,Nat.card_Ico,pow_succ]
  omega

private lemma group_summable {f : ℕ → ℝ} (pos : ∀ j, 0 ≤ f j) (sm : Summable f) :
    Summable (fun m ↦ ∑ j ∈ block m, f j) := by
  let F (m : ℕ) := ∑ j ∈ Finset.range (2^m), f j
  have e (m : ℕ) : ∑ j ∈ block m, f j = F (m+1) - F m :=
    Finset.sum_Ico_eq_sub f (pow_le_pow_right₀ (by decide) (Nat.le_succ _))
  apply summable_of_sum_range_le (c := ∑' i, f i) (fun _ ↦ Finset.sum_nonneg (fun j _ ↦ pos j))
  intro n
  simp_rw [e]
  rw [Finset.sum_range_sub]
  exact (sub_le_self _ (Finset.sum_nonneg (fun j _ ↦ pos j))).trans
    (sm.sum_le_tsum _ fun j _ ↦ pos j)

/-- A summable reciprocal is incompatible with moderate growth in blocks. -/
public theorem BlockBound.divergent {b : ℕ → ℝ} (h : BlockBound b) (pos : ∀ j, 0 < b j) :
    ¬ Summable (fun j ↦ 1/b j) := by
  intro sm
  obtain ⟨K,p,l⟩ := h
  have hsm := group_summable (fun j ↦ (one_div_pos.mpr (pos j)).le) sm
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_norm_bounded_eventually_nat (hsm.mul_left K) ?_
  filter_upwards [l] with m hm
  have ne : (block m).Nonempty := Finset.card_pos.mp (by rw [block_card]; positivity)
  have t := Finset.sq_sum_div_le_sum_sq_div (block m) (fun _ ↦ (1:ℝ)) (g := b)
    (fun i _ ↦ pos i)
  simp only [Finset.sum_const,block_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_one,one_pow] at t
  rw [Nat.cast_add,Nat.cast_one,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/(m+1))]
  apply le_trans _ (mul_le_mul_of_nonneg_left t p.le)
  have bpos : 0 < ∑ j ∈ block m, b j := Finset.sum_pos (fun i _ ↦ pos i) ne
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) bpos]
  linarith

namespace Neighborhoods.Tower

variable {W : Neighborhoods} {c : ℂ} (T : W.Tower c)

/-- Any majorant for the area ratios has summable reciprocals at almost
every point. This applies simultaneously to all towers and majorants. -/
public theorem reciprocal {b : ℕ → ℝ} (thin : W.Thin c)
    (le : ∀ j, volume.real (W.region (T.component j)) ≤
      b j * volume.real (T.component j).val) :
    (∀ j, 0 < b j) ∧ Summable (fun j ↦ 1 / b j) := by
  have p (j) : 0 < volume.real (W.region (T.component j)) :=
    ENNReal.toReal_pos (W.pos _) (W.finite _)
  have pb (j) : 0 < b j :=
    pos_of_mul_pos_left ((p j).trans_le (le j)) measureReal_nonneg
  refine ⟨pb,(thin T.component T.distinct T.hit).of_nonneg_of_le
    (fun j ↦ (one_div_pos.mpr (pb j)).le) ?_⟩
  intro j
  rw [div_le_div_iff₀ (pb j) (p j),one_mul,mul_comm]
  exact le j

public theorem excluded {b : ℕ → ℝ}
    (le : ∀ j, volume.real (W.region (T.component j)) ≤
      b j * volume.real (T.component j).val) (bound : BlockBound b) : ¬ W.Thin c := by
  intro thin
  obtain ⟨p,s⟩ := T.reciprocal thin le
  exact bound.divergent p s

end Neighborhoods.Tower
end
end MandelbrotArea.Periods
