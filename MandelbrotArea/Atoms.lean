module

public import MandelbrotArea.Extension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Distribution of the area among roots of minus one

The period-q area is shared equally among the q complex roots of
z^q = -1. Repeated roots from different periods add their masses.
-/

open Filter Set Metric MeasureTheory Polynomial
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def share (q : ℕ) (w : ℂ) : ℝ :=
  if w^q = -1 then area q / q else 0

@[expose] public def atom (w : ℂ) : ℝ := ∑' q, share q w

public lemma share_nonneg (q : ℕ) (w : ℂ) : 0 ≤ share q w := by
  unfold share
  split
  · exact div_nonneg (area_nonneg q) (by positivity)
  · exact le_rfl

public lemma order_pos {w : ℂ} {q : ℕ} (h : w^q = -1) : 0 < q := by
  by_contra! e
  norm_num [Nat.eq_zero_of_le_zero e] at h

public lemma shares_summable (w : ℂ) : Summable (fun q ↦ share q w) := by
  refine area_sum.of_nonneg_of_le (fun q ↦ share_nonneg _ _) ?_
  intro q
  unfold share
  split
  · rename_i h
    exact div_le_self (area_nonneg q) (by exact_mod_cast order_pos h)
  · exact area_nonneg _

public theorem atom_pos {q : ℕ} {w : ℂ} (h : w^q = -1) : 0 < atom w := by
  have pos := order_pos h
  apply lt_of_lt_of_le _ ((shares_summable w).le_tsum q (fun i _ ↦ share_nonneg i w))
  rw [share,ite_eq_left h]
  exact div_pos (layer_pos pos) (by positivity)

private lemma card_roots {q : ℕ} (hq : 0 < q) : (nthRootsFinset q (-1:ℂ)).card = q := by
  have sep := separable_X_pow_sub_C (-1:ℂ) (n := q) (by exact_mod_cast hq.ne') (by norm_num)
  change ((X^q - C (-1:ℂ)).roots.toFinset).card = q
  rw [Multiset.toFinset_card_of_nodup (nodup_roots sep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]

private lemma share_support (q : ℕ) (w : ℂ) (hw : w ∉ nthRootsFinset q (-1:ℂ)) :
    share q w = 0 := by
  have ne : w^q ≠ -1 := fun h ↦ hw ((mem_nthRootsFinset (order_pos h) _).mpr h)
  simp [share,ne]

public lemma share_total (q : ℕ) : ∑' w, share q w = area q := by
  rcases q.eq_zero_or_pos with e | h
  · simp [e, share, area, layer_zero]
  rw [tsum_eq_sum (share_support q)]
  have e : ∀ w ∈ nthRootsFinset q (-1:ℂ), share q w = area q / q :=
    fun w hw ↦ by simp [share,(mem_nthRootsFinset h _).mp hw]
  rw [Finset.sum_congr rfl e,Finset.sum_const,card_roots h,nsmul_eq_mul]
  field_simp

public lemma share_summable : Summable (Function.uncurry share) := by
  apply (summable_prod_of_nonneg (fun z ↦ share_nonneg z.1 z.2)).mpr
  refine ⟨fun q ↦ summable_of_ne_finset_zero (s := nthRootsFinset q (-1:ℂ))
    (share_support q),?_⟩
  simp only [share_total]
  exact area_sum

/-- The sum of the radial masses is exactly the attracting area. -/
public theorem atom_total : ∑' w : ℂ, atom w = ∑' q, volume.real (layer q) := by
  unfold atom
  rw [share_summable.tsum_comm]
  simp only [share_total,area]

end
end MandelbrotArea.Periods
