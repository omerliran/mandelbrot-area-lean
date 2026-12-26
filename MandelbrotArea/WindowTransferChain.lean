module

public import MandelbrotArea.WindowTransferBasic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Connected sets covered by finitely many pseudohyperbolic disks

Compare distances to the unit circle within each disk. A connected image from zero
to a point near the boundary must attain a geometric sequence of such distances,
each requiring its own disk.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

private theorem sep_swap (z y : ℂ) : sep z y = sep y z := by
  have d : ‖(1 : ℂ) - conj y * z‖ = ‖1 - conj z * y‖ := by
    rw [← Complex.norm_conj (1 - conj y * z), map_sub, map_one, map_mul,
      Complex.conj_conj, mul_comm]
  rw [sep, sep, norm_div, norm_div, d, norm_sub_rev z y]

/-- Within a pseudohyperbolic disk the Euclidean distances to the unit circle
are comparable, by the triangle inequality on the denominator. -/
private theorem side_gap {z y : ℂ} {L : ℝ} (hz : z ∈ disk) (hy : y ∈ disk)
    (lt : L < 1) (i : sep z y < L) : (1-L)/2 * (1-‖z‖) < 1-‖y‖ := by
  simp only [disk, mem_ball, dist_zero_right] at hz hy
  have lo : 1 - ‖z‖ ≤ ‖1 - conj y * z‖ := by
    have g := norm_sub_norm_le (1 : ℂ) (conj y * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at g
    exact (sub_le_sub_left (mul_le_of_le_one_left (norm_nonneg z) hy.le) 1).trans g
  have e : ‖1 - conj y * y‖ = 1 - ‖y‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hy.le))]
  have hi : ‖1 - conj y * z‖ ≤ 1 - ‖y‖ ^ 2 + ‖z-y‖ := by
    rw [show (1 : ℂ) - conj y * z = (1 - conj y * y) - conj y * (z-y) by
      rw [mul_sub, sub_sub_sub_cancel_right]]
    refine (norm_sub_le _ _).trans ?_
    rw [e, norm_mul, Complex.norm_conj]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) hy.le) _
  rw [sep, norm_div, div_lt_iff₀ ((sub_pos.mpr hz).trans_le lo)] at i
  linarith only [hi, i, mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr lt.le),
    sq_nonneg (1-‖y‖)]

/-- A sequence of geometrically decreasing distances needs distinct witnesses. -/
private theorem distinct_labels {K : ℕ} {E : Finset ℂ} {r : ℝ} (p : 0 < r) (u : r < 1)
    (labels : ∀ i : Fin (K+1), ∃ y : E, r * (r*r)^i.val < 1 - ‖(y : ℂ)‖ ∧
      r * (1 - ‖(y : ℂ)‖) < (r*r)^i.val) : K < E.card := by
  choose Y hY using labels
  have diff : ∀ i j : Fin (K+1), i < j → Y i ≠ Y j := by
    intro i j ij eq
    have h := (hY i).1
    rw [eq] at h
    have lt := (mul_lt_mul_of_pos_left h p).trans (hY j).2
    rw [← mul_assoc, ← pow_succ'] at lt
    exact lt.not_ge (pow_le_pow_of_le_one (mul_pos p p).le
      ((mul_le_of_le_one_left p.le u.le).trans u.le)
      (show i.val + 1 ≤ j.val from ij))
  by_contra! h
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt Y (by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_of_le h)
  rcases lt_or_gt_of_ne ne with l | l
  · exact diff i j l e
  · exact diff j i l e.symm

/-- A connected image through zero that is covered by at most `K` disks of
pseudohyperbolic radius `level N` stays uniformly away from the unit circle. -/
public theorem finite_chain (N K : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ {S : Set ℂ} {a : ℂ} {f : ℂ → ℂ} {E : Finset ℂ}, IsPreconnected S → a ∈ S →
        ContinuousOn f S → f a = 0 → MapsTo f S disk → E.card ≤ K → (↑E : Set ℂ) ⊆ disk →
        (∀ x ∈ S, ∃ y ∈ E, sep (f x) y < level N) → ∀ x ∈ S, ‖f x‖ ≤ t := by
  have lt : level N < 1 := sub_lt_self _ (by positivity)
  have nonneg : 0 ≤ level N := by
    unfold level
    refine sub_nonneg.mpr ?_
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  let r := (1 - level N) / 2
  have p : 0 < r := by unfold r; linarith only [lt]
  have u : r < 1 := by unfold r; linarith only [nonneg]
  have q := mul_pos p p
  have v := (mul_le_of_le_one_left p.le u.le).trans_lt u
  refine ⟨1 - (r*r)^(K+1), sub_pos.mpr (pow_lt_one₀ q.le v (Nat.succ_ne_zero K)),
    sub_lt_self _ (pow_pos q _), ?_⟩
  intro S a f E conn ha cont zero map card sub cover x hx
  by_contra! h
  apply card.not_gt
  apply distinct_labels p u
  intro i
  have lower : 1 - ‖f x‖ ≤ (r*r)^i.val :=
    (show 1 - ‖f x‖ ≤ (r*r)^(K+1) by linarith only [h]).trans
      (pow_le_pow_of_le_one q.le v.le i.isLt.le)
  have upper : (r*r)^i.val ≤ 1 - ‖f a‖ := by
    rw [zero, norm_zero, sub_zero]
    exact pow_le_one₀ q.le v.le
  obtain ⟨w, hw, gap⟩ := conn.intermediate_value hx ha
    (f := fun w ↦ 1 - ‖f w‖) (continuousOn_const.sub cont.norm)
    (show (r*r)^i.val ∈ Icc _ _ from ⟨lower, upper⟩)
  obtain ⟨y, hy, near⟩ := cover w hw
  change 1 - ‖f w‖ = (r*r)^i.val at gap
  refine ⟨⟨y, hy⟩, ?_, ?_⟩
  · rw [← gap]
    exact side_gap (map hw) (sub hy) lt near
  · rw [← gap]
    rw [sep_swap] at near
    exact side_gap (sub hy) (map hw) lt near

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
