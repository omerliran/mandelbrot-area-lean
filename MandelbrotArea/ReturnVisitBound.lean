module

public import MandelbrotArea.StationaryRegularity
public import MandelbrotArea.RescaleShieldSamples
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical visits before a return

Compare the scale with all earlier preimages of zero. The endpoint
itself need not satisfy a distance or derivative hypothesis.
-/

open Set Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

open Visits.Rescaling.Span Ramified.Landing.FullPull.Gap
open Ramified.Landing.FullPull.Gap.RigidReturn

/-- For a parameter failing coverage, a preimage-free ball through
time n bounds the number of visits through n to any fixed enlargement.
Both n and the scale of the ball may vary. Index i denotes time i+1. -/
public theorem visits_before_return {c : ℂ} (s : InfiniteReturns c) (bad : ¬ Ample c)
    {R : ℝ} (p : 1 ≤ R) :
    ∃ N : ℕ, ∀ {n : ℕ} {r : ℝ} {I : Finset ℕ}, 0 < r →
      (∀ j < n, ∀ x : ℂ, (quad c)^[j+1] x = 0 → r ≤ ‖x‖) →
      (∀ i ∈ I, i < n ∧ ‖(quad c)^[i+1] 0‖ ≤ R*r) →
      I.card ≤ N := by
  let B := R^2
  let T := R * scaleCost
  have rpos := one_pos.trans_le p
  have b : 1 ≤ B := one_le_pow₀ p
  have t : 1 ≤ T := one_le_mul_of_one_le_of_one_le p scale_one
  obtain ⟨_,one,reg⟩ := Stationary.uniform_regularity
  obtain ⟨θ,pos,low⟩ := Sheets.shielded_lower reg one s bad b t
  obtain ⟨N,count⟩ := Sweep.count b t pos
  refine ⟨N,?_⟩
  intro n r I rp avoid seen
  by_cases e : I.Nonempty
  · let k := I.max' e
    have mem : k ∈ I := I.max'_mem e
    have kn := (seen k mem).1
    have small (i : ℕ) (hi : i ∈ I) : ‖critical i c‖ ≤ R*r := by
      have v := (seen i hi).2
      rw [iterate_succ_apply,show quad c 0 = c from by simp [quad],← critical_eq] at v
      exact v
    have sep (j : ℕ) (hj : j ≤ k) (y : ℂ) (hy : (quad c)^[j] y = 0) :
        r^2 ≤ dist y c := by
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (y-c) (by decide : 0 < (2:ℕ))
      have v := avoid j (hj.trans_lt kn) x (by
        rw [iterate_succ_apply,quad,hx,sub_add_cancel,hy])
      rw [dist_eq_norm,← hx,norm_pow]
      exact pow_le_pow_left₀ rp.le v 2
    have shield : Shielded c k B := by
      intro j hj y hy
      have v := pow_le_pow_left₀ (norm_nonneg _) (small k mem) 2
      rw [mul_pow] at v
      exact v.trans (mul_le_mul_of_nonneg_left (sep j hj y hy) (sq_nonneg _))
    obtain ⟨y,⟨j,hj,hy⟩,near⟩ := first_root s.exceptional_mem.2 k
    have a : 1 ≤ scaleCost := scale_one
    have rle : r ≤ scaleCost * ‖critical k c‖ := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
      rw [mul_pow]
      exact ((sep j hj y hy).trans near).trans
        (mul_le_mul_of_nonneg_right (by nlinarith only [a]) (sq_nonneg _))
    apply count s shield
    intro i hi
    have ik : i ≤ k := Finset.le_max' I i hi
    have v : ‖critical i c‖ ≤ T * ‖critical k c‖ := by
      unfold T
      rw [mul_assoc]
      exact (small i hi).trans (mul_le_mul_of_nonneg_left rle rpos.le)
    exact ⟨ik,v,(low shield ik v).le⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp e, Finset.card_empty]
    exact Nat.zero_le _

end
end MandelbrotArea.Periods.Renorm.Coverage
