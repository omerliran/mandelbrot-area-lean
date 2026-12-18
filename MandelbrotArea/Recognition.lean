module

public import MandelbrotArea.BlockSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact recognition by the critical orbit

Every constructed limit has the corresponding block pattern. Together
with the converse, this gives existence and uniqueness of a parameter
for each sequence of block lengths and a test independent of windows.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Step
variable {W : Window} (A : Step W)

public lemma anchor : ‖A.s-(-2)‖ ≤ 1/125 := by
  have a : Near (-2) := by norm_num [Near]
  obtain ⟨z,hz⟩ := A.good.path_exists A.m a
  have l := A.good.path_dist A.land.near a A.land.path hz
  have b := A.good.path_anchor hz
  have p := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show 10 ≤ A.m by linarith [A.long])
  have t : ‖W.second A.s-W.second (-2)‖ ≤ ‖A.s-(-2)‖ + 1/250 + 1/100 := by
    linarith [norm_bridge (W.second A.s) z 2,norm_bridge (W.second A.s) 2 (W.second (-2)),
      A.good.second_anchor,norm_sub_rev (W.second (-2)) 2]
  have u := norm_sub_le (W.second A.s-W.second (-2)+3*(A.s-(-2))) (W.second A.s-W.second (-2))
  rw [add_sub_cancel_left,norm_mul,show ‖(3:ℂ)‖=3 by norm_num] at u
  linarith [A.good.second_diff A.land.near a]

public lemma right_tight {i : ℕ} (hi : i < A.m) :
    ‖W.spine A.s 0 (i+1)-2‖ ≤ 13/20 := by
  let z := W.spine A.s 0 (i+1)
  have h := A.land.visit.later i hi
  have n : ‖z‖ ≤ 11/4 := h.norm
  have v : ‖W.F A.s z-2‖ ≤ 2 := by
    unfold z
    rw [← Window.spine_next]
    rcases (Nat.le_of_lt_succ (Nat.succ_lt_succ hi)).eq_or_lt with e | e
    · rw [show i+1 = A.m from e,A.land.finish]; norm_num
    · exact le_trans (show ‖W.spine A.s 0 (i+2)-2‖ ≤ 3/4 from A.land.visit.later _ e) (by norm_num)
  have a : 13/4 ≤ ‖z+2‖ := by
    have t := norm_sub_norm_le (4:ℂ) (z+2)
    rw [norm_sub_rev,show z+2-4=z-2 by ring,show ‖(4:ℂ)‖=4 by norm_num] at t
    linarith [show ‖z-2‖ ≤ 3/4 from h]
  have e : (z+2)*(z-2)=(W.F A.s z-2)-(A.s-(-2))-W.err (A.s,z^2) := by rw [W.split]; ring
  have p : ‖z+2‖*‖z-2‖ ≤ 2+1/25+1/1000 := by
    rw [← norm_mul,e]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add v (show ‖A.s-(-2)‖ ≤ 1/25 from A.land.near)))
      (A.good.approx _ _ (by linarith [A.land.near.norm])
        (by rw [norm_pow]; nlinarith [norm_nonneg z])))
  change ‖z-2‖ ≤ _
  nlinarith [mul_le_mul_of_nonneg_right a (norm_nonneg (z-2))]

public lemma accurate {h : ℂ} (p : ‖h‖ ≤ radius A.m) {i : ℕ} (l : i ≤ A.m) :
    ‖mark (W.param (A.s+h)) W.q (i+1)-W.spine (A.s+h) 0 i‖ ≤ 3/500 := by
  have b := (A.land.follows A.good p
    (show ‖(0:ℂ)‖ ≤ radius A.m by simpa using (radius_pos A.m).le) l).2
  rw [W.mark_eq,← sub_one_mul,norm_mul]
  exact (mul_le_mul (A.good.alpha_close (A.land.shifted p)) b
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

public lemma block {c : ℂ} (hc : c ∈ A.child.box) : Block c W.q A.m := by
  obtain ⟨w,hw,rfl⟩ := hc
  rw [A.param_child]
  let h := A.τ*w
  have wh := mem_closedBall_zero_iff.mp hw
  have n : ‖h‖ ≤ 1/500 := by
    unfold h
    rw [norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left wh (norm_nonneg A.τ),A.tau_bound,A.small,norm_nonneg A.ρ]
  have p : ‖h‖ ≤ radius A.m := A.shifted (wh.trans (by norm_num))
  constructor
  · have a := A.accurate p (i := 0) (Nat.zero_le _)
    rw [W.spine_zero] at a
    have e := A.good.approx (A.s+h) 0 (by linarith [A.land.shifted p]) (by simp)
    simp only [Window.err,add_zero] at e
    have t : ‖A.s+h-A.s‖ ≤ 1/500 := by rwa [add_sub_cancel_left]
    let k := mark (W.param (A.s+h)) W.q 1
    change ‖k-(-2)‖ ≤ _
    change ‖k-W.flat (A.s+h) 0‖ ≤ _ at a
    linarith [A.anchor,norm_bridge k (W.flat (A.s+h) 0) (A.s+h),
      norm_bridge k (A.s+h) A.s,norm_bridge k A.s (-2)]
  · intro i hi
    have a := A.accurate p (i := i+1) hi
    have e := A.land.shadow A.good p
      (by simpa using (radius_pos A.m).le : ‖(0:ℂ)‖ ≤ radius A.m) (i := i+1) hi
    refine (norm_bridge _ (W.spine (A.s+h) 0 (i+1)) _).trans ?_
    apply (add_le_add a (norm_bridge _ (W.spine A.s 0 (i+1)) _)).trans
    linarith [A.right_tight hi,scale_bound (i := i+1) (m := A.m) hi,radius_pos A.m]

end Step

public theorem Realizes.pattern {b : ℕ → ℕ} {c : ℂ} (h : Realizes b c) : Pattern b c := by
  obtain ⟨T,base,k,hc⟩ := h
  refine ⟨fun i ↦ k i ▸ (T.move i).long,fun i ↦ ?_⟩
  have t := Nest.box_mem hc (i+1)
  rw [← T.link] at t
  rw [← Nest.periods_eq base k,← k i]
  exact (T.move i).block t

public theorem pattern_iff (b : ℕ → ℕ) (c : ℂ) : Pattern b c ↔ Realizes b c :=
  ⟨Pattern.realizes,Realizes.pattern⟩

public theorem pattern_exists_unique {b : ℕ → ℕ} (l : ∀ j, 64 ≤ b j) :
    ∃! c : ℂ, Pattern b c := by
  obtain ⟨c,h⟩ := realizes_exists l
  exact ⟨c,h.pattern,fun _ k ↦ k.unique h.pattern⟩

end
end MandelbrotArea.Periods.Renorm
