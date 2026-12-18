module

public import MandelbrotArea.Zoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nested windows and exclusion of early returns

The estimates propagate inductively. At a nonzero remainder modulo the
parent period use the parent's avoidance. At a multiple of the parent
period use the expanding block. This proves exact periods at all depths.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Window

variable (W : Window)

@[expose] public def box := W.param '' closedBall 0 3

public lemma mem_box : W.a ∈ W.box :=
  ⟨0,mem_closedBall_self (by norm_num),by simp [param]⟩

public lemma compact_box : IsCompact W.box := (isCompact_closedBall (0:ℂ) 3).image
  (show Continuous W.param by unfold param; fun_prop)

public lemma pos_r : 0 < ‖W.r‖ := norm_pos_iff.mpr W.rp
public lemma pos_t : 0 < ‖W.t‖ := norm_pos_iff.mpr W.tp

public lemma mem_scale {c : ℂ} (hc : c ∈ W.box) : dist c W.a ≤ 3*‖W.t‖ := by
  obtain ⟨s,hs,rfl⟩ := hc
  rw [dist_eq_norm,param,add_sub_cancel_left,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hs) (norm_nonneg _)

end Window

namespace Step

variable {W : Window} (A : Step W)

public lemma inside {w : ℂ} (hw : ‖w‖ ≤ 4) : ‖A.s+A.τ*w‖ ≤ 21/10 := by
  linarith [norm_add_le A.s (A.τ*w),A.land.near.norm,A.shifted hw,radius_le A.m]

public lemma nested : A.child.box ⊆ W.box := by
  rintro c ⟨w,hw,rfl⟩
  exact ⟨_,mem_closedBall_zero_iff.mpr ((A.inside ((mem_closedBall_zero_iff.mp hw).trans
    (by norm_num))).trans (by norm_num)),(A.param_child w).symm⟩

public lemma orbit_control {w z : ℂ} (hw : ‖w‖ ≤ 4) (hz : ‖z‖ ≤ 3)
    {i : ℕ} (hi : i < A.m+2) :
    ‖(W.F (A.s+A.τ*w))^[i] (A.ρ*z)‖ ≤ 3 ∧
    (0 < i → 1 ≤ ‖(W.F (A.s+A.τ*w))^[i] (A.ρ*z)‖) := by
  cases i with
  | zero =>
    rw [iterate_zero_apply,norm_mul]
    refine ⟨?_,fun h ↦ (lt_irrefl _ h).elim⟩
    nlinarith [A.small,mul_le_mul_of_nonneg_left hz (norm_nonneg A.ρ),norm_nonneg A.ρ]
  | succ j =>
    rw [← Window.spine_sq,mul_pow]
    have t := A.land.follows A.good (A.shifted hw)
      (A.inner (by rw [norm_pow]; nlinarith [norm_nonneg z] : ‖z^2‖ ≤ 16)) (i := j) (by omega)
    exact ⟨t.2,fun _ ↦ t.1⟩

public lemma block_eq (w z : ℂ) (k : ℕ) :
    (quad (A.child.param w))^[W.q*k] (A.child.r*z) =
    W.r*(W.F (A.s+A.τ*w))^[k] (A.ρ*z) := by
  rw [A.param_child,← W.orbit_blocks]
  change (quad _)^[W.q*k] (W.r*A.ρ*z) = _
  rw [mul_assoc]

public lemma divide {i : ℕ} (hi : i < A.child.q) :
    ∃ j k : ℕ, j < W.q ∧ k < A.m+2 ∧ i = j+W.q*k :=
  ⟨i%W.q,i/W.q,Nat.mod_lt _ W.qp,(Nat.div_lt_iff_lt_mul W.qp).mpr
    (by rw [Nat.mul_comm]; exact hi),(Nat.mod_add_div _ _).symm⟩

public lemma avoid {w z : ℂ} (hw : ‖w‖ ≤ 4) (hz : ‖z‖ ≤ 3)
    {i : ℕ} (p : 0 < i) (hi : i < A.child.q) :
    3*‖A.child.r‖ < ‖(quad (A.child.param w))^[i] (A.child.r*z)‖ := by
  obtain ⟨j,k,hj,hk,rfl⟩ := A.divide hi
  have t := A.orbit_control hw hz hk
  rw [iterate_add_apply,A.block_eq,A.param_child,show A.child.r = W.r*A.ρ from rfl,norm_mul]
  have l : 3*(‖W.r‖*‖A.ρ‖) < ‖W.r‖ := by
    nlinarith [mul_le_mul_of_nonneg_left A.small (norm_nonneg W.r),W.pos_r]
  rcases j.eq_zero_or_pos with rfl|q
  · rw [iterate_zero_apply,norm_mul]
    have pk : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at p)
    exact l.trans_le (le_mul_of_one_le_right (norm_nonneg _) (t.2 pk))
  · exact (show 3*(‖W.r‖*‖A.ρ‖) < 3*‖W.r‖ by linarith [W.pos_r]).trans
      (A.good.avoid _ _ ((A.inside hw).trans (by norm_num)) t.1 j q hj)

public theorem good_child : A.child.Good := by
  refine ⟨?_,fun _ _ hw hu ↦ A.approximate hw hu,fun _ _ hw hz _ p hi ↦ A.avoid hw hz p hi⟩
  simp only [A.flat_child,mul_zero,add_zero,A.land.finish,zero_div]

public lemma longer : W.q < A.child.q := by
  change W.q < W.q*(A.m+2)
  exact lt_mul_of_one_lt_right W.qp (by omega)

public lemma smaller : ‖A.child.t‖ ≤ (1/2)*‖W.t‖ := by
  have t : ‖A.τ‖ ≤ 1/2 := by nlinarith [A.tau_bound,A.small,norm_nonneg A.ρ]
  change ‖W.t*A.τ‖ ≤ _
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right t (norm_nonneg _)

end Step

public theorem Window.Good.step {W : Window} (g : W.Good) {m : ℕ} (l : 64 ≤ m) :
    ∃ A : Step W, A.m = m := by
  obtain ⟨s,h⟩ := g.landing_exists (m := m) (by omega)
  exact ⟨⟨m,s,g,h,l⟩,rfl⟩

end
end MandelbrotArea.Periods.Renorm
