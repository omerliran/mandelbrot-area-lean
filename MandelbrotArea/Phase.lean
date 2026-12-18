module

public import MandelbrotArea.Nests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Confinement in the dynamical plane

At every depth the complete sequence of returns to the critical phase
disk stays there. All other iterates leave, giving disjoint little sets.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Window
variable (W : Window)

@[expose] public def phase := closedBall (0:ℂ) (3*‖W.r‖)

public lemma zero_phase : (0:ℂ) ∈ W.phase := mem_closedBall_self (by positivity)

public lemma mem_phase {x : ℂ} : x ∈ W.phase ↔ ‖x‖ ≤ 3*‖W.r‖ := mem_closedBall_zero_iff

public lemma phase_iff {x : ℂ} : x ∈ W.phase ↔ ∃ z : ℂ, ‖z‖ ≤ 3 ∧ x = W.r*z := by
  rw [mem_phase]
  constructor
  · intro h
    exact ⟨x/W.r,by rw [norm_div]; exact (div_le_iff₀ W.pos_r).mpr h,
      (mul_div_cancel₀ _ W.rp).symm⟩
  · rintro ⟨z,h,rfl⟩
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

public lemma Good.first_return {W : Window} (g : W.Good) {c : ℂ} (hc : c ∈ W.box)
    {i : ℕ} (p : 0 < i) (hi : i < W.q) {x : ℂ} (hx : x ∈ W.phase) :
    (quad c)^[i] x ∉ W.phase := by
  obtain ⟨s,hs,rfl⟩ := hc
  obtain ⟨z,hz,rfl⟩ := W.phase_iff.mp hx
  exact fun e ↦ (g.avoid s z ((mem_closedBall_zero_iff.mp hs).trans (by norm_num)) hz i p hi).not_ge
    (W.mem_phase.mp e)

@[expose] public def little (c : ℂ) := {x : ℂ | ∀ i : ℕ, (quad c)^[W.q*i] x ∈ W.phase}

public lemma little_sub (c : ℂ) : W.little c ⊆ W.phase := fun _ hx ↦ by simpa using hx 0

public lemma little_step {c x : ℂ} (hx : x ∈ W.little c) :
    (quad c)^[W.q] x ∈ W.little c := by
  intro i
  rw [← iterate_add_apply,← Nat.mul_succ]
  exact hx _

public theorem Good.disjoint {W : Window} (g : W.Good) {c : ℂ} (hc : c ∈ W.box)
    {i j : ℕ} (hi : i < j) (hj : j < W.q) :
    Disjoint ((quad c)^[i] '' W.little c) ((quad c)^[j] '' W.little c) := by
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have t := congrArg ((quad c)^[W.q-j]) e
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel hj.le] at t
  exact g.first_return hc (i := W.q-j+i) (by omega) (by omega) (W.little_sub c hx)
    (t ▸ W.little_sub c (W.little_step hy))

end Window

namespace Step
variable {W : Window} (A : Step W) {c x : ℂ}

public lemma phase_control (hc : c ∈ A.child.box) (hx : x ∈ A.child.phase)
    {k : ℕ} (hk : k < A.m+2) : (quad c)^[W.q*k] x ∈ W.phase := by
  obtain ⟨w,hw,rfl⟩ := hc
  obtain ⟨z,hz,rfl⟩ := A.child.phase_iff.mp hx
  rw [A.block_eq]
  exact W.phase_iff.mpr ⟨_,(A.orbit_control ((mem_closedBall_zero_iff.mp hw).trans
    (by norm_num)) hz hk).1,rfl⟩

public lemma little_nested (hc : c ∈ A.child.box) : A.child.little c ⊆ W.little c := by
  intro y hy i
  have p : i = i%(A.m+2)+(A.m+2)*(i/(A.m+2)) := (Nat.mod_add_div _ _).symm
  change (quad c)^[W.q*i] y ∈ W.phase
  rw [p,Nat.mul_add,← Nat.mul_assoc,iterate_add_apply]
  exact A.phase_control hc (hy (i/(A.m+2))) (Nat.mod_lt _ (by omega))

end Step

namespace Nest
variable {T : Nest} {c : ℂ} (h : c ∈ T.set)
include h

public lemma before {j k : ℕ} (jk : j ≤ k) {x : ℂ} (hx : x ∈ (T.W k).phase)
    {i : ℕ} (hi : i < (T.W k).q) (d : (T.W j).q ∣ i) :
    (quad c)^[i] x ∈ (T.W j).phase := by
  induction k,jk using Nat.le_induction generalizing x i with
  | base =>
    rcases i.eq_zero_or_pos with rfl|p
    · exact hx
    · exact (hi.not_ge (Nat.le_of_dvd p d)).elim
  | succ k jk ih =>
    have cur := box_mem h (k+1)
    rw [← T.link] at hx hi cur
    obtain ⟨a,b,ha,hb,rfl⟩ := (T.move k).divide hi
    have db := dvd_mul_of_dvd_left (T.divides jk) b
    have da := (Nat.dvd_add_left db).mp d
    rw [iterate_add_apply]
    exact ih ((T.move k).phase_control cur hx hb) ha da

public theorem stays (j : ℕ) : (0:ℂ) ∈ (T.W j).little c := by
  intro i
  obtain ⟨k,hk,lt⟩ := ((eventually_ge_atTop j).and
    (T.increasing.tendsto_atTop.eventually (eventually_gt_atTop ((T.W j).q*i)))).exists
  exact before h hk (T.W k).zero_phase lt (dvd_mul_right _ _)

public lemma little_nested (j : ℕ) : (T.W (j+1)).little c ⊆ (T.W j).little c := by
  have t := box_mem h (j+1)
  rw [← T.link] at t ⊢
  exact (T.move j).little_nested t

public lemma normalized (j : ℕ) : ∃ s : ℂ, c = (T.W j).param s ∧ ‖s‖ ≤ 21/10 := by
  have t := box_mem h (j+1)
  rw [← T.link] at t
  obtain ⟨w,hw,rfl⟩ := t
  exact ⟨_,(T.move j).param_child _,(T.move j).inside
    ((mem_closedBall_zero_iff.mp hw).trans (by norm_num))⟩

end Nest

end
end MandelbrotArea.Periods.Renorm
