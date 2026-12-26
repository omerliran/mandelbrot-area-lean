module

public import MandelbrotArea.StationaryRatios
import MandelbrotArea.PhysicalGrowth
import MandelbrotArea.SourceSymmetry
import MandelbrotArea.LittleFilled
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Propagation of univalence along a cycle

A short forward iterate covers a disk in the destination chart. The full
return maps its smaller source disk into the original disk of univalence.
Commutation then transfers injectivity of the return to the destination.
-/

open Set Function Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z : ℂ} {p h k : ℕ} {r : ℕ → ℝ} {R : ℝ}

/-- All iterates through a full return inherit its injectivity on the source. -/
private lemma first_steps {U : Set ℂ} {a : ℕ} (u : InjOn ((quad c)^[p]) U)
    (l : a ≤ p) : InjOn ((quad c)^[a]) U := by
  intro x hx y hy same
  have t := congrArg ((quad c)^[p-a]) same
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel l] at t
  exact u hx hy t

/-- Transfer injectivity between any two marks in a frame. -/
public theorem propagate (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (hi : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hh : h < p) (hk : k < p) (rp : 0 < R)
    (u : InjOn ((quad c)^[p]) (ball (point c z h) (128*R*r h))) :
    InjOn ((quad c)^[p]) (ball (point c z k) (R*r k)) := by
  have len : ∃ a ≤ p, (h+a)%p = k := by
    rcases le_or_gt h k with j | j
    · exact ⟨k-h,by omega,by rw [Nat.add_sub_of_le j,Nat.mod_eq_of_lt hk]⟩
    refine ⟨p+k-h,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega : h ≤ p+k),Nat.add_mod_left,Nat.mod_eq_of_lt hk]
  obtain ⟨a,ha,hit⟩ := len
  have per : IsPeriodicPt (quad c) p z := e.1
  have fix : (quad c)^[p] (point c z h) = point c z h := per.apply_iterate h
  have dest : (quad c)^[a] (point c z h) = point c z k := by
    unfold point
    rw [← iterate_add_apply,Nat.add_comm,← per.iterate_mod_apply (h+a),hit]
  have pos := mul_pos rp (fr h hh).1
  have hp := Nat.zero_lt_of_lt hh
  have sub : ball (point c z h) (4*R*r h) ⊆ ball (point c z h) (128*R*r h) :=
    ball_subset_ball (by linarith only [pos])
  have i := first_steps u ha
  have scale := (ratios e hp lo s fr hh (show a ≤ 2*p by omega)).1
  rw [hit] at scale
  have cover : ball (point c z k) (R*r k) ⊆
      (quad c)^[a] '' ball (point c z h) (4*R*r h) := by
    have q := koebe_quarter' ((Renorm.iterate_entire c a).mono (subset_univ _)) (i.mono sub)
    have d : deriv ((quad c)^[a]) (point c z h) = mulAt c (point c z h) a := (state _ _ _).2.deriv
    rw [dest,d] at q
    exact (ball_subset_ball (by linarith only [mul_le_mul_of_nonneg_left scale rp.le])).trans q
  have maps : MapsTo ((quad c)^[p]) (ball (point c z h) (4*R*r h))
      (ball (point c z h) (128*R*r h)) := by
    intro x hx
    rw [mem_ball] at hx ⊢
    have g := (Renorm.Visits.physical_growth
      ((Renorm.iterate_entire c p).mono (subset_univ _)) u
      (show 8*dist x (point c z h) < 128*R*r h by linarith only [hx,pos])).1
    have d : deriv ((quad c)^[p]) (point c z h) = mulAt c z p :=
      (state _ _ _).2.deriv.trans (turn e hp h)
    rw [fix,d] at g
    exact g.trans_lt (by linarith only [hx,pos,
      mul_le_mul_of_nonneg_left hi (dist_nonneg (x:=x) (y:=point c z h))])
  intro x hx y hy same
  obtain ⟨v,hv,rfl⟩ := cover hx
  obtain ⟨w,hw,rfl⟩ := cover hy
  rw [← iterate_add_apply,← iterate_add_apply,Nat.add_comm p a,iterate_add_apply,
    iterate_add_apply] at same
  exact congrArg ((quad c)^[a]) (u (sub hv) (sub hw) (i (maps hv) (maps hw) same))

/-- Quarter on the univalent return disk produces a branch fixing the
central mark on a disk of twice the desired separation scale. -/
public theorem inverses {r : ℝ} (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (hh : h < p) (pr : 0 < r)
    (u : InjOn ((quad c)^[p]) (ball (point c z h) (8*r))) :
    ∃ g, CenterGap.Back ((quad c)^[p]) g (point c z h) (2*r) := by
  have fix : (quad c)^[p] (point c z h) = point c z h :=
    (show IsPeriodicPt (quad c) p z from e.1).apply_iterate h
  have d : deriv ((quad c)^[p]) (point c z h) = mulAt c z p :=
    (state _ _ _).2.deriv.trans (turn e (Nat.zero_lt_of_lt hh) h)
  have q := koebe_quarter' ((Renorm.iterate_entire c p).mono (subset_univ _)) u
  rw [fix,d] at q
  have cover : ball (point c z h) (2*r) ⊆
      (quad c)^[p] '' ball (point c z h) (8*r) :=
    (ball_subset_ball (by linarith only [mul_le_mul_of_nonneg_left lo pr.le])).trans q
  refine ⟨invFunOn ((quad c)^[p]) (ball (point c z h) (8*r)),by positivity,?_,?_,
    fun _ hy ↦ (invFunOn_pos (cover hy)).2⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := cover hy
    exact Renorm.inverse_analytic isOpen_ball u hx (Renorm.iterate_entire c p x (mem_univ _))
  have l := u.leftInvOn_invFunOn (mem_ball_self (by positivity))
  rwa [fix] at l

end
end MandelbrotArea.Periods.Stationary
