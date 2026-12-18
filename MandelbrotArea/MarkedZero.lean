module

public import MandelbrotArea.RegularCycle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Regularity at all markings of a superattracting cycle

If the orbit visits zero, the variation of the multiplier detects the
motion of that particular point on the cycle. The starting point need
not itself be zero.
-/

open Function Set

namespace MandelbrotArea.Periods
noncomputable section

variable {c p : ℂ} {q : ℕ}

@[expose] public def ExactMark (c p : ℂ) (q : ℕ) :=
  point c p q = p ∧ ∀ j, 0 < j → j < q → point c p j ≠ p

public lemma ExactMark.distinct (h : ExactMark c p q) {i j : ℕ} (hij : i < j) (hj : j < q) :
    point c p i ≠ point c p j := by
  intro e
  have t := congrArg ((quad c)^[q-i]) e
  unfold point at t
  rw [← iterate_add_apply,← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ q),
    show q-i+j = j-i+q by omega,iterate_add_apply,show (quad c)^[q] p = p from h.1] at t
  exact h.2 (j-i) (by omega) (by omega) t.symm

public lemma hit_zero (n : ℕ) (h : mulAt c p (n+1) = 0) :
    ∃ i < n+1, point c p i = 0 ∧ mulAt c p i ≠ 0 := by
  induction n with
  | zero =>
    have m : mulAt c p 0 = 1 := rfl
    rw [mulAt_step,m,mul_one] at h
    exact ⟨0,one_pos,(mul_eq_zero.mp h).resolve_left two_ne_zero,by simp [m]⟩
  | succ n ih =>
    by_cases e : mulAt c p (n+1) = 0
    · obtain ⟨i,hi,g⟩ := ih e
      exact ⟨i,by omega,g⟩
    · rw [mulAt_step] at h
      exact ⟨n+1,by omega,(mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right e)).resolve_left
        two_ne_zero,e⟩

private lemma at_hit {u v : ℂ} (ex : ExactMark c p q) {i : ℕ} (hi : i < q)
    (z : point c p i = 0) (m : mulAt c p i ≠ 0) (h : (tangent c p u v q).2 = 0) :
    (tangent c p u v i).1 = 0 := by
  have gone (j : ℕ) (hj : i < j) : mulAt c p j = 0 := by
    induction j,hj using Nat.le_induction with
    | base => rw [mulAt_step,z,mul_zero,zero_mul]
    | succ j _ ih => rw [mulAt_step,ih,mul_zero]
  have back (j : ℕ) (hj : i < j) (le : j ≤ q) (t : (tangent c p u v j).2 = 0) :
      (tangent c p u v i).1 = 0 := by
    induction j,hj using Nat.le_induction with
    | base =>
      simp only [tangent,z,mul_zero,zero_mul,add_zero] at t
      exact (mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_right m)).resolve_left two_ne_zero
    | succ j h' ih =>
      have ne : point c p j ≠ 0 := fun e ↦ ex.distinct h' le (z.trans e.symm)
      simp only [tangent,gone _ h',mul_zero,zero_add] at t
      exact ih (by omega) ((mul_eq_zero.mp t).resolve_left (mul_ne_zero two_ne_zero ne))
  exact back q hi le_rfl h

private lemma point_period (h : ExactMark c p q) (j : ℕ) :
    point c p (q+j) = point c p j := by
  rw [point,Nat.add_comm,iterate_add_apply,show (quad c)^[q] p = p from h.1]
  rfl

private lemma after_hit {u v : ℂ} {i : ℕ} (z : point c p i = 0) (j : ℕ) :
    (tangent c p u v (i+(j+1))).1 = deriv (critical j) c * u := by
  have k (l : ℕ) : point c p (i+(l+1)) = critical l c := by
    rw [point,Nat.add_comm,iterate_add_apply,show (quad c)^[i] p = 0 from z,zero_start]
  induction j with
  | zero => simp [tangent,z,critical]
  | succ j ih =>
    rw [Nat.add_succ,tangent]
    dsimp only
    rw [k,ih,param_succ]
    ring

private lemma zero_kernel {n : ℕ} (ex : ExactMark c p (n+1)) (zero : mulAt c p (n+1) = 0)
    (u v : ℂ) (e : (tangent c p u v (n+1)).1 = v) (t : (tangent c p u v (n+1)).2 = 0) :
    u = 0 ∧ v = 0 := by
  obtain ⟨i,hi,z,m⟩ := hit_zero n zero
  have k := at_hit ex hi z m t
  have per (j : ℕ) : (tangent c p u v (n+1+j)).1 = (tangent c p u v j).1 := by
    induction j with
    | zero => exact e
    | succ j ih =>
      rw [Nat.add_succ]
      simp only [tangent,point_period ex,ih]
  have cl : critical n c = 0 := by
    calc
      _ = (quad c)^[n+1] (point c p i) := by rw [z,zero_start]
      _ = point c p (n+1+i) := (iterate_add_apply _ _ _ _).symm
      _ = 0 := (point_period ex i).trans z
  have s := after_hit (u := u) (v := v) z n
  rw [Nat.add_comm i,per,k] at s
  have eu := (mul_eq_zero.mp s.symm).resolve_left (center_simple cl)
  subst u
  rw [tangent_zero,zero,zero_mul] at e
  exact ⟨rfl,e.symm⟩

public theorem marked_regular {n : ℕ} (a : Attracts c p (n+1)) (ex : ExactMark c p (n+1)) :
    Function.Bijective (fderiv ℂ (cycleSystem n) (c,p)) := by
  by_cases z : mulAt c p (n+1) = 0
  · let L := fderiv ℂ (cycleSystem n) (c,p)
    have ker (x : ℂ × ℂ) (hx : L x = 0) : x = 0 := by
      change fderiv ℂ (cycleSystem n) (c,p) x = ((0:ℂ),0) at hx
      rw [tangent_eq,Prod.mk.injEq,sub_eq_zero] at hx
      exact Prod.ext_iff.mpr (zero_kernel ex z x.1 x.2 hx.1 hx.2)
    have inj : Injective L := fun x y h ↦
      sub_eq_zero.mp (ker (x-y) (by rw [map_sub,h,sub_self]))
    exact ⟨inj,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj⟩
  · exact system_regular a z

end
end MandelbrotArea.Periods
