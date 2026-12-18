module

public import MandelbrotArea.MarkedPath
public import MandelbrotArea.CenterJacobian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A holomorphic preimage branch cannot pass through an earlier zero

Only simplicity of the critical relations is used. Other branches may
ramify over the parameter disk.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology

namespace MandelbrotArea.Schottky
noncomputable section

variable {a t : ℂ} {r : ℝ} {n i j : ℕ} {g : ℂ → ℂ}

open Rigidity

private lemma after_zero (v : AnalyticAt ℂ g t) (h : g t = 0) (k : ℕ) :
    HasDerivAt (Rigidity.point g (k+1)) (deriv (critical k) t) t := by
  induction k with
  | zero =>
    have q := (v.differentiableAt.hasDerivAt.pow 2).add (hasDerivAt_id' t)
    simp only [h,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero,zero_mul,zero_add] at q
    rw [show critical 0 = (fun w : ℂ ↦ w) from rfl,(hasDerivAt_id' t).deriv]
    exact q
  | succ k ih =>
    have q := (ih.pow 2).add (hasDerivAt_id' t)
    have z : Rigidity.point g (k+1) t = critical k t := by
      rw [Rigidity.point,h,zero_start]
    simp only [z,Nat.cast_ofNat,Nat.reduceSub,pow_one] at q
    rw [param_succ]
    exact q.congr_of_eventuallyEq (Eventually.of_forall (point_succ g (k+1)))

namespace Pull
variable (s : Pull a r n g)
include s

public theorem simple_root (l : i < n) (p : t ∈ ball a r) : Rigidity.point g i t ≠ 0 := by
  intro e
  obtain ⟨k,b⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
  have v := marks s l.le
  rw [b] at v
  have m := after_zero (v.ana _ p) e k
  have h : critical k t = 0 := by
    have d := v.ends t p
    rw [e,zero_start] at d
    exact d
  apply center_simple h
  apply m.unique
  exact (hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq
    (by filter_upwards [isOpen_ball.mem_nhds p] with z u using v.ends _ u)

public theorem apart (l : i < j) (q : j ≤ n) (p : t ∈ ball a r) :
    Rigidity.point g i t ≠ Rigidity.point g j t := by
  intro e
  have h := (marks s q).ends t p
  rw [← e,Rigidity.point,← iterate_add_apply] at h
  exact s.simple_root (i:=n-j+i) (by omega) p h

public theorem off_value (l : 0 < i) (q : i ≤ n) (p : t ∈ ball a r) :
    Rigidity.point g i t ≠ t := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [point_succ]
  exact ne_of_apply_ne (· - t) (by
    rw [add_sub_cancel_right,sub_self]
    exact pow_ne_zero 2 (s.simple_root q p))

end Pull

end
end MandelbrotArea.Schottky
