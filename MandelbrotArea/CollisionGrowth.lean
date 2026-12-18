module

public import MandelbrotArea.IntegralCycles
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A repelling transverse collision forces a boundary point

A parameter derivative difference gains a factor equal to the cycle
multiplier on each full turn. On an interior disk all parameter
derivatives are uniformly bounded by Schwarz's lemma.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

public lemma advance_collision (h : critical n c = critical m c) (j : ℕ) :
    deriv (critical (n+j)) c - deriv (critical (m+j)) c =
      (orbit c (critical m c) j).2 * (deriv (critical n) c - deriv (critical m) c) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    have v (i : ℕ) : critical (i+j) c = (quad c)^[j] (critical i c) := by
      rw [critical_eq,critical_eq,Nat.add_comm i j,iterate_add_apply]
    rw [← Nat.add_assoc,← Nat.add_assoc,param_succ,param_succ,orbit,(state _ _ _).1,
      mul_assoc _ (orbit _ _ _).2,← ih,v n,v m,h]
    ring

public lemma interior_cap (l : ball c R ⊆ M) (p : 0 < R) (j : ℕ) :
    ‖deriv (critical j) c‖ ≤ 4/R := by
  have b : MapsTo (critical j) (ball c R) (closedBall (critical j c) 4) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [critical_bound (l hx) j,critical_bound (l (mem_ball_self p)) j])
  exact Complex.norm_deriv_le_div_of_mapsTo_ball (critical_entire _).differentiableOn b p

public theorem on_boundary (h : critical n c = critical m c) (l : m < n)
    (v : deriv (critical n) c ≠ deriv (critical m) c)
    (t : c ∈ M) (u : Repelling c) : c ∈ frontier M := by
  let q := n-m
  have p : 0 < q := Nat.sub_pos_of_lt l
  have fix : IsPeriodicPt (quad c) q (critical m c) := by
    change (quad c)^[q] _ = _
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq,h,critical_eq]
  let w := (orbit c (critical m c) q).2
  have g : 1 < ‖w‖ := u q p _ ((state _ _ _).1.trans fix.eq)
  refine ⟨subset_closure t,fun e ↦ ?_⟩
  obtain ⟨R,y,b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp e)
  have d := norm_pos_iff.mpr (sub_ne_zero.mpr v)
  obtain ⟨i,hk⟩ := pow_unbounded_of_one_lt ((4/R+4/R) /
    ‖deriv (critical n) c - deriv (critical m) c‖) g
  rw [div_lt_iff₀ d] at hk
  have f := (state _ _ _).2.iterate (critical m c) fix i
  rw [← iterate_mul] at f
  have o : (orbit c (critical m c) (q*i)).2 = w^i := (state _ _ _).2.unique f
  have a := (norm_sub_le (deriv (critical (n+q*i)) c) (deriv (critical (m+q*i)) c)).trans
    (add_le_add (interior_cap b y _) (interior_cap b y _))
  rw [advance_collision h,o,norm_mul,norm_pow] at a
  exact hk.not_ge a

public lemma collide_succ (h : critical n c + critical m c = 0) (l : m ≤ n)
    (u : critical m c ≠ 0) :
    critical (n+1) c = critical (m+1) c ∧
      deriv (critical (n+1)) c ≠ deriv (critical (m+1)) c := by
  have e := eq_neg_of_add_eq_zero_left h
  refine ⟨by simp only [critical,e,neg_sq],fun f ↦ ?_⟩
  rw [param_succ,param_succ,e] at f
  exact mul_ne_zero u (Renorm.Transverse.antipodal_simple h l)
    (by linear_combination -f/2)

public theorem Exact.boundary (h : Exact k n c) (u : 0 < k) : c ∈ frontier M := by
  have t := (h.exceptional u).2.1
  have v := h.repelling u
  have e := (mem (by omega)).mp h.1
  have d := h.2.1.resolve_left u.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  rw [at_succ] at e
  rw [point,zero_start] at d
  obtain ⟨a,b⟩ := collide_succ e (by omega) d
  exact on_boundary a (by omega) b t v

end
end MandelbrotArea.Periods.CenterCount
