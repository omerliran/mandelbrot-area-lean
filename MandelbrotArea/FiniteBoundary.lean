module

public import MandelbrotArea.CollisionGrowth
public import MandelbrotArea.PointwiseSplit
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
# Finite critical orbits and the boundary

The strictly preperiodic parameters are exactly the positive-index
rows. They are all boundary points and they are dense there even if
the entry time is prescribed.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

open ReturnJet

public lemma eventually_periodic (h : finiteCritical c) :
    ∃ i, point c 0 i ∈ periodicPts (quad c) := by
  have w : ¬ Injective (point c 0) := fun e ↦ Set.infinite_range_of_injective e h
  unfold Injective at w
  push Not at w
  obtain ⟨i,j,e,u⟩ := w
  have p (i j : ℕ) (d : point c 0 i = point c 0 j) (l : i < j) :
      point c 0 i ∈ periodicPts (quad c) := by
    refine mk_mem_periodicPts (Nat.sub_pos_of_lt l) ?_
    change (quad c)^[j-i] ((quad c)^[i] 0) = _
    rw [← iterate_add_apply,Nat.sub_add_cancel l.le]
    exact d.symm
  rcases lt_or_gt_of_ne u with l|l
  · exact ⟨i,p i j e l⟩
  · exact ⟨j,p j i e.symm l⟩

public theorem first_entry (h : point c 0 k ∉ periodicPts (quad c))
    (u : point c 0 (k+1) ∈ periodicPts (quad c)) :
    0 < k ∧ ∃ n, Exact k n c := by
  obtain ⟨d,v,e⟩ := mem_periodicPts.mp u
  have p := e.minimalPeriod_pos v
  obtain ⟨n,g⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have o : IsPeriodicPt (quad c) (n+1) (point c 0 (k+1)) :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr g.dvd
  have t : critical (k+n) c = -point c 0 k := by
    have r := o.eq
    rw [iterate_succ_apply',← shifted,point,iterate_succ_apply',quad,quad,add_left_inj,
      sq_eq_sq_iff_eq_or_eq_neg] at r
    refine r.resolve_left (fun y ↦ h (mk_mem_periodicPts (Nat.succ_pos n) ?_))
    change (quad c)^[n+1] ((quad c)^[k] 0) = _
    rw [← iterate_add_apply,show n+1+k = k+n+1 by omega,zero_start,y]
    rfl
  have m : point c 0 k ≠ 0 := by
    intro f
    rw [f,neg_zero] at t
    rw [f] at h
    exact h (mk_mem_periodicPts (Nat.succ_pos (k+n)) ((zero_start _ _).trans t))
  refine ⟨Nat.pos_of_ne_zero (fun l ↦ m (by rw [l]; rfl)),n,(mem (by omega)).mpr ?_,
    Or.inr m,g⟩
  rw [equation,t,neg_add_cancel]

public theorem noncenter_iff : finiteCritical c ∧ c ∉ centers ↔
    ∃ k : ℕ, 0 < k ∧ ∃ n, Exact k n c := by
  classical
  constructor
  · rintro ⟨h,v⟩
    have e := eventually_periodic h
    have w := Nat.find_spec e
    have u : Nat.find e ≠ 0 := by
      intro b
      rw [b] at w
      obtain ⟨i,p,t⟩ := mem_periodicPts.mp w
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
      exact v ⟨j,(zero_start _ _).symm.trans t.eq⟩
    obtain ⟨k,b⟩ := Nat.exists_eq_succ_of_ne_zero u
    rw [b] at w
    exact ⟨k,first_entry (Nat.find_min e (by omega : k < Nat.find e)) w⟩
  · rintro ⟨k,p,n,h⟩
    have g := h.exceptional p
    exact ⟨g.1,fun e ↦ g.2.2 (centers_subset e)⟩

public theorem finite_boundary (h : finiteCritical c) (v : c ∉ centers) :
    c ∈ frontier M ∧ Repelling c := by
  obtain ⟨k,p,n,w⟩ := noncenter_iff.mp ⟨h,v⟩
  exact ⟨w.boundary p,w.repelling p⟩

public theorem dense_row (p : 0 < k) :
    closure {c | ∃ n, Exact k n c} = frontier M := by
  apply Subset.antisymm
  · exact isClosed_frontier.closure_subset_iff.mpr fun _ ⟨_,h⟩ ↦ h.boundary p
  · intro z hz
    refine Metric.mem_closure_iff.mpr fun ε h ↦ ?_
    obtain ⟨n,g⟩ := (plentiful h).exists
    obtain ⟨x,v,e⟩ := g k z hz
    exact ⟨x,⟨n,e⟩,(dist_comm z x).trans_lt (mem_ball.mp v)⟩

end
end MandelbrotArea.Periods.CenterCount
