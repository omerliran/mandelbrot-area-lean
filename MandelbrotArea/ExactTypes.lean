module

public import MandelbrotArea.ExactCounts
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
# Identification of the exact roots

For positive k the first periodic entry of the critical orbit is
precisely k + 1. For k = 0 the critical point itself lies on a
cycle of exact length n + 1.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

public lemma zero_iff : Exact 0 n c ↔ minimalPeriod (quad c) 0 = n+1 := by
  have e : c ∈ params (0+n) 0 ↔ IsPeriodicPt (quad c) (n+1) 0 := by
    rw [zero_add,mem (Nat.zero_le n),at_zero,← zero_start]; rfl
  constructor
  · rintro ⟨m,_,h⟩
    rw [point,minimalPeriod_apply_iterate (mk_mem_periodicPts (Nat.succ_pos _) (e.mp m))] at h
    exact h
  · intro h
    have p : IsPeriodicPt (quad c) (n+1) 0 := isPeriodicPt_iff_minimalPeriod_dvd.mpr
      (h.symm ▸ dvd_refl _)
    refine ⟨e.mpr p,Or.inl rfl,?_⟩
    rw [point,minimalPeriod_apply_iterate (mk_mem_periodicPts (Nat.succ_pos _) p),h]

public lemma center_period (b : ↑centers) :
    minimalPeriod (quad b.val) 0 = index b+1 := by
  have p : IsPeriodicPt (quad b.val) (index b+1) 0 :=
    (zero_start _ _).trans (index_spec b).1
  refine (p.minimalPeriod_le (Nat.succ_pos _)).antisymm (le_of_not_gt fun h ↦ ?_)
  have l := p.minimalPeriod_pos (Nat.succ_pos _)
  exact (index_spec b).2 (minimalPeriod (quad b.val) 0 - 1) (by omega)
    (by rw [← zero_start,Nat.sub_add_cancel l]; exact (isPeriodicPt_minimalPeriod _ _).eq)

public theorem center_iff : Exact 0 n c ↔ ∃ b : ↑centers, b.val = c ∧ index b = n := by
  constructor
  · intro h
    have e := (mem (Nat.zero_le _)).mp h.1
    rw [at_zero,zero_add] at e
    let b : ↑centers := ⟨c,n,e⟩
    exact ⟨b,rfl,Nat.succ.inj ((center_period b).symm.trans (zero_iff.mp h))⟩
  · rintro ⟨b,rfl,rfl⟩
    exact zero_iff.mpr (center_period b)

namespace Exact
variable (h : Exact k n c)
include h

public lemma opposite : point c 0 (n+1+k) = -point c 0 k := by
  have e := eq_neg_of_add_eq_zero_left ((mem (by omega)).mp h.1)
  rw [point,show n+1+k = k+n+1 by omega,zero_start]
  exact e

public theorem exceptional (p : 0 < k) : ReturnJet.finiteCritical c ∧ c ∈ exceptional :=
  ReturnJet.opposite h.opposite (Nat.succ_pos n) (h.2.1.resolve_left p.ne')

public theorem preperiod (p : 0 < k) (i : ℕ) :
    point c 0 i ∈ periodicPts (quad c) ↔ k < i := by
  constructor
  · intro m
    by_contra! l
    have y : point c 0 k ∈ periodicPts (quad c) := by
      obtain ⟨d,v,u⟩ := mem_periodicPts.mp m
      have t := u.apply_iterate (k-i)
      rw [point,← iterate_add_apply,Nat.sub_add_cancel l] at t
      exact mk_mem_periodicPts v t
    unfold point at y
    have w := h.2.2
    rw [point,iterate_succ_apply',minimalPeriod_apply y] at w
    have t : IsPeriodicPt (quad c) (n+1) ((quad c)^[k] 0) :=
      isPeriodicPt_iff_minimalPeriod_dvd.mpr (w.dvd)
    have b := h.opposite
    rw [point,iterate_add_apply,t.eq] at b
    exact (h.2.1.resolve_left p.ne') (neg_eq_self.mp b.symm)
  · intro l
    have t := (cycle h.1).apply_iterate (i-(k+1))
    rw [point,← iterate_add_apply,Nat.sub_add_cancel l] at t
    exact mk_mem_periodicPts (Nat.succ_pos _) t

end Exact

end
end MandelbrotArea.Periods.CenterCount
