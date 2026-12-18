module

public import MandelbrotArea.BoundaryPatch
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Removing all shorter periods uniformly in the preperiod

The index k is zero for a periodic critical point and positive
for an antipodal relation. In the latter case the first periodic
entry should be at time k + 1.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

@[expose] public def Exact (k n : ℕ) (c : ℂ) : Prop :=
  c ∈ params (k+n) k ∧ (k = 0 ∨ point c 0 k ≠ 0) ∧
    minimalPeriod (quad c) (point c 0 (k+1)) = n+1

public lemma shifted (c : ℂ) (k n : ℕ) :
    critical (k+n) c = (quad c)^[n] (point c 0 (k+1)) := by
  rw [point,← zero_start,← iterate_add_apply,show k+n+1 = n+(k+1) by omega]

public lemma cycle (h : c ∈ params (k+n) k) :
    IsPeriodicPt (quad c) (n+1) (point c 0 (k+1)) := by
  have e := eq_neg_of_add_eq_zero_left ((mem (by omega)).mp h)
  change (quad c)^[n+1] _ = _
  rw [iterate_succ_apply',← shifted,e,point,point,iterate_succ_apply']
  simp [quad]

public lemma half {d : ℕ} (l : d ∣ n+1) (e : d ≠ n+1) :
    d ≤ n/2+1 := by
  obtain ⟨u,b⟩ := l
  have g : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> simp_all
  have := Nat.mul_le_mul_left d g
  omega

public lemma shorter (h : c ∈ params (k+n) k)
    (e : minimalPeriod (quad c) (point c 0 (k+1)) ≠ n+1) :
    ∃ j ≤ n/2, c ∈ params (k+j) k := by
  have l := (cycle h).minimalPeriod_dvd
  have p := (cycle h).minimalPeriod_pos (Nat.succ_pos _)
  have b := half l e
  let j := minimalPeriod (quad c) (point c 0 (k+1)) - 1
  have m : j+1 = minimalPeriod (quad c) (point c 0 (k+1)) := Nat.sub_add_cancel p
  have v : IsPeriodicPt (quad c) (n-j) (point c 0 (k+1)) :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (by
      rw [show n-j = n+1-(j+1) by omega,m]
      exact Nat.dvd_sub l (dvd_refl _))
  refine ⟨j,by omega,(mem (by omega)).mpr ?_⟩
  have a := (mem (by omega)).mp h
  rw [equation,shifted,show n = j+(n-j) by omega,iterate_add_apply,v.eq] at a
  rw [equation,shifted]
  exact a

open scoped Classical in
@[expose] public def old (k n : ℕ) :=
  params (k-1) 0 ∪ (Finset.range (n/2+1)).biUnion (fun i ↦ params (k+i) k)

public lemma dichotomy (h : c ∈ params (k+n) k) :
    Exact k n c ∨ c ∈ old k n := by
  by_cases l : k = 0 ∨ point c 0 k ≠ 0
  · by_cases e : minimalPeriod (quad c) (point c 0 (k+1)) = n+1
    · exact Or.inl ⟨h,l,e⟩
    obtain ⟨j,b,g⟩ := shorter h e
    exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_range.mpr (by omega),g⟩))
  push Not at l
  refine Or.inr (Finset.mem_union_left _ ((mem (by omega)).mpr ?_))
  rw [at_zero,← zero_start,Nat.sub_add_cancel (show 1 ≤ k by omega)]
  exact l.2

public lemma partial_sum (k s : ℕ) :
    ∑ i ∈ Finset.range (s+1), (2:ℕ)^(k+i) ≤ 2 * 2^(k+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ,← add_assoc k s 1,pow_succ]
    omega

public theorem old_card (k n : ℕ) : (old k n).card ≤ 3*2^(k+n/2) := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [card (by omega)]
  have h : 2^(k-1) ≤ (2:ℕ)^(k+n/2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.add_le_add h Finset.card_biUnion_le).trans ?_
  simp_rw [card (Nat.le_add_right k _)]
  have := partial_sum k (n/2)
  omega

end
end MandelbrotArea.Periods.CenterCount
