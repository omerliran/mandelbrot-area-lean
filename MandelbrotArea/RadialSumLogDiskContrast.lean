module

public import MandelbrotArea.RadialSumLogDiskJensen
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Counting attracting points with two fixed circles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
open Susceptibility

/-- Difference of log means at two fixed radii, independent of the iterate. -/
@[expose] public def contrast (n : ℕ) (c : ℂ) :=
  circle n 1 c - circle n (Real.exp (-1)) c

@[expose] public def clip (x : ℝ) :=
  Real.log (max 1 x) - Real.log (max (Real.exp (-1)) x)

public lemma inner_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

public lemma clip_outside (hx : 1 ≤ x) : clip x = 0 := by
  rw [clip,max_eq_right hx,max_eq_right (inner_lt.le.trans hx),sub_self]

public lemma clip_inside (hx : x ≤ Real.exp (-1)) : clip x = 1 := by
  rw [clip,max_eq_left (hx.trans inner_lt.le),max_eq_left hx,Real.log_one,Real.log_exp]
  norm_num

public lemma clip_range (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 := by
  rcases le_total 1 x with h|h
  · simp [clip_outside h]
  rcases le_total x (Real.exp (-1)) with e|e
  · simp [clip_inside e]
  have t := Real.log_le_log (Real.exp_pos (-1)) e
  rw [Real.log_exp] at t
  have u := Real.log_nonpos ((Real.exp_pos _).le.trans e) h
  rw [clip,max_eq_left h,max_eq_right e,Real.log_one]
  exact ⟨by linarith,by linarith⟩

@[expose] public def sinks (c : ℂ) (n : ℕ) :=
  (periodPoly c n).roots.filter (fun z ↦ ‖mulAt c z n‖ < 1)

public theorem simple_sinks (c : ℂ) (n : ℕ) : (sinks c n).Nodup := by
  refine Multiset.nodup_iff_count_le_one.mpr fun z ↦ ?_
  rw [sinks,Multiset.count_filter,Polynomial.count_roots]
  split_ifs with h
  · by_contra! t
    have d := Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity t
    rw [iterate_one,Polynomial.IsRoot.def,period_derivative,sub_eq_zero] at d
    rw [d,norm_one] at h
    exact lt_irrefl _ h
  exact Nat.zero_le _

public lemma sinks_iff (u : 0 < n) : z ∈ (sinks c n).toFinset ↔ Attracts c z n := by
  rw [Multiset.mem_toFinset,sinks,Multiset.mem_filter,← Multiset.mem_toFinset]
  change z ∈ fixed c n ∧ _ ↔ _
  rw [fixed_iff u]
  exact ⟨fun e ↦ ⟨u,e.1,_,(state _ _ _).2,e.2⟩,fun e ↦ ⟨e.fix,mulAt_small e⟩⟩

/-- Neutral or repelling points, including multiple roots, contribute zero. -/
public theorem contrast_sum (h : 0 < n) (c : ℂ) :
    contrast n c = ∑ z ∈ (sinks c n).toFinset, clip ‖mulAt c z n‖ := by
  rw [contrast,circle_value h zero_lt_one,circle_value h (Real.exp_pos _),
    ← Multiset.sum_map_sub,Finset.sum,Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (simple_sinks c n)]
  let t := (periodPoly c n).roots.filter (fun z ↦ ¬‖mulAt c z n‖ < 1)
  have e : sinks c n + t = (periodPoly c n).roots := Multiset.filter_add_not _ _
  conv_lhs => rw [← e,Multiset.map_add,Multiset.sum_add]
  apply add_eq_left.mpr
  apply Multiset.sum_eq_zero
  intro x v
  obtain ⟨z,a,rfl⟩ := Multiset.mem_map.mp v
  exact clip_outside (le_of_not_gt (Multiset.mem_filter.mp a).2)

end
end MandelbrotArea.Periods.RadialSum.LogDisk
