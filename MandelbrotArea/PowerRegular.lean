module

public import MandelbrotArea.PeriodicIndex
public import MandelbrotArea.MultiplierProjection
public import MandelbrotArea.ShortCover
public import MandelbrotArea.TracePoles
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The finite exceptional set for inverse multiplier power sums

A parameter is excluded for an iterate if the iterate has a multiple
fixed point or the critical orbit has already returned to zero.
-/

open Set Filter Function Metric Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open NeutralCycle

@[expose] public def forbidden (m : ℕ) : Set ℂ :=
  {c | equation m 1 c = 0} ∪ ↑(candidates m)

public theorem forbidden_finite (p : 0 < m) : (forbidden m).Finite := by
  refine Set.Finite.union ?_ (Finset.finite_toSet _)
  have t : IsCompact {c | equation m 1 c = 0} := by
    refine (isCompact_closedBall (0:ℂ) 6).of_isClosed_subset
      (isClosed_eq (continuous_iff_continuousAt.mpr (fun c ↦ (entire m 1 c).continuousAt))
        continuous_const) ?_
    intro c h
    obtain ⟨z,e,k⟩ := (equation_iff p).mp h
    simpa only [mem_closedBall,dist_zero_right] using
      Dirichlet.parameter_norm p e (by rw [k,norm_one]; norm_num)
  apply t.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro c u
  obtain ⟨s,h,o,y⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (isolated p norm_one c))
  refine ⟨s,o,Set.ext fun z ↦ ⟨fun d ↦ ?_,fun d ↦ ?_⟩⟩
  · exact not_not.mp fun w ↦ h d.1 w d.2
  · rw [mem_singleton_iff] at d
    subst z
    exact ⟨y,u⟩

public lemma permitted (s : Repelling c) (p : 0 < m) : c ∉ forbidden m := by
  rintro (u|u)
  · obtain ⟨z,e,h⟩ := (equation_iff p).mp u
    have l := s _ p _ e
    rw [h,norm_one] at l
    exact lt_irrefl _ l
  · obtain ⟨j,_,e⟩ := candidate_iff.mp u
    exact nonreturn s j e

public lemma regular_mul (p : 0 < m) (a : c ∉ forbidden m) (b : z ∈ fixed c m) :
    mulAt c z m ≠ 1 := fun e ↦ a (.inl ((equation_iff p).mpr
      ⟨z,(state _ _ _).1.trans ((fixed_iff p).mp b),e⟩))

public lemma zero_cycle (p : 0 < m) (b : z ∈ fixed c m) (e : mulAt c z m = 0) :
    (quad c)^[m] 0 = 0 := by
  obtain _|m := m
  · omega
  obtain ⟨i,_,v,_⟩ := hit_zero m e
  have t : IsPeriodicPt (quad c) (m+1) z := (fixed_iff p).mp b
  rw [← v]
  exact (t.apply_iterate i).eq

public lemma nz_mul (p : 0 < m) (a : c ∉ forbidden m) (b : z ∈ fixed c m) :
    mulAt c z m ≠ 0 := by
  intro e
  have l := zero_cycle p b e
  obtain _|m := m
  · omega
  rw [zero_start] at l
  exact a (.inr (candidate_iff.mpr ⟨_,m.lt_succ_self,l⟩))

public lemma period_count (c : ℂ) (p : 0 < m) :
    (periodPoly c m).roots.card = 2^m := by
  have d (n : ℕ) : (iteratePoly c n).natDegree = 2^n := by
    induction n with
    | zero => simp [iteratePoly]
    | succ n ih =>
      have e : (C c).natDegree < (iteratePoly c n ^ 2).natDegree := by
        rw [natDegree_C,natDegree_pow,ih]
        positivity
      rw [iteratePoly,natDegree_add_eq_left_of_natDegree_lt e,natDegree_pow,ih,pow_succ']
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    periodPoly,natDegree_sub_eq_left_of_natDegree_lt,d]
  rw [natDegree_X,d]
  exact one_lt_pow₀ (by decide) p.ne'

public lemma card_max (c : ℂ) (p : 0 < m) : (fixed c m).card ≤ 2^m :=
  (Multiset.toFinset_card_le _).trans_eq (period_count c p)

public lemma card_regular (p : 0 < m) (a : c ∉ forbidden m) :
    (fixed c m).card = 2^m := by
  refine (Multiset.toFinset_card_of_nodup ?_).trans (period_count c p)
  apply nodup_roots
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro z
  simp only [coe_aeval_eq_eval,period_value,period_derivative,ne_eq,sub_eq_zero]
  exact or_iff_not_imp_left.mpr fun d ↦ regular_mul p a ((fixed_iff p).mpr (not_not.mp d))

end
end MandelbrotArea.Periods.Susceptibility
