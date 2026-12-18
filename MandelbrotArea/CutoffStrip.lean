module

public import MandelbrotArea.MultiplierAccess
public import MandelbrotArea.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The multiplier cutoff forced by a grid certificate

A cell certified using an iterate of order at most n can only meet
a component of period p where the squared multiplier has nth power
less than 4 to the power −p.
-/

open Filter Set Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Grid
noncomputable section


variable {c z w : ℂ} {n p q : ℕ}

private lemma power_attracts (a : Attracts c z p) (h : 0 < q) :
    Attracts c z (p*q) ∧ (orbit c z (p*q)).2 = (orbit c z p).2 ^ q := by
  have d := (state _ _ _).2.iterate _ a.fix q
  rw [← iterate_mul] at d
  refine ⟨⟨Nat.mul_pos a.pos h,?_,_,d,?_⟩,(state _ _ _).2.unique d⟩
  · rw [iterate_mul,iterate_fixed a.fix]
  obtain ⟨_,dv,b⟩ := a.derivative
  rw [norm_pow,(state _ _ _).2.unique dv]
  exact pow_lt_one₀ (norm_nonneg _) b h.ne'

public lemma common_multiplier (a : Attracts c z p) (b : Attracts c w q) :
    (orbit c z p).2 ^ q = (orbit c w q).2 ^ p := by
  obtain ⟨u,e⟩ := power_attracts a b.pos
  obtain ⟨v,f⟩ := power_attracts b a.pos
  rw [mul_comm q p] at v f
  rw [← e,← f]
  generalize h : p*q = k at u v ⊢
  cases k with
  | zero => exact (Nat.ne_of_gt u.pos rfl).elim
  | succ k => exact same_multiplier u v

public lemma cutoff (h : c ∈ region n (selected n)) :
    ∃ q ≤ n, ∃ w, Attracts c w q ∧ ‖(orbit c w q).2‖ < 1/2 := by
  obtain ⟨k,hk,hit⟩ := mem_iUnion₂.mp h
  obtain ⟨_,q,l,_,_,j,_,pass⟩ := (selected_iff n k).mp hk
  obtain ⟨w,e,u⟩ := passes_window (mesh_pos j) (cell_radius hit) pass
  have pos : 0 < q := by
    by_contra! v
    norm_num [Nat.eq_zero_of_le_zero v,orbit] at u
  exact ⟨q,l,w,⟨pos,(state _ _ _).1.symm.trans e,_,(state _ _ _).2,u.trans (by norm_num)⟩, u⟩

public theorem strip (h : c ∈ region n (selected n)) (a : Attracts c z p) :
    (‖(orbit c z p).2‖^2)^n < ((1:ℝ)/4)^p := by
  obtain ⟨q,l,w,b,m⟩ := cutoff h
  obtain ⟨_,d,t⟩ := a.derivative
  rw [← (state _ _ _).2.unique d] at t
  refine (pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) t.le) l).trans_lt ?_
  rw [← pow_mul,mul_comm,pow_mul,← norm_pow,common_multiplier a b,norm_pow,← pow_mul,
    mul_comm,pow_mul]
  exact pow_lt_pow_left₀ (by nlinarith [norm_nonneg (orbit c w q).2]) (sq_nonneg _) a.pos.ne'

public theorem inner_radius (h : c ∈ region n (selected n)) (a : Attracts c z p)
    {x : ℝ} (hx : 0 ≤ x) (l : 1/4 ≤ x^n) : ‖(orbit c z p).2‖^2 < x^p := by
  by_contra! e
  have u := pow_le_pow_left₀ (pow_nonneg hx _) e n
  rw [← pow_mul,mul_comm,pow_mul] at u
  exact (strip h a).not_ge ((pow_le_pow_left₀ (by norm_num) l p).trans u)

end
end MandelbrotArea.Periods.Grid
