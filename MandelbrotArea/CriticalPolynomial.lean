module

public import MandelbrotArea.MotionSpectrum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The reversed polynomial of the critical relation

At zero this is the dynamical derivative up to a factor of two. At
one it is the parameter derivative of the relation. Holomorphic motion
excludes zeros in the open unit disk.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Transverse

@[expose] public def B (c z : ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => 2 * critical i c * B c z i + z^(i+1)

@[expose] public def relation (c : ℂ) (n m : ℕ) (z : ℂ) :=
  B c z n + z^(n-m)*B c z m

variable {c z : ℂ} {n m i : ℕ}

public lemma B_continuous (c : ℂ) (i : ℕ) : Continuous (fun z ↦ B c z i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    simp only [B]
    exact (continuous_const.mul ih).add (continuous_id.pow _)

public lemma relation_continuous (c : ℂ) (n m : ℕ) :
    Continuous (relation c n m) :=
  (B_continuous c n).add ((continuous_id.pow _).mul (B_continuous c m))

public lemma B_zero (c : ℂ) (i : ℕ) : B c 0 i = dyn c i := by
  induction i with
  | zero => simp [B,dyn,orbit]
  | succ i ih => rw [B,dyn_succ,ih,zero_pow (Nat.succ_ne_zero _),add_zero]

public lemma B_one (c : ℂ) (i : ℕ) : B c 1 i = deriv (critical i) c := by
  induction i with
  | zero => simp [B,critical]
  | succ i ih => rw [B,param_succ,ih,one_pow]

public lemma relation_one (c : ℂ) (n m : ℕ) :
    relation c n m 1 = deriv (critical n) c + deriv (critical m) c := by
  rw [relation,one_pow,one_mul,B_one,B_one]

public lemma reverse (p : z ≠ 0) (c : ℂ) (i : ℕ) :
    B c z i = z^i*vector c z⁻¹ i := by
  induction i with
  | zero => simp [B,vector]
  | succ i ih =>
    rw [B,ih,vector,pow_succ]
    field_simp

public lemma B_sum (d : dyn c n ≠ 0) (z : ℂ) :
    B c z n = dyn c n * ∑ i ∈ Finset.range (n+1), z^i / dyn c i := by
  induction n with
  | zero => simp [B,dyn,orbit]
  | succ n ih =>
    rw [B,ih (Return.dyn_before d (Nat.le_succ _)),Finset.sum_range_succ _ (n+1),mul_add,
      mul_div_cancel₀ _ d,dyn_succ]
    ring

namespace Post
variable (p : Post c n m)
include p

public lemma at_zero :
    relation c n m 0 = dyn c n ∨ relation c n m 0 = 2*dyn c n := by
  rcases p.order.lt_or_eq with h|h
  · left; rw [relation,zero_pow (by omega : n-m ≠ 0),zero_mul,add_zero,B_zero]
  · right; rw [h,relation,Nat.sub_self,pow_zero,one_mul,B_zero,two_mul]

public theorem nonvanishing (h : ‖z‖ < 1) : relation c n m z ≠ 0 := by
  by_cases e : z = 0
  · have d := dyn_before_return p.early
    rcases p.at_zero with a|a
    · rwa [e,a]
    · rw [e,a]; exact mul_ne_zero two_ne_zero d
  have a : 1 < ‖z⁻¹‖ := by rw [norm_inv]; exact one_lt_inv₀ (norm_pos_iff.mpr e) |>.mpr h
  rw [relation,reverse e,reverse e,← mul_assoc,← pow_add,Nat.sub_add_cancel p.order,← mul_add]
  exact mul_ne_zero (pow_ne_zero n e) (fun u ↦ p.no_expansion a (eq_neg_of_add_eq_zero_left u))

public theorem no_zero_sum (h : ‖z‖ < 1) :
    (∑ i ∈ Finset.range (n+1), z^i / dyn c i) +
      z^(n-m)*dyn c m / dyn c n * (∑ i ∈ Finset.range (m+1), z^i / dyn c i) ≠ 0 := by
  intro e
  apply p.nonvanishing h
  have d := dyn_before_return p.early
  rw [relation,B_sum d,B_sum (Return.dyn_before d p.order)]
  field_simp at e
  linear_combination e

end Post

end Transverse

end
end MandelbrotArea.Periods.Renorm
