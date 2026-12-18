module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Factorial coefficients for one implicit polynomial equation
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

@[expose] public def count (d : ι → ℕ) : ℕ := ∑ i, d i
@[expose] public def dot (b d : ι → ℕ) : ℕ := ∑ i, b i*d i
@[expose] public def total (b d : ι → ℕ) : ℕ := count d + dot b d
@[expose] public def denom (d : ι → ℕ) : ℝ := ∏ i, ((d i).factorial:ℝ)
@[expose] public def mon (c : ι → ℂ) (d : ι → ℕ) := ∏ i, c i ^ d i

/-- Coefficient of the m-th power of the branch with constant term one. -/
@[expose] public def coeff (m : ℕ) (b d : ι → ℕ) : ℝ :=
  if m+total b d = 0 then 1 else
    m * ((m+total b d-1).factorial:ℝ) / ((m+dot b d).factorial * denom d)

@[expose] public def term (m : ℕ) (b : ι → ℕ) (c : ι → ℂ) (d : ι → ℕ) :=
  (coeff m b d : ℂ) * mon c d

@[expose] public def series (m : ℕ) (b : ι → ℕ) (c : ι → ℂ) :=
  ∑' d, term m b c d

public lemma denom_pos (d : ι → ℕ) : 0 < denom d := by unfold denom; positivity

public lemma total_pos {d : ι → ℕ} (p : d ≠ 0) : 0 < total b d := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp p
  exact Nat.add_pos_left (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨i,Finset.mem_univ _,Nat.pos_of_ne_zero h⟩) _

@[simp] public lemma coeff_unit (b : ι → ℕ) (m : ℕ) : coeff m b 0 = 1 := by
  cases m with
  | zero => simp [coeff,total,count,dot]
  | succ m =>
    simp only [coeff,total,count,dot,denom,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
      add_zero,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.factorial_zero,Nat.cast_one,
      Finset.prod_const_one,mul_one,Nat.factorial_succ,Nat.cast_mul]
    rw [div_self (by positivity)]

@[simp] public lemma term_unit (b : ι → ℕ) (c : ι → ℂ) (m : ℕ) :
    term m b c 0 = 1 := by simp [term,mon]

public theorem series_zero (b : ι → ℕ) (c : ι → ℂ) : series 0 b c = 1 := by
  unfold series
  rw [tsum_eq_single 0,term_unit]
  intro d p
  simp [term,coeff,(total_pos (b:=b) p).ne']

public lemma coeff_nonneg (m : ℕ) (b d : ι → ℕ) : 0 ≤ coeff m b d := by
  have := denom_pos d
  unfold coeff
  split <;> positivity

public lemma coeff_explicit (b d : ι → ℕ) (p : 0 < m+total b d) :
    coeff m b d = m * ((m+total b d-1).factorial:ℝ) /
      ((m+dot b d).factorial * denom d) := ite_eq_right p.ne'

public lemma coeff_one (b d : ι → ℕ) :
    coeff 1 b d = (total b d).factorial /
      (((dot b d+1).factorial:ℝ) * denom d) := by
  simp [coeff,Nat.add_comm 1]

public lemma total_eq (b d : ι → ℕ) :
    total b d = ∑ i, (1+b i)*d i := by simp [total,count,dot,add_mul,Finset.sum_add_distrib]

public lemma denom_spec (d : ι → ℕ) :
    denom d * Nat.multinomial Finset.univ d = (count d).factorial := by
  unfold denom count
  exact_mod_cast Nat.multinomial_spec Finset.univ d

public theorem coeff_bound (m : ℕ) (b d : ι → ℕ) :
    coeff m b d ≤ (2:ℝ)^(m+total b d) * Nat.multinomial Finset.univ d := by
  let N := m+total b d
  rcases N.eq_zero_or_pos with u|u
  · rw [coeff,ite_eq_left u]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by exact_mod_cast Nat.multinomial_pos Finset.univ d)
  have hm : m ≤ N := Nat.le_add_right _ _
  have hc : count d ≤ N := by unfold N total;omega
  have p : 0 < (m+dot b d).factorial * denom d := mul_pos (by positivity) (denom_pos d)
  rw [coeff_explicit b d u,div_le_iff₀ p]
  calc
    _ ≤ (N:ℝ) * (N-1).factorial :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
    _ = (N.factorial:ℝ) := by
      exact_mod_cast (show N*(N-1).factorial=N.factorial by
        simpa [Nat.sub_add_cancel u] using (Nat.factorial_succ (N-1)).symm)
    _ = (N.choose (count d):ℝ) * Nat.multinomial Finset.univ d *
        ((m+dot b d).factorial * denom d) := by
      have t := Nat.choose_mul_factorial_mul_factorial hc
      rw [show N-count d=m+dot b d by unfold N total;omega] at t
      rw [← t,Nat.cast_mul,Nat.cast_mul,← denom_spec]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_two_pow N (count d)) (by positivity)) p.le

end
end MandelbrotArea.Lauricella
