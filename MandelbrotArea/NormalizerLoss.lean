module

public import MandelbrotArea.DirectValues
public import MandelbrotArea.SlowIncrements
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A lower error bound for the upper mesh

The error in the upper mesh for pi survives the best-so-far
operation. Consequently no one of these four normalizations can
have a finite first mesh moment.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section


open ArithmeticTerm

public lemma narrow : ∀ n, π ≤ totalPi n + (5/6)*tailPi n := by
  have a : Antitone (fun n ↦ totalPi n + (5/6)*tailPi n) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    simp only [totalPi,tailPi,Finset.sum_range_succ,amount_eq,Nat.cast_succ]
    rw [add_assoc,add_le_add_iff_left]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have e := totalPi_limit.add (tailPi_limit.const_mul (5/6))
  rw [mul_zero,add_zero] at e
  exact a.le_of_tendsto e

public lemma slack {n j : ℕ} (v : j < n) :
    π + 1/(6*(n:ℝ)) ≤ mass upperPi j := by
  have a : (j:ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n from v)
  have z : 1/(6*(n:ℝ)) ≤ tailPi j/6 := by
    unfold tailPi
    have p : (0:ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) j]
    field_simp
    linarith
  refine le_trans (b := totalPi j + tailPi j) (by linarith [narrow j]) ?_
  rw [mass,upperPi,le_div_iff₀ (by positivity),add_mul,Nat.cast_add,Nat.cast_add,
    Nat.cast_add,Nat.cast_one]
  exact add_le_add (approx_low j).2 (approx_tail j).1

variable {f : ℕ → ℕ} {S : ℝ}

public lemma naive_bound (h : Below f S) (n : ℕ) :
    mass (byPi (byPi (byPi (byPi (fun n ↦ 16384*f n))))) n ≤
      (16384*S/π^4) * π / mass upperPi n := by
  have u := (h.times 16384).divide.divide.divide.bound n
  refine (divide_bounds _ _).1.trans (div_le_div_of_nonneg_right ?_ (mass_pos _ _))
  refine u.trans_eq ?_
  push_cast
  field_simp

public lemma gap_one (h : Below f S) (k : 1/64 ≤ S) {n j : ℕ} (v : j < n) :
    (16384*S/π^4-1)/25 ≤ (n:ℝ)*(16384*S/π^4-1-mass (rescaled f) j) := by
  let t := 16384*S/π^4
  have a : 1 < t := by
    unfold t
    rw [lt_div_iff₀ (by positivity)]
    linarith [pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by decide : 4 ≠ 0)]
  let u := byPi (byPi (byPi (byPi (fun n ↦ 16384*f n))))
  have m : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have p : (0:ℝ) < n := by linarith
  change (t-1)/25 ≤ (n:ℝ)*(t-1-mass (reduce u 1) j)
  by_cases b : 1*4^j ≤ u j
  · have z : mass (reduce u 1) j = mass u j - 1 := by
      rw [mass,reduce,Nat.cast_sub b,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,
        Nat.cast_ofNat,sub_div,mul_div_cancel_right₀ _ (by positivity)]
      rfl
    rw [z,sub_sub_sub_cancel_right]
    have y : mass u j ≤ t*π/(π+1/(6*(n:ℝ))) :=
      (naive_bound h j).trans (div_le_div_of_nonneg_left
        (mul_nonneg (by linarith) Real.pi_pos.le) (by positivity) (slack v))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left y t) p.le)
    have w : (t-1)/25 ≤ t/25 := by linarith
    apply w.trans
    have e : t - t*π/(π+1/(6*(n:ℝ))) = t/(6*n*π+1) := by
      field_simp
      ring
    rw [e,← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 6*(n:ℝ)*π+1 ≤ n*25 by nlinarith [Real.pi_lt_four]) (show 0 ≤ t by linarith)]
  rw [mass,reduce,Nat.sub_eq_zero_of_le (le_of_not_ge b),Nat.cast_zero,zero_div]
  nlinarith

public theorem first_slow (h : Below f S) (k : 1/64 ≤ S) :
    ¬Summable (momentCost (ArithmeticTerm.extra (rescaled f)) 1) := by
  intro b
  have t := vanishing_cost (h.series k) b
  have a : 1 < 16384*S/π^4 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [pow_lt_pow_left₀ Real.pi_lt_four Real.pi_pos.le (by decide : 4 ≠ 0)]
  apply (show 0 < (16384*S/π^4-1)/25 by linarith).not_ge
  apply ge_of_tendsto t
  filter_upwards [eventually_gt_atTop 0] with n p
  rw [increments_tail,pow_one]
  obtain ⟨j,v,e⟩ := attained (rescaled f) p
  rw [e]
  exact gap_one h k v

end
end MandelbrotArea.PureZeta
