module

public import MandelbrotArea.ThetaValues
public import MandelbrotArea.NormalizerLoss
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An unavoidable first moment for the specified polynomial

The odd channel uses an upper pi estimate. Its lower error bound
persists under both truncations, the maximum over past samples
and the addition of nonnegative coefficients.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open ArithmeticTerm PureZeta MeasureTheory Periods
variable {j n : ℕ}

public lemma interval_loss (u : j < n) :
    1/100 ≤ (n:ℝ) * (volume.real M/π - volume.real M/mass upperPi j) := by
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have b : 0 < (n:ℝ) := by linarith
  have c : 1 ≤ volume.real M := in_lower.trans
    (measureReal_mono all_subset Interior.finite_M)
  have s := div_le_div_of_nonneg_left (zero_le_one.trans c)
    (by positivity) (slack u)
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left s _) b.le)
  have e : volume.real M/π - volume.real M/(π + 1/(6*(n:ℝ))) =
      volume.real M/(6*n*π^2+π) := by field_simp; ring
  rw [e,← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
  have d : π^2 ≤ 16 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
  nlinarith only [mul_le_mul_of_nonneg_left d b.le,Real.pi_lt_four,p,
    mul_le_mul_of_nonneg_left c b.le]

public lemma reduced_loss (u : j < n) :
    1/100 ≤ (n:ℝ) * (16 - 4*volume.real M - F 1 - 1 - mass (reduce oddInput 1) j) := by
  by_cases a : 130*4^j ≤ oddRaw j
  · have e : mass (reduce oddInput 1) j = mass oddRaw j - 130 := by
      have h : reduce oddInput 1 j = oddRaw j - 130*4^j := by
        unfold oddInput reduce
        omega
      rw [mass,h,Nat.cast_sub a,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
        sub_div,mul_div_cancel_right₀ _ (by positivity)]
      rfl
    rw [e]
    apply (interval_loss u).trans
    exact mul_le_mul_of_nonneg_left (by linarith [odd_bound j,odd_identity]) (by positivity)
  have e : reduce oddInput 1 j = 0 := by
    unfold oddInput reduce
    omega
  have y : F 1 ≤ 1 :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (show 0 ≤ π * (1 - F 1) by rw [← area_endpoint]; exact measureReal_nonneg) Real.pi_pos)
  rw [mass,e,Nat.cast_zero,zero_div]
  have m : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith [area_lt]

public theorem odd_slow :
    ¬ Summable (momentCost (extra (reduce oddInput 1)) 1) := by
  intro h
  have a := odd_below.subtract 1 (by simpa using combined_positive)
  push_cast at a
  have v := vanishing_cost (increments a.limit a.bound) h
  apply (show (0:ℝ) < 1/100 by norm_num).not_ge
  apply ge_of_tendsto v
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨j,k,e⟩ := attained (reduce oddInput 1) hn
  rw [pow_one,increments_tail,e]
  exact reduced_loss k

public theorem slow : ¬ Summable (momentCost (multiplex grids) 1) := by
  intro h
  apply odd_slow
  have u : Injective (fun k : ℕ ↦ k*4+(1:Fin 4).val+3) := by
    intro x y e
    dsimp only at e
    omega
  refine (h.comp_injective u).of_nonneg_of_le (fun n ↦ by unfold momentCost ArithmeticTerm.jump; positivity) ?_
  intro k
  simp only [comp_apply,momentCost,pow_one,ArithmeticTerm.jump,multiplex_eq,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  have e : (4:ℝ)^(k*4+(1:Fin 4).val+3+1) =
      4^(3*k+(1:Fin 4).val+2)*4^(k+1)*4 := by
    rw [← pow_add,← pow_succ]
    congr 1
    omega
  rw [e]
  have t : (extra (reduce oddInput 1) k:ℝ) ≤ digits (grids 1) k := by
    exact_mod_cast (show extra (reduce oddInput 1) k ≤ digits (grids 1) k from
      Nat.le_add_right _ _)
  have r : (k:ℝ)*4 ≤ ((k*4+(1:Fin 4).val+3:ℕ):ℝ) := by
    exact_mod_cast (show k*4 ≤ k*4+(1:Fin 4).val+3 by omega)
  field_simp
  nlinarith only [mul_le_mul r t (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

end
end MandelbrotArea.LatticeTheta
