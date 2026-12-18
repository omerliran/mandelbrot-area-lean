module

public import MandelbrotArea.RadialResolvent
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The Taylor coefficients of the Lambert cancellation

The Fourier table gives the Taylor expansion inside the disk. Absolute
summability justifies both orders of summation.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


variable {z : ℂ}

public lemma signed_multiple {q : ℕ} (p : 0 < q) (k : ℕ) :
    signedArea (q*k) q = (-1:ℝ)^k * area q := by
  rw [signedArea,ite_eq_left (dvd_mul_right q k)]
  simp only [mul_comm 2 q,Nat.mul_dvd_mul_iff_left p]
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow,ite_eq_left (even_iff_two_dvd.mp h),one_mul]
  rw [h.neg_one_pow,ite_eq_right h.not_two_dvd_nat,neg_one_mul]

@[expose] public def row (z : ℂ) (q i : ℕ) : ℂ :=
  if i = 0 then 0 else -2 * (signedArea i q:ℂ) * z^i

public lemma row_hasSum (u : ‖z‖ < 1) (q : ℕ) : HasSum (row z q) (piece q z) := by
  rcases q.eq_zero_or_pos with rfl|p
  · have e : row z 0 = fun _ ↦ 0 := by funext i; simp [row,signedArea,area,layer_zero]
    simp [e,piece,area,layer_zero]
  let f := fun k ↦ q*(k+1)
  have b : Injective f := fun _ _ h ↦ Nat.succ.inj (Nat.mul_left_cancel p h)
  have r (i : ℕ) (e : i ∉ Set.range f) : row z q i = 0 := by
    by_cases d : i = 0
    · simp [row,d]
    have nd : ¬ q ∣ i := by
      rintro ⟨k,rfl⟩
      cases k with
      | zero => simp at d
      | succ k => exact e ⟨k,rfl⟩
    simp [row,signedArea,nd]
  apply (b.hasSum_iff r).mp
  have l : ‖-(z^q)‖ < 1 := by
    rw [norm_neg,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) u p.ne'
  have t := (hasSum_geometric_of_norm_lt_one l).mul_left ((area q:ℂ) * (2*z^q))
  rw [sub_neg_eq_add,mul_assoc,← div_eq_mul_inv] at t
  apply t.congr_fun
  intro k
  rw [comp_apply,row,ite_eq_right (show f k ≠ 0 from (Nat.mul_pos p (Nat.succ_pos k)).ne')]
  dsimp only [f]
  rw [signed_multiple p,pow_mul,pow_succ,pow_succ,neg_pow]
  push_cast
  ring

public lemma row_summable (u : ‖z‖ < 1) : Summable (uncurry (row z)) := by
  have t := summable_mul_of_summable_norm ((area_sum.mul_left 2).norm)
    (summable_geometric_of_lt_one (norm_nonneg z) u).norm
  apply Summable.of_norm_bounded t
  rintro ⟨q,i⟩
  dsimp only [uncurry,row]
  split
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (area_nonneg _)) (by positivity)
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,norm_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (signed_bound _ _) (by positivity))
    (by positivity)

public lemma table_zero : table 0 = 0 := by simp [table]

public lemma column (z : ℂ) (i : ℕ) : ∑' q, row z q i = (table i:ℂ) * z^i := by
  rcases i.eq_zero_or_pos with rfl|p
  · simp [row,table_zero]
  rw [← table_correct p,frequency,moment_formula,Complex.ofReal_tsum,← tsum_mul_left,
    ← tsum_mul_right]
  exact tsum_congr fun q ↦ by rw [row,ite_eq_right p.ne']

public theorem B_series (u : ‖z‖ < 1) : HasSum (fun i ↦ (table i:ℂ) * z^i) (B z) := by
  have t := (row_summable u).prod_symm.prod
  change Summable (fun i ↦ ∑' q, row z q i) at t
  have e := (row_summable u).tsum_comm
  simp_rw [column,fun q ↦ (row_hasSum u q).tsum_eq] at e
  simp_rw [column] at t
  exact t.hasSum_iff.mpr e

end
end MandelbrotArea.Periods.Resolvent
