module

public import MandelbrotArea.PrimitivePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Explicit square tests and growth constants

The exponent cutoff uses one integer sequence, Hₙ = height(2nG).
The window multiplier 128 separates the square from both neighbors.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

open ValuationRank (G)
open GrowthEstimate
open CurveHeight (canonicalHeight)

public lemma seq_pos (j : ℕ) : 0 < seq j := W_pos _ _

private lemma approx (j : ℕ) (_ : 1 ≤ j) :
    |Real.log (seq j:ℝ) - 8*canonicalHeight G*(j:ℝ)^2| ≤ Real.log 2 := close G j

private lemma a_lower : 4 < 8*canonicalHeight G := by
  linarith [lower_height ValuationRank.G_nontorsion,Real.log_two_gt_d9]

private lemma a_pos : 0 < 8*canonicalHeight G := by linarith [a_lower]

public lemma seq_strict : StrictMono seq := by
  have l : seq 0 = 1 := by rw [seq,zero_nsmul,W,nsmul_zero]; rfl
  exact sequence_strict seq_pos l (Real.log_nonneg (by norm_num))
    (by linarith [a_lower,Real.log_two_lt_d9]) approx

public theorem window {k r : ℕ} (p : 1 ≤ k) (q : 1 ≤ r) :
    (seq (2*k)*seq r*1681 ≤ 128*(seq k^2*seq (r+1)) ∧
      seq k^2*seq (r+1) ≤ 128*(seq (2*k)*seq r*1681)) ↔ r = k^2 := by
  have e : Real.log (128:ℕ) = 7*Real.log 2 := by
    rw [show (128:ℕ) = 2^7 from rfl,Nat.cast_pow,Real.log_pow]
    norm_num
  rw [← seq_one]
  apply HeightWindow.square_window seq_pos approx (Real.log_nonneg (by norm_num))
    (by norm_num) _ _ p q
  · linarith [Real.log_two_gt_d9]
  · linarith [lower_height ValuationRank.G_nontorsion,Real.log_two_gt_d9]

@[expose] public def Brackets (u k : ℕ) :=
  1 ≤ k ∧ seq k ≤ u+1681 ∧ u+1681 < seq (k+1)

public instance (u : ℕ) : DecidablePred (Brackets u) := fun _ ↦ by
  unfold Brackets
  infer_instance

public theorem locate (u : ℕ) : ∃! k, Brackets u k := by
  unfold Brackets
  rw [← seq_one]
  exact bracket_unique seq_strict (sequence_unbounded seq_pos a_pos approx) u

/-- The least k with enough height. Its specification is a finite pair of
inequalities because consecutive points differ by the fixed point 2G. -/
@[expose] public def rankAt (u : ℕ) : ℕ :=
  Nat.find (locate u).exists

public lemma rankAt_iff {k u : ℕ} : Brackets u k ↔ k = rankAt u :=
  ⟨fun h ↦ (locate u).unique h (Nat.find_spec (locate u).exists),
    fun e ↦ e ▸ (Nat.find_spec (locate u).exists)⟩

@[expose] public def cutoff (u : ℕ) : ℕ := seq (rankAt u ^ 2)

private lemma small_log {u : ℕ} (h : 1681 ≤ u) :
    (9/(8*canonicalHeight G)+1)*Real.log u < u := by
  have p : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have b : 9/(8*canonicalHeight G)+1 ≤ 4 := by
    rw [← le_sub_iff_add_le,div_le_iff₀ a_pos]
    linarith [a_lower]
  have e : 4 * Real.log u < u := by
    have v := Real.log_le_sub_one_of_pos (show (0:ℝ) < u/8 by positivity)
    rw [Real.log_div p.ne' (by norm_num),show (8:ℝ) = 2^3 by norm_num,Real.log_pow] at v
    norm_num at v
    have r : (1681:ℝ) ≤ u := by exact_mod_cast h
    linarith only [r,v,Real.log_two_lt_d9]
  exact (mul_le_mul_of_nonneg_right b (Real.log_natCast_nonneg u)).trans_lt e

public theorem cutoff_bounds (u : ℕ) (h : 1681 ≤ u) :
    (1/1200)*(Real.log (u:ℝ))^2 < Real.log (cutoff u:ℝ) ∧
      Real.log (cutoff u:ℝ) < (u:ℝ)*Real.log u := by
  have d : 9*Real.log 2 < Real.log u := by
    have l := Real.log_lt_log (by norm_num : (0:ℝ)<2^9)
      (show (2:ℝ)^9 < u by exact_mod_cast (show 2^9 < u by omega))
    rw [Real.log_pow] at l
    norm_num at l
    exact l
  have v := rankAt_iff.mpr (rfl : rankAt u = _)
  unfold Brackets at v
  rw [← seq_one] at v
  unfold cutoff
  constructor
  · have w : 1/1200 ≤ 1/(128*(8*canonicalHeight G)) :=
      one_div_le_one_div_of_le (by have := a_pos; positivity)
        (by linarith [G_cost,Real.log_two_lt_d9])
    exact (mul_le_mul_of_nonneg_right w (sq_nonneg _)).trans_lt (output_lower seq_pos
      a_pos (Real.log_nonneg (by norm_num)) approx v.1 v.2 (by omega) d)
  · have a := output_upper_log seq_pos a_pos (Real.log_nonneg (by norm_num)) approx
      v.1 v.2 (by omega) (by rw [seq_one]; exact h) (by linarith [Real.log_two_gt_d9])
        (by linarith [Real.log_two_gt_d9])
    exact a.trans_lt (by
      rw [sq,← mul_assoc]
      exact mul_lt_mul_of_pos_right (small_log h) (by linarith [Real.log_two_gt_d9]))

end
end MandelbrotArea.Explicit
