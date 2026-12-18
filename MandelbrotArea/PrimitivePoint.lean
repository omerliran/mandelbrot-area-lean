module

public import MandelbrotArea.DoubleLimit
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Identifying the primitive point by a height gap

The explicit rational point (25/4,75/8) projects to a generator
of the torsion-free quotient. Its height after doubling is 1681.
This identifies the adjacent indices without choosing a basis.
-/

open Filter OAI.SingleFold OAI.SingleFold.EllipticModel WeierstrassCurve.Affine.Point
open scoped Topology Real

namespace MandelbrotArea.Explicit
noncomputable section

open CurveHeight (canonicalHeight canonicalHeight_nsmul)
open ValuationRank (G)
open EllipticModel (sequence)

variable {T : Type} [AddCommGroup T]
variable (f : E.Point ≃+ (Fin 1 → ℤ) × T)

public lemma lower_height {Q : E.Point} (p : ¬IsOfFinAddOrder Q) :
    7 * Real.log 2 < 8*canonicalHeight Q := by
  have v : (2:ℝ)^7 < W 2 Q := by
    exact_mod_cast (show 2^7 < W 2 Q by have := minimum Q p; omega)
  have t := (Real.log_lt_log (by norm_num) v).trans_le (error Q).1
  rw [Real.log_pow] at t
  norm_num at t
  exact t

public theorem G_cost : 8*canonicalHeight G < 12 * Real.log 2 := by
  have a := Real.log_lt_log (by norm_num : (0:ℝ)<1681)
    (show (1681:ℝ) < 2^11 by norm_num)
  rw [Real.log_pow] at a
  have b := (error G).2
  rw [W_G] at b
  norm_num at a b
  linarith

public lemma close (Q : E.Point) (k : ℕ) :
    |Real.log (W 2 (k • Q) : ℝ) - 8*canonicalHeight Q*(k:ℝ)^2| ≤ Real.log 2 := by
  have t := error (k • Q)
  rw [canonicalHeight_nsmul] at t
  exact abs_le.mpr ⟨by linarith,by linarith [Real.log_two_gt_d9]⟩

public lemma strict (p : ¬IsOfFinAddOrder (P f)) : StrictMono (sequence f 2) := by
  apply GrowthEstimate.sequence_strict (W:=sequence f 2) (fun _ ↦ W_pos _ _) (sequence_zero _ _)
    (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (a := 8*canonicalHeight (P f))
  · linarith [lower_height p,Real.log_two_gt_d9]
  · exact fun k _ ↦ close _ k

variable [Finite T]

public theorem primitive : (index f G).natAbs = 1 := by
  let k := (index f G).natAbs
  have e : sequence f 2 k = 1681 := (W_index f 2 (by decide) G).symm.trans W_G
  have p : 0 < k := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,sequence_zero] at e
    contradiction
  change k = 1
  by_contra u
  have j : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have y := (error (k • P f)).2
  change 8*canonicalHeight (k • P f) ≤ Real.log (sequence f 2 k:ℝ) + Real.log 2 at y
  rw [e,canonicalHeight_nsmul] at y
  have a := Real.log_lt_log (by norm_num : (0:ℝ)<1681)
    (show (1681:ℝ) < 2^11 by norm_num)
  rw [Real.log_pow] at a
  norm_num at y a
  have b := lower_height (P_nontorsion f)
  have v : 0 < canonicalHeight (P f) := by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) j 2)
    v.le, y, a, b, Real.log_two_gt_d9]

@[expose] public def seq (j : ℕ) := W 2 (j • G)

public lemma seq_one : seq 1 = 1681 := by rw [seq,one_smul,W_G]

omit [Finite T] in
public lemma idx_smul (Q : E.Point) (j : ℕ) :
    (index f (j • Q)).natAbs = j * (index f Q).natAbs := by
  have e : index f (j • Q) = (j:ℤ) * index f Q := by simp [index]
  rw [e,Int.natAbs_mul,Int.natAbs_natCast]

public theorem eq_seq : sequence f 2 = seq := by
  funext j
  rw [seq,W_index f 2 (by decide),idx_smul,primitive,mul_one]

end
end MandelbrotArea.Explicit
