module

public import MandelbrotArea.RimReturnChange
public import MandelbrotArea.MarkOrder
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Intervals from the critical orbit to the marked preimage
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

variable {A B L R x y : ℝ}

/-- Endpoint data for the interval between the critical orbit and the
orbit of the preimage of zero. -/
public structure Strip (t : ℝ) (q : ℕ) (z : ℂ) : Prop where
  track : Track t q
  shadow : Shadow t q z
  lower : |Q t q|^2 ≤ z.re-t
  side : ∀ i, 0 < i → i < q → |Q t q| < |realMark t z i|

namespace Strip

@[expose] public def left (t : ℝ) (z : ℂ) (i : ℕ) := min (Q t i) (realMark t z i)
@[expose] public def right (t : ℝ) (z : ℂ) (i : ℕ) := max (Q t i) (realMark t z i)
@[expose] public def band (t : ℝ) (z : ℂ) (i : ℕ) := Icc (left t z i) (right t z i)
@[expose] public def span (t : ℝ) (z : ℂ) (i : ℕ) := right t z i - left t z i

public lemma endpoints (t : ℝ) (z : ℂ) (i : ℕ) :
    Q t i ∈ band t z i ∧ realMark t z i ∈ band t z i :=
  ⟨⟨min_le_left _ _,le_max_left _ _⟩,⟨min_le_right _ _,le_max_right _ _⟩⟩

public lemma ordered (t : ℝ) (z : ℂ) (i : ℕ) : left t z i ≤ right t z i :=
  (min_le_left _ _).trans (le_max_left _ _)

public lemma span_eq (t : ℝ) (z : ℂ) (i : ℕ) :
    span t z i = |Q t i-realMark t z i| := by
  rw [span,left,right,max_sub_min_eq_abs,abs_sub_comm]

public lemma branch {p r : ℝ} (h : 0 < p*r) (a : x < |p|) (b : x < |r|) :
    x < min r p ∨ max r p < -x := by
  rcases mul_pos_iff.mp h with h|h
  · rw [abs_of_pos h.1] at a
    rw [abs_of_pos h.2] at b
    exact Or.inl (lt_min b a)
  rw [abs_of_neg h.1] at a
  rw [abs_of_neg h.2] at b
  exact Or.inr (max_lt (by linarith) (by linarith))

public theorem of_row (w : Row c q) (b : t ∈ Ico c w.record.root) (s : Shadow t q z)
    (p : |Q t q|^2 ≤ z.re-t) : Strip t q z := by
  refine ⟨w.along b,s,p,fun i e j ↦ ?_⟩
  have a := (least_mark w (i:=q-i-1) (by omega) (Ico_subset_Icc_self b))
  rw [start s w.pos,mark_step s (by omega),Nat.sub_add_cancel (by omega : 1 ≤ q-i),
    identify s (by omega),Nat.sub_sub_self j.le] at a
  exact (lt_of_le_of_lt (le_abs_self _) (sq_lt_sq.mp
    (show |Q t q|^2 < (realMark t z i)^2 by linarith only [p,a])))

variable (r : Strip t q z)
include r

public lemma start_left : left t z 1 = t ∧ right t z 1 = z.re := by
  have e := r.lower
  have l : t ≤ z.re := by linarith only [e,sq_nonneg |Q t q|]
  simp [left,right,realMark,Q,quad,l]

public lemma ends : realMark t z q = 0 := by rw [realMark,r.shadow.ends,Complex.zero_re]

public lemma sides (p : 0 < i) (l : i < q) :
    |Q t q| < left t z i ∨ right t z i < -|Q t q| := by
  refine branch (r.shadow.signs _ p l) (r.side i p l) ?_
  rcases r.track.sides p l with h|h
  · exact (h.trans_le (in_first t q i).1).trans_le (le_abs_self _)
  · exact lt_abs.mpr (Or.inr (by linarith [(in_first t q i).2]))

public lemma signs (p : 0 < i) (l : i < q) : 0 < left t z i ∨ right t z i < 0 := by
  rcases r.sides p l with h|h
  · exact Or.inl ((abs_nonneg _).trans_lt h)
  exact Or.inr (h.trans_le (neg_nonpos.mpr (abs_nonneg _)))

end Strip

end Inverse

end
end MandelbrotArea.Rigidity.Segment
