module

public import MandelbrotArea.LauricellaStep
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The recurrence for the sums
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable (e : Small b c)

public lemma piece_support [DecidableEq ι] (m : ℕ) (i : ι) :
    support (piece m b c i) ⊆ range (bump i) := by
  intro d h
  apply bump_range
  intro p
  exact h (by simp [piece,p])

include e in
public lemma Small.piece_summable (m : ℕ) (i : ι) : Summable (piece m b c i) := by
  classical
  rw [← (bump_inj i).summable_iff (fun d h ↦ by
    by_contra p
    exact h (piece_support m i (a:=d) (b:=b) (c:=c) p))]
  simp only [comp_def,piece_bump]
  exact (e.summable _).mul_left _

public lemma sum_piece (m : ℕ) (i : ι) :
    ∑' d, piece m b c i d = c i * series (m+1+b i) b c := by
  classical
  rw [← (bump_inj i).tsum_eq (piece_support m i)]
  simp only [piece_bump,tsum_mul_left,series]

include e in
public theorem Small.recurrence (m : ℕ) :
    series (m+1) b c - series m b c = ∑ i, c i * series (m+1+b i) b c := by
  unfold series
  rw [← (e.summable (m+1)).tsum_sub (e.summable m)]
  simp only [term_diff]
  rw [Summable.tsum_finsetSum (fun i _ ↦ e.piece_summable m i)]
  exact Finset.sum_congr rfl fun i _ ↦ sum_piece m i

end
end MandelbrotArea.Lauricella
