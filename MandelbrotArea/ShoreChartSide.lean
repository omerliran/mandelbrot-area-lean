module

public import MandelbrotArea.ShoreChartBasic
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Disjoint intervals at a common endpoint
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {l r α β s : ℝ}

private lemma ordered_intervals (p : l < r) (q : α < β)
    (d : Disjoint (Ioo l r) (Ioo α β)) : r ≤ α ∨ β ≤ l := by
  simpa only [Ioo_disjoint_Ioo,min_le_iff,le_max_iff,not_le.mpr p,not_le.mpr q,
    false_or,or_false] using d.symm

/-- A common point of the two closed intervals has a punctured
neighborhood covered by the two open intervals. -/
public theorem interval_sides (p : l < r) (q : α < β) (d : Disjoint (Ioo l r) (Ioo α β))
    (i : s ∈ Icc l r) (j : s ∈ Icc α β) :
    ∀ᶠ t in 𝓝 s, t = s ∨ t ∈ Ioo l r ∨ t ∈ Ioo α β := by
  rcases ordered_intervals p q d with h|h
  · have a := h.trans j.1
    have b := i.2.trans h
    filter_upwards [Ioo_mem_nhds (p.trans_le a) (b.trans_lt q)] with t v
    rcases lt_trichotomy t s with k|k|k
    · exact Or.inr (Or.inl ⟨v.1,k.trans_le i.2⟩)
    · exact Or.inl k
    exact Or.inr (Or.inr ⟨j.1.trans_lt k,v.2⟩)
  have a := h.trans i.1
  have b := j.2.trans h
  filter_upwards [Ioo_mem_nhds (q.trans_le a) (b.trans_lt p)] with t v
  rcases lt_trichotomy t s with k|k|k
  · exact Or.inr (Or.inr ⟨v.1,k.trans_le j.2⟩)
  · exact Or.inl k
  exact Or.inr (Or.inl ⟨i.1.trans_lt k,v.2⟩)

public theorem interval_pair (p : l < r) (q : α < β) (d : Disjoint (Ioo l r) (Ioo α β)) :
    ({l,r} : Set ℝ) ≠ {α,β} := by
  intro e
  rcases pair_eq_pair_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (ordered_intervals p q d).elim p.not_ge p.not_ge
  exact p.not_ge q.le

end MandelbrotArea.Periods.Renorm.Coverage.Surface
