module

public import MandelbrotArea.OppositeSpanBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The positive axis determines the order of the two endpoints
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {b L₀ R₀ L₁ R₁ : ℂ} {A : Set ℂ} {l r ε : ℝ} {u : ℂ → ℂ}

/-- Reversing the two endpoints makes the coordinate negative at any
point strictly between them. -/
public theorem Segment.endpoints (d : Segment b A l r) (a : Oriented A L₀ R₀) :
    L₀ = arcPoint b l ∧ R₀ = arcPoint b r := by
  have i := a.left_mem
  have j := a.right_mem
  rw [d.ends, mem_insert_iff, mem_singleton_iff] at i j
  rcases i with e | e <;> rcases j with h | h
  · exact (a.distinct (e.trans h.symm)).elim
  · exact ⟨e,h⟩
  · obtain ⟨t,s,v⟩ := exists_between d.proper
    obtain ⟨x,p,q⟩ := a.axis_pos _ (d.mem.mpr ⟨s,v⟩)
    rw [e,h,target,arcPoint_flatten d.pole s.ne.symm,
      arcPoint_flatten d.pole d.proper.ne.symm,← Complex.ofReal_sub] at q
    have w := Complex.ofReal_injective q
    have m := sub_neg.mpr s
    have n := sub_neg.mpr d.proper
    field_simp [m.ne,n.ne] at w
    exfalso
    nlinarith [mul_pos p (mul_pos_of_neg_of_neg m n),
      mul_pos (show 0 < l^2+1 by positivity) (sub_pos.mpr v)]
  · exact (a.distinct (e.trans h.symm)).elim

public theorem Bank.ordered_unique (u₀ : Bank ε u)
    (a : Oriented (shore u) L₀ R₀) (a₁ : Oriented (shore u) L₁ R₁)
    (s₀ : ‖b‖ = 1) (m : b ∉ closure (shore u)) :
    L₀ = L₁ ∧ R₀ = R₁ := by
  obtain ⟨l,r,d⟩ := u₀.segment s₀ m
  obtain ⟨i,j⟩ := d.endpoints a
  obtain ⟨v,w⟩ := d.endpoints a₁
  exact ⟨i.trans v.symm,j.trans w.symm⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
