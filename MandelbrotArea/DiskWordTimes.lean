module

public import MandelbrotArea.DiskWordBasic

/-!
# Original gap times for the letters of a physical word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ}
  {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}
  {ω : List C(I,ℂ)}

public theorem PhysicalWord.times (v : PhysicalWord f p cL α a β b ω) :
    ∃ t : Fin ω.length → ℝ × ℝ,
      (∀ i, α ≤ (t i).1 ∧ (t i).2 ≤ β ∧
        ∃ y z, ∃ g : DiskGap M D L (t i).1 (t i).2 y z,
          g.essential cL f p ∧ ω.get i = g.path cL f p) ∧
      ∀ i j, i < j → (t i).2 ≤ (t j).1 := by
  induction v with
  | nil => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | @cons α β α₁ β₁ a b y ω u g e rest ih =>
    obtain ⟨t, valid, order⟩ := ih
    refine ⟨Fin.cons (α := fun _ : Fin (ω.length+1) => ℝ × ℝ) (α₁, β₁) t, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact ⟨u.le, rest.ends.2.2, a, y, g, e, rfl⟩
      | succ i =>
        simp only [Fin.cons_succ]
        exact ⟨u.le.trans (g.lt.le.trans (valid i).1), (valid i).2⟩
    · intro i j lt
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) lt).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa only [Fin.cons_zero, Fin.cons_succ] using (valid j).1
        | succ i =>
          simpa only [Fin.cons_succ] using order i j (Nat.lt_of_succ_lt_succ lt)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
