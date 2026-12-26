module

public import MandelbrotArea.SewBlockBasic

/-!
# Splicing a physical word across forgotten marks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

public theorem PhysicalWord.block_of_clear
    (v : PhysicalWord f p cL α a β b ω)
    (n : ω ≠ []) (i : K ⊆ M)
    (clear : ∀ t ∈ Ioo α β, ∀ z ∈ K, L t ∉ D z) :
    ∃ γ, SewBlock (M \ K) ω γ ∧ γ 0 = a ∧ γ 1 = b := by
  induction v generalizing K with
  | nil => exact (n rfl).elim
  | @cons α β α₁ β₁ a b y ω u g _ rest ih =>
    by_cases empty : ω = []
    · subst ω
      exact ⟨_, .single _, g.path_zero, g.path_one.trans (nil_iff.mp rest).1⟩
    have inside : β₁ ∈ Ioo α β := ⟨u.le.trans_lt g.lt, rest.pos_duration empty⟩
    have seam : y ∈ M \ K :=
      ⟨g.right.mark, fun h => clear β₁ inside y h g.right.point⟩
    obtain ⟨η, tail, start, finish⟩ := ih empty i
      (fun t ht => clear t ⟨inside.1.trans ht.1, ht.2⟩)
    have q : g.path cL f p 1 = η 0 := g.path_one.trans start.symm
    refine ⟨_, .cons tail q ?_, (splice_zero q).trans g.path_zero,
      (splice_one q).trans finish⟩
    rwa [g.path_one]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
