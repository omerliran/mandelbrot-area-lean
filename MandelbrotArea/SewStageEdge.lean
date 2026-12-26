module

public import MandelbrotArea.SewStageBasic

/-!
# Actual gaps realizing recorded edges and the terminal mark of a word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {L L' : ℝ → ℂ}
  {a b b' y z : ℂ} {α β α' β' : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {cL' : ContinuousOn L' (Icc 0 1)}
  {ω ω' : List C(I,ℂ)}

public theorem PhysicalWord.edge (v : PhysicalWord f p cL α a β b ω)
    (q : wordEdge ω y z) :
    ∃ s t, α ≤ s ∧ t ≤ β ∧ ∃ g : DiskGap M D L s t y z, g.essential cL f p := by
  obtain ⟨γ, mem, rfl, rfl⟩ := q
  obtain ⟨s, t, l, r, _, _, g, e, rfl⟩ := v.occurrence mem
  rw [DiskGap.path_zero, DiskGap.path_one]
  exact ⟨s, t, l, r, g, e⟩

private theorem terminal_of_marks (v : PhysicalWord f p cL α a β b ω) :
    (ω.map (fun γ => γ 1)).foldl (fun _ z => z) a = b := by
  induction v with
  | nil => rfl
  | cons _ g _ _ ih =>
    rw [List.map_cons, List.foldl_cons, DiskGap.path_one]
    exact ih

public theorem PhysicalWord.terminal (v : PhysicalWord f p cL α a β b ω)
    (v' : PhysicalWord f p cL' α' a β' b' ω') (q : MatchWord M ω ω') :
    b = b' := by
  rw [← terminal_of_marks v, q.terminal, terminal_of_marks v']

end MandelbrotArea.Periods.Renorm.Coverage.Surface
