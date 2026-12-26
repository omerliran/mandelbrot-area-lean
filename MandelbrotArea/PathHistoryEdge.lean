module

public import MandelbrotArea.PathHistoryBasic

/-!
# Recorded edges are strands of the crossing family
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {x a b y z : ℂ} {P : ℂ ≃ₜ ℂ} {K : Set ℂ} {m h j : ℕ}
  {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {L : ℝ → ℂ} {α β : ℝ}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)} {X : Set C(I,ℂ)}
  {F : Set (ℝ → ℂ)} {a₀ : ℝ} {d : DiskFrames (markSet m x P h) D χ}

public theorem PhysicalWord.to_strand
    {p : markSet m x P j ⊆ markSet m x P h}
    (v : PhysicalWord d p cL α a β b ω)
    (w : CrossingFamily m x P K a₀ X) (q : L ∈ F)
    (i : projectedGaps d F j ⊆ X) (t : wordEdge ω y z) :
    strand x P X j y z := by
  obtain ⟨_, _, _, _, g, e⟩ := v.edge t
  have mem := i (g.projected q e)
  refine ⟨?_, g.path cL d p, g.path_zero, g.path_one, mem⟩
  have ne := w.distinct _ mem
  rw [project_iterate, project_iterate, g.path_zero, g.path_one] at ne
  exact fun eq => ne (congrArg _ eq)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
