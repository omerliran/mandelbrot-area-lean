module

public import MandelbrotArea.DiskWordBasic

/-!
# Consecutive marked paths and their sources in a physical word
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {D : ℂ → Set ℂ} {M N : Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

public theorem PhysicalWord.linked (v : PhysicalWord f p cL α a β b ω) :
    LinkedFrom a ω := by
  induction v with
  | nil => exact True.intro
  | cons _ g _ _ ih =>
    refine ⟨g.path_zero, ?_⟩
    rw [g.path_one]
    exact ih

public theorem PhysicalWord.clean (v : PhysicalWord f p cL α a β b ω) :
    ∀ γ ∈ ω, Horizontal M γ ∧ ¬ Peripheral M γ := by
  induction v with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons _ g e _ ih =>
    intro γ mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨g.horizontal cL f p, e⟩
    exact ih γ tail

public theorem PhysicalWord.sources (v : PhysicalWord f p cL α a β b ω) :
    (↑(sourcesOf ω) : Set ℂ) ⊆ M := by
  intro z mem
  obtain ⟨γ, h, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  exact (v.clean γ h).1.1

end MandelbrotArea.Periods.Renorm.Coverage.Surface
