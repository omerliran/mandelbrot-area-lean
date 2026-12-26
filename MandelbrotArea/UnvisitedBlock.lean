module

public import MandelbrotArea.UnvisitedBasic

/-!
# Sewing matched prefixes relative to the unvisited disks
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {K M N : Set ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω ω' : List C(I,ℂ)}

public theorem Arrival.block (u : Arrival f p cL α a β b ω)
    (i : K ⊆ M) (s : AvoidDisks K D L α β)
    (m : MatchWord M ω ω') :
    ∃ γ η, SewBlock (M \ K) ω γ ∧ SewBlock (M \ K) ω' η ∧ Same K γ η := by
  obtain ⟨γ, g, _⟩ := u.word.block_of_clear u.nonempty i
    (fun t h => s t (Ioo_subset_Icc_self h))
  obtain ⟨η, h⟩ := g.transfer i m
  exact ⟨γ, η, g, h⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
