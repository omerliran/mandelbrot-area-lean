module

public import MandelbrotArea.TraceScanBasic

/-!
# Extracting significant traversals and counting accessible departures
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {Q : ℂ → ℂ} {L : ℝ → ℂ}
  {w : List C(I,ℂ)} {τ : C(I,ℂ)} {α : ℕ → ℝ} {h n : ℕ}

public theorem Traversals.member (u : Traversals S Q L w) (v : τ ∈ w) :
    ∃ J, Significant S Q L J τ := by
  obtain ⟨D, _, sig⟩ := u
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp v
  exact ⟨D i, sig i⟩

public theorem Traversals.frequent (u : Traversals S Q L w) (s : n ≤ w.length)
    (v : ∀ τ ∈ w, S.accessible Q α h (τ 0)) : S.frequent Q α h n L := by
  obtain ⟨D, apart, sig⟩ := u
  refine ⟨D ∘ Fin.castLE s, ?_, fun i => ?_⟩
  · exact fun _ _ ne => apart ((Fin.castLE_injective s).ne ne)
  exact ⟨w.get (Fin.castLE s i), sig _, v _ (w.get_mem _)⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
