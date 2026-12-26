module

public import MandelbrotArea.FirstArrivalBasic

/-!
# Stopping labels and sources of matched words
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M : Set ℂ} {ω ω' : List C(I,ℂ)}

public theorem stopMark_append (v : List C(I,ℂ)) (γ : C(I,ℂ)) :
    stopMark (v ++ [γ]) = γ 1 := by
  rw [stopMark, List.map_append, List.map_cons, List.getLast?_append_cons]
  rfl

public theorem MatchWord.stop (m : MatchWord M ω ω') :
    stopMark ω = stopMark ω' ∧ sourcesOf ω = sourcesOf ω' ∧ ω.length = ω'.length := by
  unfold stopMark sourcesOf
  rw [m.terminal, m.initial]
  exact ⟨rfl, rfl, List.Forall₂.length_eq m⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
