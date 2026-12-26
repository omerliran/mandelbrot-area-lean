module

public import MandelbrotArea.FirstArrivalBasic

/-!
# A first contact lies on the frontier of the stopping disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a b : ℂ} {D : ℂ → Set ℂ} {χ : ℂ → ℂ → ℂ} {M N : Set ℂ}
  {L : ℝ → ℂ} {α β : ℝ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {cL : ContinuousOn L (Icc 0 1)} {ω : List C(I,ℂ)}

public theorem Arrival.edge (h : Arrival f p cL α a β b ω) :
    L β ∈ frontier (D b) := by
  have e := h.word.ends
  have sub : Ico α β ⊆ Icc (0 : ℝ) 1 :=
    fun _ t => ⟨e.1.time.1.trans t.1, t.2.le.trans e.2.1.time.2⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure e.2.1.point,
    ((cL β e.2.1.time).mono sub).mem_closure ?_ (fun _ t => h.miss t)⟩
  rw [closure_Ico h.lt.ne]
  exact ⟨h.lt.le, le_rfl⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
