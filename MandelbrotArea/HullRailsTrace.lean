module

public import MandelbrotArea.HullRailsBasic

/-!
# A compact connected trace from two rails and a common roof
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {a b u v : ℝ} {W T : Set ℂ} {x : ℂ} {F G P : ℂ → ℂ} {n : ℕ}

public theorem Flanks.trace (h : Flanks E G J T a b u v)
    (d : Recovered x n P (E.physical J) G F) (m : J ⊆ E.baseInterval)
    (k : IsCompact W) (c : IsPreconnected W)
    (l : E.rise G a u ∈ W) (r : E.rise G b v ∈ W) :
    IsCompact (E.rails G a b u v ∪ W) ∧ IsPreconnected (E.rails G a b u v ∪ W) := by
  have ca := (d.rise_cont (m h.left) h.left).mono (Icc_subset_Icc le_rfl h.first.2)
  have cb := (d.rise_cont (m h.right) h.right).mono (Icc_subset_Icc le_rfl h.last.2)
  constructor
  · exact ((isCompact_Icc.image_of_continuousOn ca).union
      (isCompact_Icc.image_of_continuousOn cb)).union k
  · rw [Passage.rails, union_assoc]
    have right := (isPreconnected_Icc.image _ cb).union'
      ⟨_, mem_image_of_mem _ (right_mem_Icc.mpr h.last.1.le), r⟩ c
    exact (isPreconnected_Icc.image _ ca).union'
      ⟨_, mem_image_of_mem _ (right_mem_Icc.mpr h.first.1.le), .inr l⟩ right

end MandelbrotArea.Periods.Renorm.Coverage.Surface
