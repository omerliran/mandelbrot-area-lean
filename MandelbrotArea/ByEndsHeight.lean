module

public import MandelbrotArea.ByEndsBasic

/-!
# Enlarging a cutoff and changing the marked path representative
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {r s : ℝ} {τ ξ : C(I,ℂ)}

public theorem AtSides.mono (h : AtSides X Y r τ) (p : r ≤ s) : AtSides X Y s τ := by
  obtain ⟨i,j,a,b,k⟩ := h
  exact ⟨i,j,a,b,k.change (f := id) (S.pool_mono i p) (S.pool_mono j p)
    continuousOn_id (fun _ hz => hz) (X.lowBand_mono p) (Y.lowBand_mono p)
    (fun _ _ => rfl)⟩

public theorem AtSides.same (h : AtSides X Y r τ) (e : Same S.marks τ ξ) : AtSides X Y r ξ := by
  obtain ⟨i,j,a,b,k⟩ := h
  exact ⟨i,j,a,b,k.same e⟩

public theorem ByEnds.same (h : ByEnds X Y τ) (e : Same S.marks τ ξ) : ByEnds X Y ξ := by
  obtain ⟨r,a,b,k⟩ := h
  exact ⟨r,a,b,k.same e⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
