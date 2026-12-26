module

public import MandelbrotArea.LaneSelectBasic

/-!
# Reversal, endpoints and uniqueness of a directed lane
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {l k' : Lane S × Bool} {τ ξ : C(I,ℂ)}

public theorem Lane.carries_reverse (h : Lane.carries l τ) :
    Lane.carries (Lane.opposite l) (backPath τ) := by
  apply (located (opposite l)).ends.mp
  have rev := ((located l).ends.mpr h).reverse
  obtain ⟨a,b⟩ := l
  cases b <;> exact rev

private theorem Lane.carries_start (h : Lane.carries l τ) :
    τ 0 = S.chart (Lane.source l) 0 := by
  obtain ⟨_, _, _, i, _, a, _, w⟩ := h
  rw [(station l).anchored] at a
  have e : i = source l := a.unique (S.base_label _)
  rw [← e]
  exact w.ends.1

public theorem Lane.carries_ends (h : Lane.carries l τ) :
    τ 0 = S.chart (Lane.source l) 0 ∧ τ 1 = S.chart (Lane.target l) 0 := by
  exact ⟨carries_start h, (backPath_zero τ).symm.trans (carries_start (carries_reverse h))⟩

public theorem Lane.carries_unique [Fintype Idx] (h : Lane.carries l τ) (g : Lane.carries k' ξ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) (e : Same S.marks τ ξ) :
    l = k' := by
  have rel : (station l).route.related (station k').route :=
    (Passage.related_iff_same (R := (station l).route) (T := (station k').route) h g d).mpr e
  exact of_not_not fun ne => station_sep ne (congrArg Entry.route (Entry.unique rel))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
