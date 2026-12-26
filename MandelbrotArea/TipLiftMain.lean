module

public import MandelbrotArea.TipLiftStart
public import MandelbrotArea.TipLiftFinish
public import MandelbrotArea.TipLiftTracks
public import MandelbrotArea.TipLiftMiddles
public import MandelbrotArea.TipLiftLabels
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Detecting the equivalence of passages by their marked classes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i j i' j' : Idx}
  {X Y X' Y' : Side S} {r s : ℝ} {f g : ℂ → ℂ}
  {v w γ η ρ τ α β ξ : C(I,ℂ)} {F Q : I × I → ℂ}

/-- Two witnesses at a common cutoff for the same physical class
are carried into one another by a single deck transformation. -/
public theorem AtSides.compare [Fintype Idx] (a : AtSides X Y r τ)
    (b : AtSides X' Y' r τ) (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r ≤ 1/2) : SameEnds X Y X' Y' := by
  obtain ⟨_,_,h,k⟩ := a.common b d
  obtain ⟨_,_,v,w,F,l,m,u,e,z⟩ := h.middles k d p q
  obtain ⟨Q,c⟩ := z.lift l.inside u
  obtain ⟨g,o,t⟩ := c.finish m.inside (fun t => (z.finish t).trans (e t))
  exact ⟨g,o,c.ends z o t l m le_rfl q⟩

/-- This comparison only needs equality of marked homotopy classes. -/
public theorem ByEnds.compare [Fintype Idx] (a : ByEnds X Y τ)
    (b : ByEnds X' Y' ξ) (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (e : Same S.marks τ ξ) : SameEnds X Y X' Y' := by
  obtain ⟨_,p,q,h⟩ := a.same e
  obtain ⟨_,u,v,k⟩ := b
  exact (h.mono (le_max_left _ _)).compare (k.mono (le_max_right _ _))
    d (lt_max_of_lt_left p) (max_le q.le v.le)

/-- Physical equality of marked classes is equivalent to the geometric
relation for ordered passages. -/
public theorem Passage.related_iff_same [Fintype Idx] {R T : Passage S}
    (a : ByEnds R.start R.finish τ) (b : ByEnds T.start T.finish ξ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    R.related T ↔ Same S.marks τ ξ :=
  ⟨fun h => (h.ends.mp a).unique b d,fun e => (a.compare b d e).related⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
