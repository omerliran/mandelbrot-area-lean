module

public import MandelbrotArea.EndReversalLoop
public import MandelbrotArea.EndReversalSides
public import MandelbrotArea.EndReversalSmall
public import MandelbrotArea.EndReversalWitness
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import all MandelbrotArea.PrimaryLiftPeripheral

/-!
# Reversal and the criterion for a peripheral marked path
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V : Set ℂ} {x y : ℂ} {γ η ρ τ α β ξ : C(I,ℂ)} {a b s t : I}
  {Idx : Type} {S : Layout Idx} {X Y : Side S} {r : ℝ} {f g G : ℂ → ℂ}

/-- Interchange of the two ends can preserve a marked class only
when they are the very same lifted side. -/
public theorem ByEnds.reverse_iff [Fintype Idx] (h : ByEnds X Y τ)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    Same S.marks τ (backPath τ) ↔ X = Y := by
  refine ⟨fun e => (h.compare h.reverse a e).exchange,fun k => ?_⟩
  subst Y
  exact h.unique h.reverse a

/-- A peripheral path with a witness cannot cross between different
lifted sides, even when they have the same physical label. -/
public theorem ByEnds.diagonal [Fintype Idx] (h : ByEnds X Y τ)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (k : Peripheral S.marks τ) : X = Y := by
  obtain ⟨_,_,_,_,d,e,m⟩ := h.small a k
  exact (h.reverse_iff a).mp
    (e.trans ((d.reverse (e.horizontal h.horizontal) m).trans (backPath_same e).symm))

/-- Allowing either order of the two lifted sides corresponds to
allowing reversal of the second marked path. -/
public theorem Passage.paired_iff_same [Fintype Idx] {R T : Passage S}
    (a : ByEnds R.start R.finish τ) (b : ByEnds T.start T.finish ξ)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    R.paired T ↔ Same S.marks τ ξ ∨ Same S.marks τ (backPath ξ) :=
  or_congr (Passage.related_iff_same a b d)
    (Passage.related_iff_same (T := T.flip) a b.reverse d)

/-- A repeated side gives an arbitrarily small representative. Start
with identical radial caps and a constant exterior middle. -/
public theorem ByEnds.peripheral (h : ByEnds X X τ)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    Peripheral S.marks τ := by
  obtain ⟨r,p,q,o⟩ := h
  obtain ⟨i,b⟩ := X.canonical
  have l : X.atLabel i := b
  have m := Layout.cap_projection a l l p q
  obtain ⟨f,d⟩ := m.left
  obtain ⟨z,k⟩ := X.low_nonempty p
  let v := ContinuousMap.const I z
  let η := ContinuousMap.const I (S.proj z)
  have u : CapMiddle S.marks (S.pool i r) (S.pool i r) η :=
    ⟨m.first k,m.first k,fun _ => m.miss z k.1⟩
  have c := u.radial d d
  have x : S.chart i 0 ∈ S.marks := ⟨i,rfl⟩
  have y := c.horizontal x x
  have w : AtSides X X r c.path :=
    ⟨i,i,l,l,_,_,_,v,c,⟨k,k,fun _ => k.1⟩,fun _ => rfl,JoinedIn.refl y.2.2⟩
  have e := o.unique w a p q
  have small : Peripheral S.marks c.path :=
    Windows.peripheral_disk d.diskMap
      (fun z hz h => ((d.unique z h).mp hz).trans d.center.symm)
      y (c.inside (fun _ => m.first k))
  intro W hW
  obtain ⟨ξ,j,b'⟩ := small W (by rwa [e.zero])
  exact ⟨ξ,e.trans j,b'⟩

public theorem ByEnds.peripheral_iff [Fintype Idx] (h : ByEnds X Y τ)
    (a : Pairwise (fun i j => Disjoint (S.island i) (S.island j))) :
    Peripheral S.marks τ ↔ X = Y := by
  refine ⟨h.diagonal a,fun e => ?_⟩
  subst Y
  exact h.peripheral a

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
