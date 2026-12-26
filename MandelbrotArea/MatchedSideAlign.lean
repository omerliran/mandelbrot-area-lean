module

public import MandelbrotArea.MatchedSideLabel
public import MandelbrotArea.MatchedSideDeck
public import MandelbrotArea.MatchedSideCanonical
public import MandelbrotArea.MatchedSideUnique
public import MandelbrotArea.MatchedSideMove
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
# Matching any specified lifted side
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx}
  {X X' : Side B} {Y Y' : Side D} {α : Idx → ℝ} {ε : ℝ}
  {f g F G : ℂ → ℂ} {x y z : ℂ}
public theorem Layout.base_label (S : Layout Idx) (i : Idx) : (S.side i).atLabel i :=
  ⟨id,ClosedDeck.identity S.proj,image_id _⟩

/-- Match a prescribed original side using the chosen disk lift. -/
public theorem ThinEnds.match_right [Fintype Idx] (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (m : X.atLabel i) :
    ∃ Y : Side D, Y.atLabel i ∧ Aligned F ε X Y := by
  obtain ⟨g,p,e⟩ := m
  have b : X.move p = B.side i := Side.arc_ext e
  obtain ⟨G,r,c⟩ := h.aligned_canonical i
  obtain ⟨f,t,v⟩ := D.cover.collide D.domain open_disk disk_simple.isPathConnected.isConnected
    (r.predeck p) a
  refine ⟨(D.side i).move t,(D.base_label i).move t,fun z hz => ?_⟩
  have l := X.move_height p hz
  rw [b] at l
  have u := (D.side i).move_height t (r.into (p.map.bij.mapsTo hz))
  rw [show f (G (g z)) = F z from v hz] at u
  rw [u,← l]
  exact c _ (p.map.bij.mapsTo hz)

/-- Match a prescribed later side. All sheets over the original
exterior are reached by the lift. -/
public theorem ThinEnds.match_left [Fintype Idx] (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (m : Y.atLabel i) :
    ∃ X : Side B, X.atLabel i ∧ Aligned F ε X Y := by
  obtain ⟨g,p,e⟩ := m
  have b : Y.move p = D.side i := Side.arc_ext e
  obtain ⟨G,r,c⟩ := h.aligned_canonical i
  obtain ⟨f,t,v⟩ := h.change_source (p.act a) r
  refine ⟨(B.side i).move t,(B.base_label i).move t,fun z hz => ?_⟩
  obtain ⟨w,s,rfl⟩ := t.map.bij.surjOn hz
  have l := Y.move_height p (a.into hz)
  rw [b,show g (F (f w)) = G w from v s] at l
  rw [← l,(B.side i).move_height t s]
  exact c _ s

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
