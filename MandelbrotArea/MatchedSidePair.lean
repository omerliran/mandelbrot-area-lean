module

public import MandelbrotArea.MatchedSideAlign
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
# Simultaneous matching of the two ends of a passage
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
variable {R R' : Passage B} {T T' : Passage D}

/-- Both sides use the same inclusion lift. -/
@[expose] public def Passage.matched (F : ℂ → ℂ) (ε : ℝ)
    (R : Passage B) (T : Passage D) : Prop :=
  Aligned F ε R.start T.start ∧ Aligned F ε R.finish T.finish

public theorem Passage.matched.flip (m : Passage.matched F ε R T) :
    Passage.matched F ε R.flip T.flip := ⟨m.2,m.1⟩

public theorem Aligned.label [Fintype Idx] (v : Aligned F ε X Y)
    (h : ThinEnds B D α ε) (a : Raises D.proj B.proj disk F) (i : Idx) :
    X.atLabel i ↔ Y.atLabel i := by
  constructor
  · intro m
    obtain ⟨Z,b,r⟩ := h.match_right a m
    rwa [v.right r h.small a.into]
  intro m
  obtain ⟨Z,b,r⟩ := h.match_left a m
  rwa [v.left r h.small]

public theorem ThinEnds.later [Fintype Idx] (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (R : Passage B) :
    ∃ T : Passage D, Passage.matched F ε R T := by
  obtain ⟨i,c⟩ := R.start.canonical
  obtain ⟨j,d⟩ := R.finish.canonical
  obtain ⟨X,_,u⟩ := h.match_right a (show R.start.atLabel i from c)
  obtain ⟨Y,_,v⟩ := h.match_right a (show R.finish.atLabel j from d)
  have n : X.arc ≠ Y.arc := by
    intro e
    rw [Side.arc_ext e] at u
    exact R.different (congrArg Side.arc (u.left v h.small))
  obtain ⟨p,q,k,w⟩ := X.orient.opposed Y.orient (X.apart Y n)
  exact ⟨⟨X,Y,n,p,q,k,w⟩,u,v⟩

public theorem ThinEnds.original [Fintype Idx] (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (T : Passage D) :
    ∃ R : Passage B, Passage.matched F ε R T := by
  obtain ⟨i,c⟩ := T.start.canonical
  obtain ⟨j,d⟩ := T.finish.canonical
  obtain ⟨X,_,u⟩ := h.match_left a (show T.start.atLabel i from c)
  obtain ⟨Y,_,v⟩ := h.match_left a (show T.finish.atLabel j from d)
  have n : X.arc ≠ Y.arc := by
    intro e
    rw [Side.arc_ext e] at u
    exact T.different (congrArg Side.arc (u.right v h.small a.into))
  obtain ⟨p,q,k,w⟩ := X.orient.opposed Y.orient (X.apart Y n)
  exact ⟨⟨X,Y,n,p,q,k,w⟩,u,v⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
