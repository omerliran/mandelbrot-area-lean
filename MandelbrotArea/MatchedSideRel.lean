module

public import MandelbrotArea.MatchedSidePair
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
# Preserving and reflecting the equivalence of passages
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

/-- The equivalence of ordered passages is independent of the
choice of inclusion lifts and representatives on both sides. -/
public theorem Passage.matched.related [Fintype Idx] (m : Passage.matched F ε R T)
    (n : Passage.matched G ε R' T') (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (b : Raises D.proj B.proj disk G) :
    R.related R' ↔ T.related T' := by
  constructor
  · rintro ⟨f,u,r,s⟩
    obtain ⟨g,v,e⟩ := D.cover.collide D.domain open_disk disk_simple.isPathConnected.isConnected
      a (b.predeck u)
    have x := m.1.move a.into u v e
    have y := m.2.move a.into u v e
    rw [show R.start.move u = R'.start from Side.arc_ext r] at x
    rw [show R.finish.move u = R'.finish from Side.arc_ext s] at y
    exact ⟨g,v,congrArg Side.arc (x.right n.1 h.small b.into),
      congrArg Side.arc (y.right n.2 h.small b.into)⟩
  rintro ⟨g,v,r,s⟩
  obtain ⟨f,u,e⟩ := h.change_source b (v.act a)
  have x := m.1.move a.into u v e.symm
  have y := m.2.move a.into u v e.symm
  rw [show T.start.move v = T'.start from Side.arc_ext r] at x
  rw [show T.finish.move v = T'.finish from Side.arc_ext s] at y
  exact ⟨f,u,congrArg Side.arc (x.left n.1 h.small),congrArg Side.arc (y.left n.2 h.small)⟩

/-- Simultaneous matching both preserves and reflects the
unoriented equivalence used to count the rectangles. -/
public theorem Passage.matched.paired [Fintype Idx] (m : Passage.matched F ε R T)
    (n : Passage.matched G ε R' T') (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (b : Raises D.proj B.proj disk G) :
    R.paired R' ↔ T.paired T' :=
  or_congr (m.related n h a b) (m.related n.flip h a b)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
