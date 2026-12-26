module

public import MandelbrotArea.CorePassageBasic
public import MandelbrotArea.CorePassageMove

/-!
# The span of a passage is invariant under the deck action
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {S : Layout Idx} {E F : Passage S}

public theorem Passage.span_eq (e : E.related F) : E.span = F.span := by
  obtain ⟨g, d, a, b⟩ := e
  have start : E.start.move d = F.start := Side.arc_ext a
  have finish : E.finish.move d = F.finish := Side.arc_ext b
  have f := F.data
  rw [← start, ← finish] at f
  obtain ⟨_, _, _, moved, eq, _⟩ := E.data.translate d
  obtain ⟨near, far, _⟩ := moved.unique f
  rw [span, span, ← near, ← far, eq]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
