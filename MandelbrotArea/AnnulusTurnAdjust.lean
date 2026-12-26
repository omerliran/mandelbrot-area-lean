module

public import MandelbrotArea.AnnulusTurnBasic

/-!
# One turn of the physical collar in strip coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {t : ℝ}

public theorem Layout.collar_turn (S : Layout Idx) (i : Idx)
    (a : t ∈ Ioo 0 (S.height i)) :
    S.OneTurn i (lap (S.chart i ∘ wind) t) := by
  let D := adjust (S.left i) (S.right i) (S.lift i)
  have d := S.turn i
  have h := S.endLift i
  refine ⟨lap D t,lap_cont (d.adjust_reg h).continuousOn a,
    fun u => d.adjust_in h.toBank (hline_in a u),
    fun u => d.project_adjust S.cover h (hline_in a u),?_⟩
  change D (hline t 1) = D (hline t 0) + S.width i
  rw [hline_end]
  exact d.upper_step h.toBank (hline_in a 0)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
