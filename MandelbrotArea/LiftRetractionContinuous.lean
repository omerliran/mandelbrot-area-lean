module

public import MandelbrotArea.LiftRetractionBasic

/-!
# Joint continuity of clipping at a moving radius
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {r : ℝ} {L : I → ℂ}

public theorem clipAt_cont (p : 1 < r) :
    Continuous (fun b : I × ℂ => clipAt r b.1 b.2) := by
  have c : Continuous (fun b : I × ℂ => r + b.1.val * (1-r)) :=
    continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  exact (c.div (c.max continuous_snd.norm) (fun b =>
    ((zero_lt_one.trans_le (clip_radius p b.1)).trans_le (le_max_left _ ‖b.2‖)).ne')).smul
      continuous_snd

public theorem clipAt_square (p : 1 < r) (c : Continuous L) :
    Continuous (fun b : I × I => clipAt r b.1 (L b.2)) :=
  (clipAt_cont p).comp (continuous_fst.prodMk (c.comp continuous_snd))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
