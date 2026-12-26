module

public import MandelbrotArea.RoomScaleBasic

/-!
# Choosing a single physical scale from the width bound
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {B : ℝ}

public theorem roomScale_exists (p : 0 < B) : ∃ s N L, RoomScale B s N L := by
  let s : ℝ := min (1/10) (1/10/B)
  have pos : 0 < s := lt_min (by norm_num) (div_pos (by norm_num) p)
  obtain ⟨N, steps⟩ := exists_nat_gt (12 / s)
  have radius : 0 < clearance N / 4 * s :=
    mul_pos (div_pos (clearance_pos N) (by norm_num)) pos
  obtain ⟨L, chain⟩ := exists_nat_gt (3 / (clearance N / 4 * s))
  exact ⟨s, N, L, pos, min_le_left _ _, (le_div_iff₀ p).mp (min_le_right _ _),
    ((div_lt_iff₀ pos).mp steps).le, ((div_lt_iff₀ radius).mp chain).le⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
