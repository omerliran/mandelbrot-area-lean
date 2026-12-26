module

public import MandelbrotArea.LowCollarBasic

/-!
# Every physical neighborhood contains the image of a low strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type}

public theorem Layout.approaches (S : Layout Idx) (i : Idx) :
    Approaches (S.strip i) (S.island i) := by
  intro V o m
  obtain ⟨r,l,-,-,a⟩ := (S.closedChart i).grow o m
  have p := mul_pos zero_lt_two Real.pi_pos
  have q := div_pos (Real.log_pos l) p
  obtain ⟨δ,d,-,s⟩ := (S.turn i).fills (S.endLift i).toBank
    (lt_min q (S.collars.port i).thick) (min_le_right _ _)
  refine ⟨δ,d,?_⟩
  intro z j
  obtain ⟨x,b,rfl⟩ := s j
  rw [strip,(S.turn i).project_adjust S.cover (S.endLift i) (band_thin (min_le_right _ _) b)]
  have h := (wind_inside (band_thin (min_le_left _ _) b)).2
  rw [mul_div_cancel₀ _ p.ne',Real.exp_log (zero_lt_one.trans l)] at h
  exact a (mem_ball_zero_iff.mpr h)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
