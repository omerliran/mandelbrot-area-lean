module

public import MandelbrotArea.RoundBoundBasic
import Mathlib.Tactic.NormNum

/-!
# Lifting a round annulus into the low strip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {h R : ℝ}

public theorem Layout.low_round (S : Layout Idx) (i : Idx) (d : h ≤ 1/4)
    (v₀ : MapsTo (roundTurn R) (band 1) (S.strip i '' band h)) :
    ∃ g, AnalyticOnNhd ℂ g (band 1) ∧ MapsTo g (band 1) (band h) ∧
      ∀ z ∈ band 1, S.strip i (g z) = roundTurn R z := by
  have quarter : (1:ℝ)/4 ≤ 1/2 := by norm_num
  have whole := (d.trans quarter).trans (half_lt_self one_pos).le
  have maps : MapsTo (roundTurn R) (band 1) S.region :=
    v₀.mono_right ((S.strip_in i).mono_left (band_thin whole)).image_subset
  have conn := band_connected one_pos
  obtain ⟨x, hx⟩ := conn.nonempty
  obtain ⟨y, hy, eq⟩ := v₀ hx
  obtain ⟨g, reg, inside, over, start⟩ := S.lift_strip i (band_open _) (band_simple one_pos)
    (roundTurn_reg R) maps hx (band_thin whole hy) eq
  have low := S.stays_low i conn.isPreconnected reg.continuousOn inside
    (fun z hz => by rw [over z hz]; exact image_mono (band_thin d) (v₀ hz))
    hx (start.symm ▸ band_thin d hy)
  refine ⟨g, reg, ?_, over⟩
  intro z hz
  obtain ⟨w, hw, hwz⟩ := v₀ hz
  have same := S.same_height i (band_thin quarter (low hz)) (band_thin (d.trans quarter) hw)
    ((over z hz).trans hwz.symm)
  exact ⟨(low hz).1, same.trans_lt hw.2⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
