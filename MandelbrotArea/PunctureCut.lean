module

public import MandelbrotArea.PunctureBasic

/-!
# Radial clipping to the inner closed ball
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open Visits.Rescaling.Span

variable {R : ℝ} {z : ℂ}

public theorem radialCut_cont (p : 0 < R) : Continuous (radialCut R) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun z => (p.trans_le (le_max_left R ‖z‖)).ne')).smul continuous_id

public theorem radialCut_fix (p : 0 < R) (h : ‖z‖ ≤ R) : radialCut R z = z := by
  rw [radialCut, max_eq_left h, div_self p.ne', one_smul]

public theorem radialCut_norm (p : 0 < R) (z : ℂ) : ‖radialCut R z‖ = min R ‖z‖ := by
  rcases le_total ‖z‖ R with h | h
  · rw [radialCut_fix p h, min_eq_right h]
  have q := p.trans_le h
  rw [radialCut, max_eq_right h, norm_smul, Real.norm_of_nonneg (div_pos p q).le,
    div_mul_cancel₀ _ q.ne', min_eq_left h]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
