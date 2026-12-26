module

public import MandelbrotArea.WideBandBasic
import Mathlib.Tactic.Linarith

/-!
# Both distinguished ranks lie above the common threshold
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {E : Passage S} {z : ℂ}

public theorem Passage.above (m : z ∈ E.padded) :
    -2 * ‖unfoldLevel z‖ < (unfoldLevel z).im * E.start.rank (E.start.lift z) ∧
    -2 * ‖unfoldLevel z‖ < (unfoldLevel z).im * E.finish.rank (E.start.lift z) := by
  have p : 4 * E.near < ‖unfoldLevel z‖ := by rw [unfold_norm]; exact m.2.1
  have q : 4 * ‖unfoldLevel z‖ < E.far := by rw [unfold_norm]; exact m.2.2
  have r : 0 < ‖unfoldLevel z‖ := by rw [unfold_norm]; exact Real.exp_pos _
  have e := E.start.lifted m.1
  constructor
  · change _ < (unfoldLevel z).im * ((E.start.coord _).re / (E.start.coord _).im)
    rw [e,mul_div_cancel₀ _ (unfold_up m.1).ne']
    linarith only [r,(abs_le.mp (Complex.abs_re_le_norm (unfoldLevel z))).1]
  · have h := E.data.rank (E.start.into m.1) e
    rw [← mul_lt_mul_iff_right₀ (sub_pos.mpr E.data.far),← mul_assoc _ (unfoldLevel z).im,
      Side.rank,h]
    have b := mul_le_mul_of_nonneg_left (Complex.re_le_norm (unfoldLevel z))
      (add_pos E.data.near_pos E.data.far_pos).le
    linarith only [b,mul_lt_mul_of_pos_right p r,mul_lt_mul_of_pos_right q r,
      mul_lt_mul_of_pos_right p E.data.far_pos,mul_pos r E.data.far_pos]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
