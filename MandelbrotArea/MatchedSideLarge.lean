module

public import MandelbrotArea.MatchedSideBasic
import Mathlib.Tactic.Linarith

/-!
# Separation of the radii from two rank bounds
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {z : ℂ}

/-- The two rank bounds at a common point control the ratio of the
opposite radii by completing the square in the imaginary coordinate. -/
public theorem Passage.large_ratio (E : Passage S) (m : z ∈ disk)
    (u : -(1/25) < E.start.rank z) (v : -(1/25) < E.finish.rank z) :
    625*E.near < E.far := by
  have y := E.data.first.up m
  rw [Side.rank,rankAt,lt_div_iff₀ y] at u
  have a := mul_lt_mul_of_pos_left u (add_pos E.data.near_pos E.data.far_pos)
  have b := mul_lt_mul_of_pos_left v (mul_pos (sub_pos.mpr E.data.far) y)
  rw [Side.rank,E.data.rank m rfl,Complex.sq_norm,Complex.normSq_apply] at b
  rw [← mul_lt_mul_iff_right₀ E.data.far_pos]
  linarith only [a,b,sq_nonneg (target E.start.left E.start.right z).re,
    sq_nonneg ((target E.start.left E.start.right z).im - E.far/25)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
