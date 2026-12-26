module

public import MandelbrotArea.WindowLengthBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-!
# Angle bound in the flat region above each horizontal gap
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {Idx : Type} {S : Layout Idx} {i : Idx} {z : ℂ}

public theorem Layout.flat_angle (m : z ∈ S.flat i) :
    z ∈ band 1 ∧ (unfoldLevel z).re < 0 ∧
      -2*(unfoldLevel z).re < ‖unfoldLevel z‖ * Real.exp (-π) := by
  have lo : 0 < tilt z := mul_pos Real.pi_pos (sub_pos.mpr m.2.1)
  have hi : tilt z < Real.exp (-π)/2 := by
    rw [← gapHeight_id]
    exact mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.mpr m.2.2) Real.pi_pos
  have small := Real.exp_lt_one_iff.mpr (neg_neg_of_pos Real.pi_pos)
  obtain ⟨inside,neg,_⟩ := tilt_sign lo (by linarith only [hi,small])
  refine ⟨inside,neg,?_⟩
  rw [unfold_re,unfold_norm]
  linarith only [mul_lt_mul_of_pos_left ((Real.sin_lt lo).trans hi) (Real.exp_pos (π*z.re))]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
