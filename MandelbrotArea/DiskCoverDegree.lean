module

public import MandelbrotArea.DiskCoverBasic
import MandelbrotArea.DiskSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict contraction at the origin for normalized squaring
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {c : ℂ}

public theorem twin.basic (u : c ∈ disk) :
    AnalyticOnNhd ℂ (twin c) disk ∧ MapsTo (twin c) disk disk ∧ twin c 0 = 0 := by
  have p := Univalent.Punctured.square_map (mem_ball_zero_iff.mp u)
  exact ⟨p.ana,p.into,p.zero⟩

public theorem twin.contract (u : c ∈ disk) : ‖deriv (twin c) 0‖ < 1 := by
  have h := mem_ball_zero_iff.mp u
  change ‖deriv (Univalent.Punctured.square c) 0‖ < 1
  rw [Univalent.Punctured.square_deriv h,div_lt_one (by positivity)]
  nlinarith only [sq_pos_of_pos (sub_pos.mpr h)]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
