module

public import MandelbrotArea.HeightDeficitMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Choosing one set of physical constants before the weak sizes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f g Q : ℂ → ℂ}
  {K U V W : Set ℂ} {x y z : ℂ} {p q h t r δ : ℝ} {n k j : ℤ}
  {ε α β s u v a b w : ℝ} {N : ℕ} {e : ℂ}
  {B C : ℝ} {L : ℕ} {c : Idx → ℝ}

/-- Parameters fixed immediately after the absolute width ceiling.
The height will be s times the actual width, with a smaller test
radius at the boundary. -/
public structure RoomScale (B s : ℝ) (N L : ℕ) : Prop where
  pos : 0 < s
  small : s ≤ 1/10
  height : s*B ≤ 1/10
  steps : 12 ≤ N*s
  chain : 3 ≤ L*(clearance N/4*s)

/-- The inequalities needed at an actual width, including the scale
of the disks on which the outer strip has to avoid the source. -/
public structure RoomCut (w h r : ℝ) (N L : ℕ) : Prop where
  pos : 0 < h
  low : h ≤ 1/10
  narrow : 2*h ≤ w
  deficit : 2*w ≤ N*(h/6)
  test : r = clearance N/4*h
  chain : 3*w ≤ L*r

public theorem RoomCut.radius (d : RoomCut w h r N L) : 0 < r := by
  rw [d.test]
  exact mul_pos (div_pos (clearance_pos _) (by norm_num)) d.pos

public theorem RoomCut.le (d : RoomCut w h r N L) : r ≤ h := by
  rw [d.test]
  exact mul_le_of_le_one_left d.pos.le (by linarith [clearance_half N])

public theorem RoomCut.half (d : RoomCut w h r N L) : h < 1/2 :=
  d.low.trans_lt (by norm_num)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
