module

public import MandelbrotArea.CoreColumnAngle
public import MandelbrotArea.CoreColumnHeight
public import MandelbrotArea.CoreColumnRadius
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Both rank inequalities over each opposite interval
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}

public theorem column_angle (i : 0 < p) (j : p < q) (m : z ∈ column p q) :
    0 < tilt z ∧ tilt z < 1/2 := by
  refine ⟨mul_pos Real.pi_pos (sub_pos.mpr m.2.1), ?_⟩
  apply lt_of_lt_of_le _ (roof_bound i j ((base_iff i (i.trans j)).mp m.1))
  exact mul_lt_mul_of_pos_left (by linarith only [m.2.2]) Real.pi_pos

public theorem column_lead (i : 0 < p) (j : p < q) (m : z ∈ column p q) :
    0 < ‖unfoldLevel z‖^2 + 2*q*(unfoldLevel z).re + p*q := by
  have t := (column_angle i j m).1
  have y : tilt z < π * roof p q z.re :=
    mul_lt_mul_of_pos_left (by linarith only [m.2.2]) Real.pi_pos
  have a := (Real.sin_le t.le).trans_lt y
  have b := i.trans j
  have l := roof_pos i b z.re
  have k : 2*q*Real.exp (π*z.re) * Real.sin (tilt z) <
      2*(p+q)*Real.exp (π*z.re) * (π * roof p q z.re) := by
    apply lt_trans (mul_lt_mul_of_pos_left a (show 0 < 2*q*Real.exp (π*z.re) by positivity))
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith only [i])
      (Real.exp_pos _)) (mul_pos Real.pi_pos l)
  rw [roof_identity i j] at k
  rw [unfold_norm,unfold_re]
  linarith only [k]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
