module

public import MandelbrotArea.LevelSpacing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Two nonreal postcritically finite models

At either square root of -1, the critical point lands on a repelling
cycle of period two. The estimates below treat the two signs at once.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Imaginary

/-- Choice of the imaginary unit at the current level. -/
public structure Axis where
  t : ℂ
  sq : t^2 = -1

@[expose] public def pole (b : Bool) : Axis where
  t := if b then Complex.I else -Complex.I
  sq := by cases b <;> simp [Complex.I_sq]

namespace Axis
variable (A : Axis)

@[expose] public def a := -A.t
@[expose] public def b := A.t-1
@[expose] public def slope := 1+2*A.t
@[expose] public def model := (707/1000:ℂ)*A.b

public lemma signs : A.t = Complex.I ∨ A.t = -Complex.I :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (A.sq.trans Complex.I_sq.symm)

public lemma unit : ‖A.t‖ = 1 := by rcases A.signs with p|p <;> simp [p]

public lemma imaginary : |A.t.im| = 1 := by rcases A.signs with p|p <;> simp [p]

public lemma a_unit : ‖A.a‖ = 1 := by rw [a,norm_neg,A.unit]

public lemma b_sq : ‖A.b‖^2 = 2 := by
  rw [b,Complex.sq_norm,Complex.normSq_apply]
  rcases A.signs with p|p <;> norm_num [p]

public lemma b_bounds : 141/100 ≤ ‖A.b‖ ∧ ‖A.b‖ ≤ 142/100 := by
  constructor <;> nlinarith [A.b_sq,norm_nonneg A.b]

public lemma slope_bound : 11/5 ≤ ‖A.slope‖ := by
  have h : ‖A.slope‖^2 = 5 := by
    rw [slope,Complex.sq_norm,Complex.normSq_apply]
    rcases A.signs with p|p <;> norm_num [p]
  nlinarith [norm_nonneg A.slope]

public lemma a_image : A.t + A.a^2 = A.b := by rw [a,neg_sq,A.sq,b,sub_eq_add_neg]
public lemma b_square : A.b^2 = -2 * A.t := by rw [b,sub_sq,A.sq]; ring
public lemma b_image : A.t + A.b^2 = A.a := by rw [A.b_square,a]; ring

public lemma model_close : ‖A.model-A.b‖ ≤ 42/100 := by
  rw [model,← sub_one_mul,norm_mul,
    show ‖(707/1000:ℂ)-1‖ = 293/1000 by
      rw [show (707/1000:ℂ)-1 = -293/1000 by norm_num]; norm_num]
  linarith [A.b_bounds.2]

public lemma model_value : ‖A.model^2 + A.t‖ ≤ 1/2000 := by
  rw [model,mul_pow,A.b_square,show (707/1000:ℂ)^2 * (-2 * A.t) + A.t =
    151/500000 * A.t by ring,norm_mul,A.unit]
  norm_num

public lemma model_gap : 153/200 ≤ ‖A.model-A.t‖ := by
  have h : ‖A.model-A.t‖^2 = 292849/500000 := by
    rw [model,b,Complex.sq_norm,Complex.normSq_apply]
    rcases A.signs with p|p <;> norm_num [p,Complex.div_re,Complex.div_im]
  nlinarith [norm_nonneg (A.model-A.t)]

end Axis

@[expose] public def Near (A : Axis) (s : ℂ) := ‖s-A.t‖ ≤ 1/100
@[expose] public def West (A : Axis) (z : ℂ) := ‖z-A.b‖ ≤ 43/100
@[expose] public def South (A : Axis) (z : ℂ) := ‖z-A.a‖ ≤ 26/100

variable {A : Axis} {s x : ℂ}

public lemma near_self (A : Axis) : Near A A.t := by norm_num [Near]

public lemma Near.norm (h : Near A s) : ‖s‖ ≤ 101/100 := by
  unfold Near at h
  linarith [norm_sub_norm_le s A.t,A.unit]

public lemma West.norm (h : West A x) : 98/100 ≤ ‖x‖ ∧ ‖x‖ ≤ 185/100 := by
  unfold West at h
  have b := norm_sub_norm_le A.b x
  rw [norm_sub_rev] at b
  constructor <;> linarith [A.b_bounds.1,A.b_bounds.2,norm_sub_norm_le x A.b]

public lemma South.norm (h : South A x) : ‖x‖ ≤ 126/100 := by
  unfold South at h
  linarith [norm_sub_norm_le x A.a,A.a_unit]

end Imaginary

end
end MandelbrotArea.Periods.Renorm
