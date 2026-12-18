module

public import MandelbrotArea.UnitReturn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# An interval certificate at ratio 21/50

Expand the degree-eight polynomial in nonnegative products of
distances from the two endpoints. The identity and all signs are
checked over the reals.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

@[expose] public def gain (x : ℝ) := (1-x^2)-11/50*(1-x^2)^2

@[expose] public def requirement (x : ℝ) :=
  1+42/100-(1-x)/(42/100)-41/100*(x^2-42/100)^2

private lemma certificate (x : ℝ) :
    gain x*requirement x - 42/100*(1+42/100)*(gain x + (x^2-42/100)) =
      541895102999413/229635000 * (3/4-x)^8 +
      1114510042813906/28704375 * (x-27/40) * (3/4-x)^7 +
      5351815948626062/28704375 * (x-27/40)^2 * (3/4-x)^6 +
      12469427155314904/28704375 * (x-27/40)^3 * (3/4-x)^5 +
      16336565155540316/28704375 * (x-27/40)^4 * (3/4-x)^4 +
      2494766942625632/5740875 * (x-27/40)^5 * (3/4-x)^3 +
      213089209026272/1148175 * (x-27/40)^6 * (3/4-x)^2 +
      8666414711936/229635 * (x-27/40)^7 * (3/4-x) +
      13194408032/6561 * (x-27/40)^8 := by
  unfold gain requirement
  ring

public theorem threshold {x D M : ℝ} (a : 27/40 ≤ x) (b : x ≤ 3/4)
    (l : requirement x ≤ D + M*(x^2-42/100)) (u : M*gain x ≤ D) :
    42/100*(1+42/100) ≤ D := by
  have p : 0 < gain x := by
    have s : 0 < 1-x^2 := by nlinarith
    unfold gain
    nlinarith [mul_nonneg s.le (sq_nonneg x)]
  have q : 0 < x^2-42/100 := by nlinarith
  have r : 0 ≤ gain x*requirement x - 42/100*(1+42/100)*(gain x + (x^2-42/100)) := by
    have e := sub_nonneg.mpr a
    have f := sub_nonneg.mpr b
    rw [certificate]
    positivity
  apply (mul_le_mul_iff_left₀ (add_pos p q)).mp
  linarith [mul_le_mul_of_nonneg_right l p.le,mul_le_mul_of_nonneg_right u q.le]

end
end MandelbrotArea.Periods.Doubling
