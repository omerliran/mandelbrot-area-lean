module

public import MandelbrotArea.OrdinaryBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Independent values of a positive selector

A single five-variable block divided by an integer charge has
total mass U/h off the selected sites and U/z on them. Both
parameters can be supplied independently.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section

open OrdinaryZeta
variable {p b r h z J : ℤ}

section
variable {A : Type} [CommRing A]

@[expose] public def amp (p h z : A) := 1+2*p^2*h*(2*z-h)
@[expose] public def fee (p h z : A) := 2*z+p^2*h*(2*z-h)^2

end

public lemma fee_pos (a : 0 < h) (l : 0 < z) (p : ℤ) : 0 < fee p h z := by
  unfold fee
  positivity

public lemma block_value (a : 0 < h) (l : 0 < z) (p : ℤ) :
    pairedSum (p*h) (amp p h z)/8 / ((fee p h z:ℤ):ℝ) =
      unit / (if p=0 then (z:ℝ) else (h:ℝ)) := by
  have u : (0:ℝ) < h := Int.cast_pos.mpr a
  have v : (0:ℝ) < z := Int.cast_pos.mpr l
  have c : (0:ℝ) < fee p h z := Int.cast_pos.mpr (fee_pos a l p)
  split_ifs with e
  · subst p
    rw [zero_mul,show amp 0 h z = 1 by simp [amp],on_zero,
      show fee 0 h z = 2*z by simp [fee]]
    push_cast
    field_simp
  · rw [off_zero (mul_ne_zero e a.ne'),div_eq_div_iff c.ne' u.ne']
    have k : (p:ℝ) ≠ 0 := by exact_mod_cast e
    unfold amp fee
    push_cast
    field_simp
    ring

section
variable {A : Type} [CommRing A]

@[expose] public def ratio (t : A) := 1+t*(t-1)^2
@[expose] public def lift (t : A) := 1+2*t^2*(t-1)
end

public lemma ratio_pos (l : 0 < h) : 0 < ratio h := by unfold ratio; positivity

public theorem amplify (a : 0 < h) :
    pairedSum h (lift h)/8 = unit * (h:ℝ) * ((ratio h:ℤ):ℝ) := by
  rw [off_zero a.ne']
  unfold lift ratio
  push_cast
  have p : (0:ℝ) < h := Int.cast_pos.mpr a
  field_simp
  ring

end
end MandelbrotArea.PureZeta
