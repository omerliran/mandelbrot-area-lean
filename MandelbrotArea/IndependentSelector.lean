module

public import MandelbrotArea.IndependentBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Prescribing the summable background

The background 1/r and the independent selected contribution 1/b
can be given arbitrary positive integer denominators. The positive
integer J multiplies both without changing the number of variables.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section

open OrdinaryZeta
variable {p b r h z J : ℤ}

section
variable {A : Type} [CommRing A]
@[expose] public def mode (J b r : A) := J*(b+r)
@[expose] public def high (J b r : A) := (b+r)*r*ratio (mode J b r)
@[expose] public def low (J b r : A) := b*r*ratio (mode J b r)
end

public theorem mode_pos (j : 0 < J) (a : 0 < b) (l : 0 < r) :
    0 < mode J b r := mul_pos j (add_pos a l)
public theorem high_pos (j : 0 < J) (a : 0 < b) (l : 0 < r) :
    0 < high J b r := mul_pos (mul_pos (add_pos a l) l) (ratio_pos (mode_pos j a l))
public theorem low_pos (j : 0 < J) (a : 0 < b) (l : 0 < r) :
    0 < low J b r := mul_pos (mul_pos a l) (ratio_pos (mode_pos j a l))

@[expose] public def run (J p b r : ℤ) (q : Ten) : ℝ :=
  let t := mode J b r
  let h := high J b r
  let z := low J b r
  fee p h z * block (p*h) (amp p h z) q.1 * block t (lift t) q.2

public lemma run_pos (j : 0 < J) (a : 0 < b) (l : 0 < r) (p : ℤ) (q : Ten) :
    0 < run J p b r q :=
  mul_pos (mul_pos (Int.cast_pos.mpr (fee_pos (high_pos j a l) (low_pos j a l) p))
    (block_pos _ _ _)) (block_pos _ _ _)

private lemma total (j : 0 < J) (a : 0 < b) (l : 0 < r) (p : ℤ) :
    let t := mode J b r
    let h := high J b r
    let z := low J b r
    pairedSum (p*h) (amp p h z)/8 * (pairedSum t (lift t)/8) / fee p h z =
      unit^2 * J * (1/(r:ℝ) + if p=0 then 1/(b:ℝ) else 0) := by
  intro t h z
  have u := mode_pos j a l
  have g : (0:ℝ) < b := Int.cast_pos.mpr a
  have w : (0:ℝ) < r := Int.cast_pos.mpr l
  have k : (0:ℝ) < ratio t := Int.cast_pos.mpr (ratio_pos u)
  rw [mul_div_right_comm,block_value (high_pos j a l) (low_pos j a l),amplify u]
  have e : (t:ℝ) = J*((b:ℝ)+r) := by simp [t,mode]
  change 0 < ((ratio (mode J b r):ℤ):ℝ) at k
  rw [show (t:ℝ) = _ from e]
  unfold high low
  push_cast
  split_ifs <;> field_simp
  ring

public theorem select (j : 0 < J) (a : 0 < b) (l : 0 < r) (p : ℤ) :
    HasSum (fun q ↦ 1 / run J p b r q)
      (unit^2 * J * (1/(r:ℝ) + if p=0 then 1/(b:ℝ) else 0)) := by
  have d := total j a l p
  dsimp only at d
  rw [← d]
  refine ((times (block_sum _ _) (block_sum _ _)).div_const _).congr_fun fun q ↦ ?_
  simp only [run,div_eq_mul_inv,mul_inv]
  ring

end
end MandelbrotArea.PureZeta
