module

public import MandelbrotArea.FiveVariables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two five-variable blocks detect one integer equality

For each lattice point the total over ten auxiliary variables
is a known positive multiple of 1/(3br²) plus the same multiple
of 1/b exactly when the test p vanishes. All denominators are
positive integers, including at zeros of the test.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


section
variable {A : Type} [CommRing A]

@[expose] public def gain (r : A) := 3*r^2
@[expose] public def span (z e : A) := z*(e+1)
@[expose] public def bias (z e : A) := z*(1-e)
@[expose] public def amplitude (p z e : A) := 1+2*p^2*span z e*bias z e
@[expose] public def charge (p z e : A) := 2*z+p^2*span z e*(bias z e)^2
end

@[expose] public def scale := 3 * unit^2 / 4
public theorem scale_pos : 0 < scale := by
  have := unit_pos
  unfold scale
  positivity

variable {b r z e : ℤ}

public lemma gain_pos (a : 0 < r) : 0 < gain r := by unfold gain; positivity
public lemma span_pos (a : 0 < z) (l : 0 < e) : 0 < span z e := by unfold span; positivity
public lemma charge_pos (a : 0 < z) (l : 0 < e) (p : ℤ) : 0 < charge p z e := by
  have := span_pos a l
  unfold charge
  positivity

private lemma adjusted {p : ℤ} (a : 0 < z) (l : 0 < e) (h : p ≠ 0) :
    pairedSum (p*span z e) (amplitude p z e) / 8 =
      unit * (((charge p z e:ℤ):ℝ)/((span z e:ℤ):ℝ)) := by
  have v := span_pos a l
  rw [off_zero (mul_ne_zero h v.ne')]
  unfold amplitude charge
  push_cast
  have k : (p:ℝ) ≠ 0 := by exact_mod_cast h
  have u : ((span z e:ℤ):ℝ) ≠ 0 := by exact_mod_cast v.ne'
  have d : ((span z e:ℤ):ℝ) + bias z e = 2*z := by
    unfold span bias
    push_cast
    ring
  congr 1
  field_simp
  linear_combination 4 * (p:ℝ)^2 * ((span z e:ℤ):ℝ) * d

public abbrev Ten := Five × Five

@[expose] public def output (p b r : ℤ) (q : Ten) : ℝ :=
  let e := gain r
  let z := b*e
  charge p z e * block (p*span z e) (amplitude p z e) q.1 * block 1 (3*r) q.2

public lemma output_pos (a : 0 < b) (l : 0 < r) (p : ℤ) (q : Ten) :
    0 < output p b r q := by
  have e := gain_pos l
  exact mul_pos (mul_pos (Int.cast_pos.mpr (charge_pos (mul_pos a e) e p)) (block_pos _ _ _))
    (block_pos _ _ _)

private lemma value (a : 0 < b) (l : 0 < r) (p : ℤ) :
    let e := gain r
    let z := b*e
    pairedSum (p*span z e) (amplitude p z e)/8 * (pairedSum 1 (3*r)/8) / charge p z e =
      scale * (1/(z:ℝ) + if p=0 then 1/(b:ℝ) else 0) := by
  intro e z
  have u : 0 < e := gain_pos l
  have w : 0 < z := mul_pos a u
  have c : (0:ℝ) < charge p z e := Int.cast_pos.mpr (charge_pos w u p)
  have t : (0:ℝ) < z := Int.cast_pos.mpr w
  have g : (0:ℝ) < e := Int.cast_pos.mpr u
  have m : (0:ℝ) < b := Int.cast_pos.mpr a
  rw [booster,show 3*(r:ℝ)^2=(e:ℝ) by unfold e gain; push_cast; rfl,scale]
  split_ifs with h
  · subst p
    rw [zero_mul,show amplitude 0 z e = 1 by simp [amplitude],on_zero,
      show charge 0 z e = 2*z by simp [charge],show z=b*e from rfl]
    push_cast
    field_simp
    ring
  · rw [adjusted w u h,span,add_zero]
    push_cast
    field_simp

public theorem selector (a : 0 < b) (l : 0 < r) (p : ℤ) :
    HasSum (fun q ↦ 1 / output p b r q)
      (scale * (1/((b:ℝ)*(3*(r:ℝ)^2)) + if p=0 then 1/(b:ℝ) else 0)) := by
  have d := value a l p
  dsimp only at d
  rw [show (b:ℝ)*(3*(r:ℝ)^2) = ((b*gain r:ℤ):ℝ) by unfold gain; push_cast; rfl,← d]
  refine ((times (block_sum _ _) (block_sum _ _)).div_const _).congr_fun fun q ↦ ?_
  simp only [output,div_eq_mul_inv,mul_inv]
  ring

end
end MandelbrotArea.OrdinaryZeta
