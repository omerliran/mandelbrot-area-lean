module

public import MandelbrotArea.RayShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Squared reciprocal differences on 3k+1

Off the diagonal the sum is inversely proportional to the
square of the translation. At zero the fourth moment remains.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.AlternatingZeta
noncomputable section


@[expose] public def kernel (t k : ℤ) : ℝ := 1 / (ray k ^ 2 - (3*t)^2)

public lemma product (t k : ℤ) :
    ray k ^ 2 - (3*t)^2 = ray (k-t) * ray (k+t) := by
  unfold ray
  push_cast
  ring

public lemma denominator (t k : ℤ) : ray k^2 - (3*t)^2 ≠ 0 := by
  rw [product]
  exact mul_ne_zero (ray_ne _) (ray_ne _)

public theorem off {t : ℤ} (l : t ≠ 0) : HasSum (kernel t) 0 := by
  have s := (difference (-t) t).div_const (6*(t:ℝ))
  rw [zero_div] at s
  refine s.congr_fun fun k ↦ ?_
  rw [kernel,product,← sub_eq_add_neg,recip,recip]
  have i := ray_ne (k-t)
  have j := ray_ne (k+t)
  have u : (t:ℝ) ≠ 0 := by exact_mod_cast l
  field_simp
  unfold ray
  push_cast
  ring

@[expose] public def amount (t : ℤ) : ℝ :=
  if t=0 then 8*π^4/729 else 2*π^2/(243*(t:ℝ)^2)

public theorem squares (t : ℤ) : HasSum (fun k ↦ (kernel t k)^2) (amount t) := by
  unfold amount
  split_ifs with h
  · subst t
    exact fourth.congr_fun fun k ↦ by simp [kernel,← pow_mul]
  have l := (Equiv.subRight t).hasSum_iff.mpr norm_sq
  have u := (Equiv.addRight t).hasSum_iff.mpr norm_sq
  have z := ((l.add u).sub ((off h).mul_left 2)).div_const (36*(t:ℝ)^2)
  rw [show 2*π^2/(243*(t:ℝ)^2) =
    (4*π^2/27 + 4*π^2/27 - 2*0)/(36*(t:ℝ)^2) by ring]
  refine z.congr_fun fun k ↦ ?_
  simp only [kernel,product,recip,comp_apply,Equiv.coe_addRight,show Equiv.subRight t k = k-t from rfl]
  have i := ray_ne (k-t)
  have j := ray_ne (k+t)
  have w : (t:ℝ) ≠ 0 := by exact_mod_cast h
  field_simp
  unfold ray
  push_cast
  ring

public theorem dilated (t k : ℤ) : kernel (2*t) (-2*k-1) = kernel t k / 4 := by
  unfold kernel ray
  push_cast
  rw [div_div]
  congr 1
  ring

end
end MandelbrotArea.AlternatingZeta
