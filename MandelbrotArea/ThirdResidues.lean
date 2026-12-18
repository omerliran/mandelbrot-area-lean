module

public import MandelbrotArea.ThirdPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Reading the sieve by a single complex phase

Every height is congruent to zero or one modulo three. A real
linear functional on the two corresponding cube roots of unity
recovers the two weights.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.CubicTwist
noncomputable section

open OddKernel

open PolynomialGrid
open MvPolynomial

variable {ι : Type} [DecidableEq ι]
variable {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

@[expose] public def root : ℂ := ⟨-1/2,Real.sqrt 3 / 2⟩

@[expose] public def pick : ℂ := ⟨-8,2 * Real.sqrt 3⟩

public theorem order_three : root^3 = 1 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have z : root^2 + root + 1 = 0 := by
    apply Complex.ext <;> simp only [root,pow_two,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.one_re,Complex.one_im,Complex.zero_re,Complex.zero_im] <;> linarith
  linear_combination (root-1)*z

public lemma root_norm : ‖root‖ = 1 := by
  apply (pow_left_strictMonoOn₀ (by decide : 3 ≠ 0)).injOn (norm_nonneg root) zero_le_one
  change ‖root‖^3 = (1:ℝ)^3
  rw [← norm_pow,order_three,norm_one,one_pow]

public lemma root_pow (m : ℕ) : root^m = root^(m%3) := by
  calc
    root^m = root^(m%3 + 3*(m/3)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,order_three,one_pow,mul_one]

public lemma pick_re : (pick * root).re = 1 := by
  simp only [pick,root,Complex.mul_re]
  linarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private lemma base (x : ℤ) : 3*x ≡ 0 [ZMOD 3] := by
  show 3*x%3 = 0%3
  omega

private lemma fourth_mod (k : ℕ) :
    ((2*(k:ℤ)+1)^2)^2 ≡ (if k%3=1 then 0 else 1) [ZMOD 3] := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h|h|h
  · rw [h]
    exact ((show 2*(k:ℤ)+1 ≡ 1 [ZMOD 3] from by unfold Int.ModEq; omega).pow 2).pow 2
      |>.trans (by decide)
  · rw [h]
    exact ((show 2*(k:ℤ)+1 ≡ 0 [ZMOD 3] from by unfold Int.ModEq; omega).pow 2).pow 2
      |>.trans (by decide)
  · rw [h]
    exact ((show 2*(k:ℤ)+1 ≡ 2 [ZMOD 3] from by unfold Int.ModEq; omega).pow 2).pow 2
      |>.trans (by decide)

variable [Fintype ι] (p i)

public theorem classes (x : ι → ℕ) (k : ℕ) :
    (evalZ (form p i) (sections.symm (x,k))).toNat % 3 =
      if k%3=1 then 0 else 1 := by
  have h := positive p i (sections.symm (x,k))
  have v : evalZ (form p i) (sections.symm (x,k)) ≡
      (if k%3=1 then 0 else 1) [ZMOD 3] := by
    rw [read]
    have e := (base (evalZ p (stretch i x))).pow 2
    have u := ((base (x i)).add (Int.ModEq.refl 1)).mul
      ((Int.ModEq.refl 1).add (e.mul (Int.ModEq.refl (∏ j : ι, ((stretch i x j:ℤ)+1)^2))))
    have w := u.mul (((Int.ModEq.refl ((2*(k:ℤ)+1)^2)).sub ((Int.ModEq.refl 4).mul e)).pow 2)
    simp only [zero_add,zero_pow (by decide : 2≠0),zero_mul,one_mul,add_zero,mul_zero,sub_zero] at w
    exact w.trans (fourth_mod k)
  unfold Int.ModEq at v
  split_ifs at v ⊢ <;> omega

public theorem extract (x : ι → ℕ) (k : ℕ) :
    (pick * root^(evalZ (form p i) (sections.symm (x,k))).toNat).re = sign k := by
  rw [root_pow,classes,sign]
  split
  · rw [pow_zero,mul_one]; rfl
  · rw [pow_one,pick_re]

end
end MandelbrotArea.CubicTwist
