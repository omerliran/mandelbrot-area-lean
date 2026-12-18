module

public import MandelbrotArea.SinglePenalty
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The polynomial to evaluate on the separated coordinates
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

namespace Single

variable {a b c t x y u v w δ M L : ℝ} {i j k d m n e : ℕ}

open PureZeta Explicit ArithmeticTerm LatticeTheta
variable {f : ℕ → ℕ} {S : ℝ}

@[expose] public def program (p : MapsRows f) : PolynomialForm (Registers p) :=
  let s := Formula.var (α:=Option (Fields (Registers p))) none
  let a := entry (pin p 1)
  let b := entry (pin p 2)
  let R := a.mul (((Formula.const 2).mul s).sub (((a.add b).add (.const 1)).mul (square s)))
  (Formula.const 128).mul (R.sub (penalty (tests p)))

public lemma evaluate (p : MapsRows f) (s : ℝ) (z : Fields (Registers p) → ℤ) :
    (program p).eval (point s z) =
      128 * (reward (inputs p (total z) 1) (inputs p (total z) 2) s -
        (penalty (tests p)).eval (point s z)) := by
  simp only [program,Formula.eval,total_eval,square_eval,point,reward,inputs,comp_apply]
  norm_num

public lemma major (h : Below f S) (p : MapsRows f) (s : ℝ)
    (z : Fields (Registers p) → ℤ) :
    (program p).eval (point s z) ≤ S := by
  rw [evaluate]
  let u := inputs p (total z)
  have d := reward_le (show 0 ≤ (u 1:ℝ) by positivity) (show 0 ≤ (u 2:ℝ) by positivity) s
  change 128*(reward (u 1) (u 2) s - _) ≤ S
  rcases check_list s z (tests p) with ⟨a,b⟩|a
  · have t : observes f u := (test_spec p _).mpr ⟨total z,b,rfl⟩
    rw [a,sub_zero]
    exact (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 128)).trans
      ((ratio_row t).trans_le (h.bound _))
  have g : ratio (u 1) (u 2) ≤ 1 := by
    rw [ratio,div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) (u 2)]
  linarith only [a,d,g,(mass_pos f 0).trans (h.bound 0)]

public lemma witness (h : Below f S) (d : S < 128) (p : MapsRows f) (n : ℕ) :
    ∃ (m : ℕ) (z : Fields (Registers p) → ℕ), 0 < m ∧
      (program p).eval (point (m:ℝ)⁻¹ fun i ↦ (z i:ℤ)) = mass f n := by
  obtain ⟨x,k,j⟩ := row h d n
  obtain ⟨a,v,e⟩ := (test_spec p x).mp k
  obtain ⟨z,l⟩ := total_surj a
  refine ⟨x 1 + x 2 + 1,z,Nat.succ_pos _,?_⟩
  rw [evaluate,penalty_zero (by rw [l];exact v),sub_zero,l,e]
  push_cast
  rw [reward_eq,ratio_row k,j]

end Single

end
end MandelbrotArea.Sharp
