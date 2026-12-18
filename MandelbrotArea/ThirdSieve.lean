module

public import MandelbrotArea.OddKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sieving the squared kernel with the prime three

One ninth of the fourth-power diagonal survives in the removed
part, while the two off-diagonal terms cancel exactly.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.CubicTwist
noncomputable section

open OddKernel


@[expose] public def sign (k : ℕ) : ℝ := if k%3 = 1 then -8 else 1

@[expose] public def part (t : ℤ) (k : ℕ) : ℝ :=
  if k%3 = 1 then 9*(kernel (3*t) k)^2 else 0

public lemma dilate (t : ℤ) (k : ℕ) : kernel (3*t) (3*k+1) = kernel t k / 9 := by
  unfold kernel
  push_cast
  rw [div_div]
  congr 1
  ring

public lemma third (t : ℤ) : HasSum (part t)
    ((if t=0 then π^4/96 else π^2/(64*(t:ℝ)^2))/9) := by
  have u : Injective (fun k : ℕ ↦ 3*k+1) := by intro i j h; dsimp at h; omega
  have g : ∀ x ∉ range (fun k : ℕ ↦ 3*k+1), part t x = 0 := by
    intro x hx
    have e : x%3 ≠ 1 := fun m ↦ hx ⟨x/3,by dsimp; omega⟩
    simp [part,e]
  rw [← u.hasSum_iff g]
  refine ((power_two t).div_const 9).congr_fun fun k ↦ ?_
  simp only [comp_apply,part,show (3*k+1)%3 = 1 by omega,↓reduceIte,dilate]
  ring

public theorem sieve (t : ℤ) :
    HasSum (fun k ↦ sign k * (kernel (3*t) k)^2) (if t=0 then π^4/108 else 0) := by
  have v := (power_two (3*t)).sub (third t)
  have e : (if 3*t=0 then π^4/96 else π^2/(64*((3*t:ℤ):ℝ)^2)) -
      (if t=0 then π^4/96 else π^2/(64*(t:ℝ)^2))/9 = (if t=0 then π^4/108 else 0) := by
    by_cases u : t = 0
    · simp [u]; ring
    · simp [u]; ring
  rw [e] at v
  refine v.congr_fun fun k ↦ ?_
  unfold part sign
  split <;> ring

public lemma full_bound (t : ℤ) :
    (∑' k, (kernel (3*t) k)^2) ≤ π^4/96 + π^2 := by
  rw [(power_two _).tsum_eq]
  split_ifs with e
  · exact le_add_of_nonneg_right (by positivity)
  have u : 1 ≤ ((3*t:ℤ):ℝ)^2 := by
    have v := sq_pos_of_ne_zero e
    exact_mod_cast (show 1 ≤ (3*t)^2 by omega)
  exact le_add_of_nonneg_of_le (by positivity)
    (div_le_self (by positivity) (by linarith))

end
end MandelbrotArea.CubicTwist
