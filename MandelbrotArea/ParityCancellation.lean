module

public import MandelbrotArea.ParitySlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The alternating lattice identity

The second integer variable supplies exactly the compensating
multiplicity. After summing it, only the zero translation survives
in the first variable.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.AlternatingZeta
noncomputable section


@[expose] public def sign (k : ℤ) : ℝ := if k%2=1 then -1 else 1

public theorem parity (k : ℤ) : sign k = (-1:ℝ)^k := by
  unfold sign
  split_ifs with h
  · exact ((show Odd k from ⟨k/2,by omega⟩).neg_one_zpow).symm
  · exact ((show Even k from ⟨k/2,by omega⟩).neg_one_zpow).symm

@[expose] public def scale : ℝ := 2*π^6/6561

@[expose] public def cell (t : ℤ) (u : ℤ × ℤ) :=
  (kernel (2*t) u.1)^2 * stripe u.1 u.2

public lemma nonnegative (t : ℤ) (u : ℤ × ℤ) : 0 ≤ cell t u := by
  unfold cell stripe
  positivity

public lemma upper (t : ℤ) :
    HasSum (fun k ↦ (kernel (2*t) k)^2 * size k)
      ((amount (2*t)+amount t/8)*(π^2/27)) := by
  have g := ((squares (2*t)).add ((odd_squares t).mul_left 2)).mul_right (π^2/27)
  rw [show 2*(amount t/16) = amount t/8 by ring] at g
  refine g.congr_fun fun k ↦ ?_
  unfold size oddPart
  split <;> ring

public lemma lower (t : ℤ) :
    HasSum (fun k ↦ sign k * ((kernel (2*t) k)^2 * size k))
      (if t=0 then scale else 0) := by
  have g := ((squares (2*t)).sub ((odd_squares t).mul_left 4)).mul_right (π^2/27)
  have e : (amount (2*t)-4*(amount t/16)) * (π^2/27) =
      if t=0 then scale else 0 := by
    by_cases k : t = 0
    · simp [k,amount,scale]; ring
    · simp [k,amount]; ring
  rw [e] at g
  refine g.congr_fun fun k ↦ ?_
  unfold size oddPart sign
  split <;> ring

public theorem absolute (t : ℤ) :
    HasSum (cell t) ((amount (2*t)+amount t/8)*(π^2/27)) := by
  have w (k) : HasSum (fun l ↦ cell t (k,l)) ((kernel (2*t) k)^2 * size k) :=
    (stripe_sum k).mul_left _
  have m : Summable (cell t) :=
    (summable_prod_of_nonneg (nonnegative t)).mpr
      ⟨fun k ↦ (w k).summable,(upper t).summable.congr (fun k ↦ (w k).tsum_eq.symm)⟩
  rw [← (m.hasSum.prod_fiberwise w).unique (upper t)]
  exact m.hasSum

public theorem sieve (t : ℤ) :
    HasSum (fun u ↦ sign u.1 * cell t u) (if t=0 then scale else 0) := by
  have s : Summable (fun u ↦ sign u.1 * cell t u) := by
    apply (absolute t).summable.of_norm_bounded
    intro u
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (nonnegative t _)]
    unfold sign
    split <;> simp
  have m (k) : HasSum (fun l ↦ sign k * cell t (k,l))
      (sign k * ((kernel (2*t) k)^2 * size k)) :=
    ((stripe_sum k).mul_left _).mul_left _
  rw [← (s.hasSum.prod_fiberwise m).unique (lower t)]
  exact s.hasSum

end
end MandelbrotArea.AlternatingZeta
