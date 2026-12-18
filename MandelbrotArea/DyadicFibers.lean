module

public import MandelbrotArea.RepresentationCounts
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Detecting the zero set from values that are powers of two

In a sum of a square and one, no multiple of four can occur.
This recovers the zeros of the original polynomial and forces the
translation index to be zero.
-/

open Filter Set Function
open scoped Topology Real

namespace MandelbrotArea.PositiveZeta
noncomputable section


open MvPolynomial PolynomialGrid

private lemma divisor (z : ℤ) {m : ℕ} (h : z^2+1 ∣ (2:ℤ)^m) :
    z = 0 ∨ z = 1 ∨ z = -1 := by
  have a : (z^2+1).natAbs ∣ (2:ℕ)^m := by
    rw [← Int.dvd_natCast]
    push_cast
    exact h
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp a
  have v : z^2+1 = (2:ℤ)^k := by
    rw [← Int.natAbs_of_nonneg (show 0 ≤ z^2+1 by positivity),e]
    push_cast
    rfl
  match k with
  | 0 =>
    norm_num at v
    simp [v]
  | 1 =>
    norm_num at v
    have w : (z-1)*(z+1) = 0 := by linarith
    rcases mul_eq_zero.mp w with d | d <;> omega
  | k+2 =>
    rw [pow_succ,pow_succ] at v
    obtain ⟨y,e⟩ : ∃ y : ℤ, z = 2*y ∨ z = 2*y+1 := ⟨z/2,by omega⟩
    rcases e with rfl|rfl <;> ring_nf at v <;> omega

namespace Form

variable {ι : Type} [Fintype ι] (b : Form) (p : MvPolynomial ι ℤ) (i : ι)

@[expose] public def shift : Form → ℕ
  | .straight => 1
  | .shifted => 2

@[expose] public def unitCost (b : Form) : ℕ := 2^b.shift

@[expose] public def tag (b : Form) (z y : ℤ) : ℤ :=
  match b with
  | .straight => ((2*z)^2+1)*(y^2+1)
  | .shifted => ((y-2*z)^2+1)*((y+2*z)^2+1)

public lemma tag_dvd {z : ℤ} {k m : ℕ} (h : b.tag z (2*k+1) ∣ (2:ℤ)^m) :
    z = 0 ∧ k = 0 := by
  cases b <;> simp only [tag] at h <;>
    have u := divisor _ ((dvd_mul_right _ _).trans h) <;>
    have v := divisor _ ((dvd_mul_left _ _).trans h) <;> omega

public theorem eval (x : ι → ℕ) (k : ℕ) :
    evalZ (b.poly p i) (sections.symm (x,k)) =
    (x i+1:ℤ) * (1+(evalZ p x)^2 * ∏ j, (x j+1:ℤ)^2) * b.tag (evalZ p x) (2*k+1) := by
  have a (j : ι) : sections.symm (x,k) (some j) = x j := rfl
  have d : sections.symm (x,k) none = k := rfl
  cases b <;> simp only [poly,evalZ,map_mul,map_ofNat,map_add,map_one,map_pow,eval_X,
    map_sub,eval_rename,eval_prod,a,d,comp_def,tag]

public lemma fiber_iff (x : ι → ℕ) (k m : ℕ) :
    sections.symm (x,k) ∈ fiber (b.poly p i) (2^m) ↔
      evalZ p x = 0 ∧ k = 0 ∧ (x i+1)*b.unitCost = 2^m := by
  have v : 0 ≤ evalZ (b.poly p i) (sections.symm (x,k)) := zero_le_one.trans (b.lattice p i _)
  change (evalZ (b.poly p i) (sections.symm (x,k))).toNat = 2^m ↔ _
  rw [← Int.natCast_inj,Int.toNat_of_nonneg v,Nat.cast_pow,Nat.cast_ofNat,b.eval]
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := b.tag_dvd (h ▸ (dvd_mul_left _ _) : b.tag (evalZ p x) (2*k+1) ∣ (2:ℤ)^m)
    refine ⟨z,rfl,?_⟩
    cases b <;> norm_num [z,unitCost,shift,tag] at h ⊢ <;> exact_mod_cast h
  · rintro ⟨z,rfl,e⟩
    cases b <;> norm_num [z,unitCost,shift,tag] at e ⊢ <;> exact_mod_cast e

end Form

end
end MandelbrotArea.PositiveZeta
