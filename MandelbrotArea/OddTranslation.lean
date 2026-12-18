module

public import MandelbrotArea.OddKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Translating a square reciprocal on the odd lattice

Pair negative and positive arguments before and after translation.
The linear terms in the two translated squares then cancel.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open OddKernel

private lemma fold {f : ℤ → ℝ} {s : ℝ} (p : ∀ k, 0 ≤ f k) :
    HasSum f s ↔ HasSum (fun k : ℕ ↦ f k + f (-k-1)) s := by
  let a := fun k : ℕ ↦ f k
  let b := fun k : ℕ ↦ f (-k-1)
  have combine (x : Summable a) (y : Summable b) :
      HasSum f ((∑' k, a k) + (∑' k, b k)) := by
    refine (x.hasSum.int_rec y.hasSum).congr_fun ?_
    rintro (n|n)
    · rfl
    · change f (Int.negSucc n) = b n
      rw [Int.negSucc_eq,neg_add]
      rfl
  constructor
  · intro h
    have x : Summable a := h.summable.comp_injective
      (show Injective (fun n : ℕ ↦ (n:ℤ)) from fun _ _ e ↦ by simpa using e)
    have y : Summable b := h.summable.comp_injective
      (show Injective (fun n : ℕ ↦ -(n:ℤ)-1) from fun _ _ e ↦ by simpa using e)
    rw [h.unique (combine x y)]
    exact x.hasSum.add y.hasSum
  · intro h
    have x : Summable a := h.summable.of_nonneg_of_le (fun _ ↦ p _)
      (fun _ ↦ le_add_of_nonneg_right (p _))
    have y : Summable b := h.summable.of_nonneg_of_le (fun _ ↦ p _)
      (fun _ ↦ le_add_of_nonneg_left (p _))
    rw [h.unique (x.hasSum.add y.hasSum)]
    exact combine x y

@[expose] public def y (k : ℤ) : ℝ := 2*k+1
@[expose] public def delta (t k : ℤ) := y k^2 - 4*(t:ℝ)^2
@[expose] public def weight (k : ℤ) := y k^2 - 1
@[expose] public def shifted (t d k : ℤ) := weight k * (1 / delta t (k-d))^2

public lemma delta_ne (t k : ℤ) : delta t k ≠ 0 := by
  have a : 2*(k:ℝ)+1-2*t ≠ 0 := by
    exact_mod_cast (show 2*k+1-2*t ≠ 0 by omega)
  have b : 2*(k:ℝ)+1+2*t ≠ 0 := by
    exact_mod_cast (show 2*k+1+2*t ≠ 0 by omega)
  convert mul_ne_zero a b using 1
  unfold delta y
  ring

public lemma shifted_nonneg (t d k : ℤ) : 0 ≤ shifted t d k := by
  refine mul_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
  have e : (2:ℤ)*k+1 ≠ 0 := by omega
  have h : 1 ≤ (2*k+1:ℤ)^2 := by
    have u := sq_pos_of_ne_zero e
    omega
  unfold y
  exact_mod_cast h

@[expose] public def basic (t : ℤ) : ℝ :=
  if t = 0 then π^2/8 else 0

@[expose] public def sqMass (t : ℤ) : ℝ :=
  if t = 0 then π^4/96 else π^2/(64*(t:ℝ)^2)

public theorem translate (t d : ℤ) :
    HasSum (fun k : ℕ ↦ shifted t d k + shifted t (-d) k)
      (2 * (basic t + (4*(t:ℝ)^2 + 4*(d:ℝ)^2 - 1) * sqMass t)) := by
  have p := shifted_nonneg t d
  have e (k : ℕ) : shifted t d (-↑k-1) = shifted t (-d) k := by
    unfold shifted weight delta y
    push_cast
    ring_nf
  simp_rw [← e]
  rw [← fold p,← (Equiv.addRight d).hasSum_iff,fold (f := shifted t d ∘ Equiv.addRight d) (fun _ ↦ p _)]
  refine (((evaluate t).add ((power_two t).mul_left _)).mul_left 2).congr_fun fun k ↦ ?_
  simp only [comp_apply,Equiv.coe_addRight,shifted,add_sub_cancel_right,weight,delta,y,kernel]
  push_cast
  have a := denominator t k
  rw [show (2*(-(k:ℝ)-1)+1)^2 = (2*k+1)^2 by ring]
  field_simp
  ring

end
end MandelbrotArea.OrdinaryZeta
