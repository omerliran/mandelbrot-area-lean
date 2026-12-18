module

public import MandelbrotArea.RaySquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Splitting off the odd indices

On odd indices the progression 3k+1 is twice the reflected
original progression. Use the same decomposition in a second
variable to implement the sieve with just an alternating sign.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.AlternatingZeta
noncomputable section


@[expose] public def oddPart (f : ℤ → ℝ) (k : ℤ) := if k%2=1 then f k else 0

private lemma restrict {j : ℤ → ℤ} {f : ℤ → ℝ} {S : ℝ}
    (i : Injective j) (o : ∀ k, j k % 2 = 1) (v : ∀ k, k%2 = 1 → ∃ n, j n = k)
    (s : HasSum (f ∘ j) S) : HasSum (oddPart f) S := by
  have b : ∀ k ∉ range j, oddPart f k = 0 := fun k l ↦
    ite_eq_right (fun a ↦ l (v k a))
  rw [← i.hasSum_iff b]
  exact s.congr_fun fun k ↦ by simp [oddPart,o]

public lemma odd_squares (t : ℤ) :
    HasSum (oddPart (fun k ↦ (kernel (2*t) k)^2)) (amount t/16) := by
  apply restrict (j := fun k ↦ -2*k-1) (by intro x y l; dsimp at l; omega)
    (by intro k; omega) (by intro k u; exact ⟨-(k/2)-1,by omega⟩)
  refine ((squares t).div_const 16).congr_fun ?_
  intro k
  rw [comp_apply,dilated]
  ring

@[expose] public def stripe (k l : ℤ) : ℝ := 1/(ray (k+2*l+1))^2

public lemma odd_half :
    HasSum (fun l : ℤ ↦ 1/(ray (2*l+1))^2) (π^2/27) := by
  have h := ((Equiv.addRight 1).trans (Equiv.neg ℤ)).hasSum_iff.mpr square
  convert h.div_const 4 using 1
  · ext1 l
    change 1/(ray (2*l+1))^2 = 1/(ray (-(l+1)))^2 /4
    rw [div_div]
    congr 1
    unfold ray
    push_cast
    ring
  · ring

public lemma even_half :
    HasSum (fun l : ℤ ↦ 1/(ray (2*l))^2) (π^2/9) := by
  let f := fun k : ℤ ↦ 1/(ray k)^2
  have t : HasSum (oddPart f) (π^2/27) :=
    restrict (j := fun k ↦ 2*k+1) (by intro x y e; dsimp at e; omega)
      (by intro k; omega) (fun k _ ↦ ⟨k/2,by omega⟩) odd_half
  have i : Injective (fun k : ℤ ↦ 2*k) := by intro x y e; dsimp at e; omega
  have z : ∀ k ∉ range (fun k : ℤ ↦ 2*k), f k - oddPart f k = 0 := by
    intro k h
    have a : k%2=1 := by
      by_contra e
      exact h ⟨k/2,by dsimp; omega⟩
    simp [oddPart,a]
  rw [show π^2/9 = 4*π^2/27 - π^2/27 by ring]
  refine (i.hasSum_iff z |>.mpr (square.sub t)).congr_fun ?_
  intro k
  simp [oddPart,f]

@[expose] public def size (k : ℤ) := if k%2=1 then π^2/9 else π^2/27

public lemma stripe_sum (k : ℤ) : HasSum (stripe k) (size k) := by
  unfold size
  split_ifs with h
  · refine ((Equiv.addRight (k/2+1)).hasSum_iff.mpr even_half).congr_fun ?_
    intro l
    simp only [comp_apply,Equiv.coe_addRight,stripe,show 2*(l+(k/2+1))=k+2*l+1 by omega]
  · refine ((Equiv.addRight (k/2)).hasSum_iff.mpr odd_half).congr_fun ?_
    intro l
    simp only [comp_apply,Equiv.coe_addRight,stripe,show 2*(l+k/2)+1=k+2*l+1 by omega]

end
end MandelbrotArea.AlternatingZeta
