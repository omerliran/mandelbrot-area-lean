module

public import MandelbrotArea.CircuitWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A concrete power test for all bases at least two

Use the two Pell equations of the single-fold power construction
with ℓ = 6000 and u₀ = 1681. The integer input equations contain
no height, logarithm, index or analytic parameter.
-/

open Filter Function MandelbrotArea.Explicit MandelbrotArea.PolynomialGrid MvPolynomial
open scoped Topology Real

namespace MandelbrotArea.Circuit
noncomputable section

open Value (var const)
open OAI.SingleFold

variable {α : Type} {b n c : (α → ℕ) → ℕ}

public lemma offset_iff {r : ℕ} (p : 1 ≤ r) (x n y : ℕ) :
    x+y = n+1+r*y ↔ x = n+1+(r-1)*y := by
  have l : r*y = (r-1)*y+y := by
    rw [← Nat.succ_mul,show (r-1).succ=r by omega]
  rw [l]
  omega

set_option exponentiation.threshold 6000 in
@[expose] public def pellPair (B : Value b) (N : Value n) (C : Value c)
    (i : Fin 9 → α) :
    Test (fun z ↦ PowerSystem.System cutoff 6000 1681 (b z) (n z) (c z) (z ∘ i)) := by
  let w (j) := var (i j)
  let one := const (α:=α) 1
  let u := ((((C.add one).pow 6000).mul (N.add one)).mul (B.add one)).add (const 1681)
  let r := B.mul (w 0)
  let f := (((w 2).pow 2).add ((w 3).pow 2)).eq
    (one.add ((r.pow 2).mul ((w 3).pow 2)))
  let g := (((w 4).pow 2).add ((w 5).pow 2)).eq
    (one.add (((w 0).pow 2).mul ((w 5).pow 2)))
  let j := ((w 3).add (w 6)).eq ((N.add one).add (r.mul (w 6)))
  let k := ((w 5).add (w 7)).eq ((N.add one).add ((w 0).mul (w 7)))
  let h := ((w 3).eq ((C.mul (w 5)).add (w 8))).and ((w 8).lt (w 5))
  let d := f.and (g.and (((const 0).lt (w 3)).and (((w 3).lt (w 1)).and
    (((const 0).lt (w 5)).and (((w 5).lt (w 1)).and (j.and (k.and h)))))))
  let y := ((const 2).le B).and (((w 0).eq u).and (((w 0).cut (w 1)).and d))
  refine y.congr ?_
  intro z
  unfold PowerSystem.System
  dsimp only [PowerEstimate.input,comp_apply]
  by_cases t : 2 ≤ b z
  · by_cases l : z (i 0) = (c z+1)^6000*(n z+1)*(b z+1)+1681
    · have p : 1 ≤ z (i 0) := by omega
      have m : 1 ≤ b z * z (i 0) := Nat.mul_pos (by omega) p
      rw [← offset_iff m,← offset_iff p]
    · simp only [l,false_and,and_false]
  · simp only [t,false_and]

public lemma ell_ok : 3 < (1/1200:ℝ)*(6000:ℕ)*Real.log 2 := by
  push_cast
  linarith [Real.log_two_gt_d9]

@[expose] public def exponential (B : Value b) (N : Value n) (C : Value c) :
    Test (fun z ↦ 2 ≤ b z ∧ c z = b z ^ n z) := by
  have p := pellPair (B.lift Sum.inl) (N.lift Sum.inl) (C.lift Sum.inl)
    (Sum.inr : Fin 9 → α ⊕ Fin 9)
  have k : (0:ℝ) < 1/1200 := by norm_num
  have l : 1 ≤ (6000:ℕ) := by decide
  have y : 4 ≤ (1681:ℕ) := by decide
  refine (p.hide ?_).congr ?_
  · intro x u v
    change PowerSystem.System cutoff 6000 1681 (b x) (n x) (c x) u →
      PowerSystem.System cutoff 6000 1681 (b x) (n x) (c x) v → _
    exact PowerSystem.unique k l y cutoff_bounds
  · intro x
    change (∃ w, PowerSystem.System cutoff 6000 1681 (b x) (n x) (c x) w) ↔ _
    constructor
    · rintro ⟨w,t⟩
      exact PowerSystem.sound k l y cutoff_bounds t
    · rintro ⟨t,e⟩
      rw [e]
      exact PowerSystem.complete k l y cutoff_bounds ell_ok t

public theorem count_exponential (B : Value b) (N : Value n) (C : Value c) :
    (exponential B N C).size = 61 := by rfl

end
end MandelbrotArea.Circuit
