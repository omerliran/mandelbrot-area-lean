module

public import MandelbrotArea.OddKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two moments on the lattice 3k+1

The absolute values of these integers run once each over the
positive integers prime to three. This computes the second and
fourth moments without evaluating a complex special function.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.AlternatingZeta
noncomputable section


@[expose] public def ray (k : ℤ) : ℝ := 3*k+1

public lemma ray_ne (k : ℤ) : ray k ≠ 0 := by
  unfold ray
  exact_mod_cast (show 3*k+1 ≠ 0 by omega)

private def multiples (d : ℕ) (n : ℕ) : ℝ :=
  if n%3 = 0 then 1/(n:ℝ)^d else 0

private lemma remove (d : ℕ) {S : ℝ} (h : HasSum (fun n : ℕ ↦ 1/(n:ℝ)^d) S) :
    HasSum (multiples d) (S/3^d) := by
  have i : Injective (fun n : ℕ ↦ 3*n) := by intro n m e; dsimp at e; omega
  have v : ∀ n ∉ range (fun n : ℕ ↦ 3*n), multiples d n = 0 := by
    intro n k
    have l : n%3 ≠ 0 := fun e ↦ k ⟨n/3,by dsimp; omega⟩
    simp [multiples,l]
  rw [← i.hasSum_iff v]
  refine (h.div_const _).congr_fun fun n ↦ ?_
  simp only [comp_apply,multiples,Nat.mul_mod_right,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat,
    mul_pow,div_div]
  rw [mul_comm]

public theorem lattice {d : ℕ} (u : Even d) {S : ℝ}
    (h : HasSum (fun n : ℕ ↦ 1/(n:ℝ)^d) S) :
    HasSum (fun k : ℤ ↦ 1/(ray k)^d) (S-S/3^d) := by
  let f := fun n : ℕ ↦ 1/(n:ℝ)^d - multiples d n
  let j := fun k : ℤ ↦ (3*k+1).natAbs
  have i : Injective j := by
    intro k l e
    unfold j at e
    omega
  have t : ∀ n ∉ range j, f n = 0 := by
    intro n v
    have a : n%3 = 0 := by
      by_contra k
      apply v
      by_cases e : n%3 = 1
      · exact ⟨(n:ℤ)/3,by unfold j; omega⟩
      · exact ⟨-((n:ℤ)/3)-1,by unfold j; omega⟩
    simp [f,multiples,a]
  refine (i.hasSum_iff t |>.mpr (h.sub (remove d h))).congr_fun ?_
  intro k
  have l : j k % 3 ≠ 0 := by unfold j; omega
  have a : (j k:ℝ) = |ray k| := by simp [j,ray]
  simp only [comp_apply,f,multiples,l,↓reduceIte,sub_zero,a,u.pow_abs]

public theorem square : HasSum (fun k : ℤ ↦ 1/(ray k)^2) (4*π^2/27) := by
  convert lattice even_two hasSum_zeta_two using 1
  ring

public theorem fourth : HasSum (fun k : ℤ ↦ 1/(ray k)^4) (8*π^4/729) := by
  convert lattice (by decide : Even 4) hasSum_zeta_four using 1
  ring

end
end MandelbrotArea.AlternatingZeta
