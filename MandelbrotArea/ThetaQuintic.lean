module

public import MandelbrotArea.ThetaEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Degree and the number of rejected points

At level n ≥ 3 every rejected assignment lies in a box with at
most 2^(n-3) points, independently of the number of variables.
-/

open Function Filter
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta
noncomputable section


open MvPolynomial

variable {α : Type} {D n : ℕ}

public lemma linear_degree (s : ℕ) (a : Atom (Option α)) : (linear s a).totalDegree ≤ 1 := by
  rcases a with (_|i)|k <;> simp only [linear,totalDegree_X,totalDegree_C] <;> decide

public lemma square_degree (s : ℕ) (g : Gate (Option α)) : (square s g).totalDegree ≤ 4 := by
  refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (show _ ≤ 2 from ?_))
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_add _ _).trans (max_le
      ((linear_degree _ _).trans (by decide)) ((linear_degree _ _).trans (by decide)))
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (linear_degree _ _) (linear_degree _ _))

public lemma squares_degree (s : ℕ) (l : List (Gate (Option α))) :
    (squares s l).totalDegree ≤ 4 := by
  induction l with
  | nil => simp [squares]
  | cons a l h =>
    change (square s a + squares s l).totalDegree ≤ 4
    exact (totalDegree_add _ _).trans (max_le (square_degree _ _) h)

public theorem Template.degree (t : Template) (s : ℕ) : (t.poly s).totalDegree ≤ 5 := by
  have a : (3 : MvPolynomial (Fin (2+t.m)) ℤ).totalDegree = 0 := by
    simpa using totalDegree_C (σ:=Fin (2+t.m)) (3:ℤ)
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (show _ ≤ 1 from ?_) (squares_degree s t.tests))
  refine (totalDegree_add _ _).trans (max_le (by rw [a]; decide) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact totalDegree_finsetSum_le fun _ _ ↦ by simp

@[expose] public def side (D n : ℕ) := (n-3)/D + 1

public theorem side_bound (D n : ℕ) : side D n ^ D ≤ 2^(n-3) := by
  calc
    _ ≤ (2^((n-3)/D))^D := Nat.pow_le_pow_left Nat.lt_two_pow_self _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

public theorem fits {x : Fin D → ℕ} (v : scale x ≤ n) :
    3 ≤ n ∧ ∀ i, x i < side D n := by
  unfold scale at v
  refine ⟨by omega,fun i ↦ Nat.lt_succ_of_le ?_⟩
  apply (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt i.isLt)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (Finset.single_le_sum (f:=x) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i))).trans (by omega)

end
end MandelbrotArea.LatticeTheta
