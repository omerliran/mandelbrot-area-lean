module

public import MandelbrotArea.SquareValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Every final factor is an affine combination of individual variables and squares
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

variable {α : Type} [Fintype α] {f : (α → ℕ) → ℕ} {r : ℕ}

@[expose] public def pairDen (d : ℤ) (k : ℕ) : ℤ :=
  (2*k+1 + 2*d) * (2*k+1 - 2*d)

public lemma pair_ne (d : ℤ) (k : ℕ) : pairDen d k ≠ 0 :=
  mul_ne_zero (by omega) (by omega)

public lemma pair_inv (d : ℤ) (k : ℕ) :
    OddKernel.kernel d k = 1 / (pairDen d k:ℝ) := by
  rw [Register.factor,pairDen,one_div_mul_one_div]
  push_cast
  rfl

public abbrev Site (t : Tests f) (r : ℕ) :=
  Input α × (Rows t → Fin (2 * copies α r) → ℕ)

@[expose] public def den (t : Tests f) (i : α) (r : ℕ) (u : Site t r) : ℤ :=
  (↑(raw u.1 i)+1) * ∏ j, ∏ k, pairDen (Expr.eval u.1 (family t j)) (u.2 j k)

public theorem den_ne (t : Tests f) (i : α) (r : ℕ) (u : Site t r) : den t i r u ≠ 0 := by
  unfold den
  exact mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr (fun _ _ ↦
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pair_ne _ _))

public theorem series_term (t : Tests f) (i : α) (r : ℕ) (u : Site t r) :
    series t i r u = 1 / (den t i r u:ℝ) := by
  simp only [series,expand,weight,unitWeight,batch,diff,pair_inv,den,raw,Nat.cast_add,
    Nat.cast_one,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,Int.cast_prod,
    one_div,Finset.prod_inv_distrib,mul_inv]

end
end MandelbrotArea.Factors.Separated
