module

public import MandelbrotArea.SquareSlots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Distinct lattice points from every grid increment

A slot fixes the first three coordinates. The auxiliary
witness supplied by the test may be arbitrarily large.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open PolynomialGrid MvPolynomial
variable {m : ℕ} {q : MvPolynomial (Fin 3 ⊕ Fin m) ℤ} {d : ℕ → ℕ}

public abbrev Site (d : ℕ → ℕ) := Σ n, Fin (d n)

public theorem sites (h : Codes q d) :
    ∃ X : Site d → (Fin 3 ⊕ Fin m → ℕ), Injective X ∧
      ∀ j, evalZ q (square (.inl 2) (X j)) = 0 ∧ (X j (.inl 2)+1)^2 = 4^(j.1+1) := by
  let T (j : Site d) : Fin 3 → ℕ := ![j.1,j.2.val,4^(j.1+1)-1]
  have u (j : Site d) : Slots d (T j) :=
    ⟨j.2.isLt,Nat.sub_add_cancel (show 1 ≤ 4^(j.1+1) by exact Nat.one_le_pow _ _ (by decide))⟩
  choose w v using fun j ↦ (h (T j)).1.mp (u j)
  let A (j : Site d) := Sum.elim (T j) (w j)
  have ex (j : Site d) : ∃ x, square (Sum.inl 2) x = A j := by
    obtain ⟨n,b⟩ := supported h (A j) (v j)
    let i : Fin 3 ⊕ Fin m := .inl 2
    refine ⟨fun k ↦ if k=i then n else A j k,?_⟩
    funext k
    by_cases a : k=i
    · subst k
      change square i _ i = _
      simp only [square,↓reduceIte]
      change A j i + 1 = _ at b
      nlinarith only [b]
    · change square i _ k = _
      simp [square,a]
  choose X e using ex
  refine ⟨X,?_,fun j ↦ ?_⟩
  · rintro ⟨j,b⟩ ⟨k,c⟩ he
    have l := (e ⟨j,b⟩).symm.trans ((congrArg _ he).trans (e ⟨k,c⟩))
    have t : j=k := congrFun l (.inl 0)
    subst k
    have a : b=c := Fin.ext (congrFun l (.inl 1))
    subst c
    rfl
  · rw [← sq_id,e]
    exact ⟨v j,(u j).2⟩

end
end MandelbrotArea.OrdinaryZeta
