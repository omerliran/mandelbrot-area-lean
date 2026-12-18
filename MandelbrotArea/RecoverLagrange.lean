module

public import MandelbrotArea.RecoverZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Inverting center power tests by finite Lagrange interpolation
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

open scoped Classical

/-- Apply the inverse transpose of the Vandermonde matrix to a vector of power tests. -/
@[expose] public def solve (n : ℕ) (v : ℕ → ℂ) (a : ℂ) :=
  ∑ m ∈ Finset.range (roots n).card, (Lagrange.basis (CenterCount.params n 0) id a).coeff m * v m

public theorem solve_at {a : ↑centers} (p : a ∈ roots n) (v : ↑centers → ℂ) {t : ℕ → ℂ}
    (h : ∀ m < (roots n).card, t m = ∑ b ∈ roots n, v b * b.val^m) :
    solve n t a.val = v a := by
  let s := CenterCount.params n 0
  let P := Lagrange.basis s id a.val
  have u : a.val ∈ s := Finset.mem_preimage.mp p
  have e : P.natDegree < (roots n).card := by
    rw [show P = Lagrange.basis s id a.val from rfl,Lagrange.natDegree_basis
      injective_id.injOn u,show s = CenterCount.params n 0 from rfl,← image_roots,
      Finset.card_image_of_injective _ Subtype.val_injective]
    have : 0 < (roots n).card := Finset.card_pos.mpr ⟨a,p⟩
    omega
  calc
    solve n t a.val =
        ∑ m ∈ Finset.range (roots n).card, ∑ b ∈ roots n, v b * (P.coeff m * b.val^m) := by
      apply Finset.sum_congr rfl
      intro m l
      rw [h _ (Finset.mem_range.mp l),Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ mul_left_comm _ _ _
    _ = ∑ b ∈ roots n, v b * P.eval b.val := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [Polynomial.eval_eq_sum_range' e,Finset.mul_sum]
    _ = v a := by
      rw [Finset.sum_eq_single_of_mem a p]
      · have b : P.eval a.val = 1 := Lagrange.eval_basis_self injective_id.injOn u
        rw [b,mul_one]
      intro b l d
      have z : b.val ∈ s := Finset.mem_preimage.mp l
      have w : P.eval b.val = 0 :=
        Lagrange.eval_basis_of_ne (v:=id) (fun q ↦ d (Subtype.ext q.symm)) z
      rw [w,mul_zero]

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
