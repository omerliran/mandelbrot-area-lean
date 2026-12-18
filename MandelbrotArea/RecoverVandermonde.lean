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
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Finite uniqueness from power tests at the centers
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

public theorem finite_power_test {ι : Type} {s : Finset ι} {a h : ι → ℂ} (u : Injective a)
    (e : ∀ m < s.card, ∑ i ∈ s, h i * a i ^ m = 0) :
    ∀ i ∈ s, h i = 0 := by
  let E := s.equivFin.symm
  let f (i : Fin s.card) := a (E i).val
  let v (i : Fin s.card) := h (E i).val
  have b : Injective f := u.comp (Subtype.val_injective.comp E.injective)
  have d : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero b
    intro i
    specialize e i.val i.isLt
    rw [← Finset.sum_finset_coe] at e
    exact (E.sum_comp (fun j ↦ h j.val * a j.val ^ i.val)).trans e
  intro i t
  obtain ⟨j,m⟩ := E.surjective ⟨i,t⟩
  have w : h (E j).val = 0 := congrFun d j
  rwa [m] at w

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
