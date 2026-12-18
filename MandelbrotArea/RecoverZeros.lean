module

public import MandelbrotArea.RecoverBudget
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The cancellations in reciprocal derivative rows at infinity
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}

public lemma roots_card (n : ℕ) : (roots n).card = 2^n := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective,image_roots,
    CenterCount.card (Nat.zero_le _)]

public lemma factor_original (n : ℕ) : ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
    F 0 = (2:ℂ)⁻¹^n ∧ original n = fun z ↦ z^(degreeOffset n) * F z := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ 1,analyticAt_const,(pow_zero _).symm,
      by rw [original_base]; simp [degreeOffset]⟩
  | succ n ih =>
    obtain ⟨F,p,t,b⟩ := ih
    have w := (reverse_analytic n).fun_inv (by rw [reverse_zero]; exact one_ne_zero)
    refine ⟨fun z ↦ F z * 2⁻¹ * (reverseOrbit n z)⁻¹,
      (p.fun_mul analyticAt_const).fun_mul w,by simp only [t,reverse_zero,inv_one,mul_one,pow_succ],?_⟩
    funext z
    have e : z^n * reversed z n = z^degreeOffset n * F z := congrFun b z
    rw [original,reversed,degreeOffset,pow_succ z n,pow_succ z (degreeOffset n+degreeOffset n),
      pow_add]
    linear_combination (z * 2⁻¹ * z^degreeOffset n * (reverseOrbit n z)⁻¹) * e

public lemma zeros (n m : ℕ) (l : m ≤ degreeOffset n) :
    inverseTable residue n m =
      if m = degreeOffset n then (2:ℂ)⁻¹^n else 0 := by
  obtain ⟨F,p,t,b⟩ := factor_original n
  rw [inverse_eq,b,coeff_shift p]
  rcases l.eq_or_lt with rfl|v
  · rw [ite_eq_left le_rfl,Nat.sub_self,Reversion.zero,t,ite_eq_left rfl]
  rw [ite_eq_right v.not_ge,ite_eq_right v.ne]

/-- One condition per center in each row. All right sides are zero beyond the first row. -/
@[expose] public def Normal (A : Data) (N : ℕ) :=
  ∀ n < N, ∀ m < (roots n).card,
    inverseTable A (n+1) (m+1) = if n = 0 then (2:ℂ)⁻¹ else 0

public theorem normalized (N : ℕ) : Normal residue N := by
  intro n _ m l
  rw [roots_card,← offset] at l
  cases n with
  | zero =>
    rw [degreeOffset] at l
    rw [show m = 0 by omega,zeros _ _ (by decide)]
    simp [degreeOffset]
  | succ n =>
    rw [degreeOffset] at l
    have t : m+1 < degreeOffset (n+1+1) := by rw [degreeOffset,degreeOffset]; omega
    rw [zeros _ _ t.le,ite_eq_right t.ne,ite_eq_right (by omega)]

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
