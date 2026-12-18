module

public import MandelbrotArea.RecoverMoments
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
Recovering the critical orbit reciprocals by finite convolutions
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


namespace Recovery

variable {A B : Data} {x y : ℕ → ℂ}


@[expose] public def original (n : ℕ) (z : ℂ) : ℂ := z^n * reversed z n

public lemma original_at (n : ℕ) : AnalyticAt ℂ (original n) 0 :=
  (analyticAt_id.fun_pow _).fun_mul (reversed_at _)

public lemma original_base : original 0 = fun _ ↦ 1 := by
  funext z
  simp [original,reversed]

public theorem balance (n : ℕ) (z : ℂ) :
    ∑ i ∈ Finset.range n, original i z * reflected (n-i) z =
      n * original n z := by
  have e := extract_rec n (show reversed z 0 = 1 by rfl)
  have v : (∑ i ∈ Finset.range (n+1), extract i (reversed z) * reversed z (n-i)) =
      n * reversed z n := by
    rw [Finset.sum_range_succ,Nat.sub_self,show reversed z 0 = 1 from rfl,mul_one]
    exact (eq_add_of_sub_eq' e.symm).symm
  rw [← Finset.sum_range_reflect (fun i ↦ extract i (reversed z) * reversed z (n-i)),
    Finset.sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,
    extract_rec 0 (show reversed z 0 = 1 from rfl)] at v
  simp only [Nat.cast_zero,zero_mul,Finset.range_zero,Finset.sum_empty,sub_zero,add_zero] at v
  rw [original,mul_left_comm,← v,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i b
  have d := (Finset.mem_range.mp b).le
  rw [original,reflected,Nat.sub_sub_self d,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le d]
  ring

public lemma finite_coeff {ι : Type} (s : Finset ι) (G : ι → ℂ → ℂ)
    (h : ∀ j ∈ s, AnalyticAt ℂ (G j) 0) (m : ℕ) :
    coeff (fun z ↦ ∑ j ∈ s, G j z) m = ∑ j ∈ s, coeff (G j) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff]
  | @insert j s b ih =>
    simp only [Finset.sum_insert b]
    have v (i) (l : i ∈ s) := h _ (Finset.mem_insert_of_mem l)
    rw [coeff_add (h j (Finset.mem_insert_self _ _)) (Finset.analyticAt_fun_sum _ v),ih v]

@[expose] public def inverseTable (A : Data) : ℕ → ℕ → ℂ
  | 0 => unit
  | n+1 => fun m ↦ (n+1:ℂ)⁻¹ * ∑ i ∈ Finset.range (n+1),
      if _ : i < n+1 then conv (inverseTable A i) (moment A (n+1-i)) m else 0
termination_by n => n

public lemma inverse_step (A : Data) (n m : ℕ) :
    inverseTable A (n+1) m = (n+1:ℂ)⁻¹ * ∑ i ∈ Finset.range (n+1),
      conv (inverseTable A i) (moment A (n+1-i)) m := by
  rw [inverseTable]
  apply congrArg ((n+1:ℂ)⁻¹ * ·)
  exact Finset.sum_congr rfl fun _ l ↦ by rw [dite_eq_left (Finset.mem_range.mp l)]

public theorem inverse_eq (n : ℕ) :
    inverseTable residue n = coeff (original n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [inverseTable,original_base,unit_coeff]
    | succ n =>
      funext m
      have y : coeff (fun z ↦ ∑ i ∈ Finset.range (n+1),
          original i z * reflected (n+1-i) z) m =
          (n+1:ℂ) * coeff (original (n+1)) m := by
        simp only [balance,Nat.cast_succ]
        exact Reversion.scale (original_at _) _ _
      rw [finite_coeff _ (fun i z ↦ original i z * reflected (n+1-i) z)
        (fun i _ ↦ (original_at _).fun_mul (reflected_at _))] at y
      have u : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [inverse_step,← div_eq_inv_mul,div_eq_iff u,mul_comm _ ((n:ℂ)+1),← y]
      exact Finset.sum_congr rfl fun i l ↦ by
        rw [ih _ (Finset.mem_range.mp l),moment_eq,coeff_mul (original_at _) (reflected_at _)]
        rfl

end Recovery

end
end MandelbrotArea.Periods.Susceptibility
