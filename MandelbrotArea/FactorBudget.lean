module

public import MandelbrotArea.FactorSum
public import MandelbrotArea.LatticeDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial control of failed tests gives absolute convergence
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

open PolynomialGrid
variable {α ι : Type} [Fintype α] [Fintype ι] {c n : ℕ}
  {d : (α → ℕ) → ι → ℤ} {b : (α → ℕ) → ℕ}

@[expose] public def repeats (α : Type) [Fintype α] (n : ℕ) := 2*n*Fintype.card α + 1

@[expose] public def unitWeight (b : (α → ℕ) → ℕ) (x : α → ℕ) := 1 / (b x:ℝ)

@[expose] public def Bounded (d : (α → ℕ) → ι → ℤ) (c n : ℕ) :=
  ∀ x, (¬ ∀ i, d x i = 0) → ∀ i, x i + 1 ≤ c * size (d x)^n

public lemma budget (h : Bounded d c n) (x : α → ℕ) (e : ¬ ∀ i, d x i = 0) :
    volumeFactor x ≤ ((c:ℝ)^2)^Fintype.card α * (size (d x):ℝ)^(repeats α n) := by
  have u : volumeFactor x ≤ ∏ _ : α, ((c:ℝ) * (size (d x):ℝ)^n)^2 := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ ?_)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h x e i) _
  apply u.trans
  rw [Finset.prod_const,Finset.card_univ,mul_pow,mul_pow,← pow_mul (size (d x):ℝ) n 2,← pow_mul (size (d x):ℝ),mul_comm n 2]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ (by unfold repeats; omega)) (by positivity)
  exact_mod_cast (show 1 ≤ size (d x) from size_pos _)

public theorem bounded_charge (h : Bounded d c n) (p : ∀ x, 0 < b x)
    (s : Summable (select (unitWeight b) d)) :
    Summable (charge (unitWeight b) d (repeats α n)) := by
  let C := ((c:ℝ)^2)^Fintype.card α
  refine (s.add ((reciprocal α).mul_left C)).of_nonneg_of_le
    (fun _ ↦ charge_nn _) ?_
  intro x
  have t : (1:ℝ) ≤ b x := by exact_mod_cast (show 1 ≤ b x from p x)
  have v := volumeFactor_pos x
  have a : (1:ℝ) ≤ size (d x) := by exact_mod_cast (show 1 ≤ size (d x) from size_pos _)
  have w : (0:ℝ) < b x := by linarith
  have y : (0:ℝ) < size (d x) := by linarith
  change charge (fun x ↦ 1/(b x:ℝ)) d _ _ ≤ _
  rw [natural_charge,select]
  split_ifs with e
  · have f : 0 ≤ C := by unfold C; positivity
    exact le_add_of_le_of_nonneg (one_div_le_one_div_of_le w
      (le_mul_of_one_le_right w.le (one_le_pow₀ a))) (by positivity)
  · rw [zero_add,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) v,one_mul]
    have f : 0 ≤ C := by unfold C; positivity
    exact (budget h x e).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) t) f)

end
end MandelbrotArea.Factors
