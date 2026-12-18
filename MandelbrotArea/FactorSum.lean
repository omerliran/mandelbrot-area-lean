module

public import MandelbrotArea.FactorRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Evaluating simultaneous tests without any conditional rearrangement
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors
noncomputable section

variable {α ι : Type} [Fintype ι] {r : ℕ} {a : ℝ}

open Classical in
@[expose] public def select (w : α → ℝ) (d : α → ι → ℤ) (x : α) :=
  if ∀ j, d x j = 0 then w x else 0

@[expose] public def charge (w : α → ℝ) (d : α → ι → ℤ) (r : ℕ) (x : α) :=
  ‖w x‖ / (size (d x):ℝ)^r

@[expose] public def expand (w : α → ℝ) (d : α → ι → ℤ) (r : ℕ)
    (u : α × (ι → Fin (2*r) → ℕ)) := w u.1 * batch r (d u.1) u.2

variable {d : α → ι → ℤ} {w : α → ℝ}

public lemma charge_nn (x : α) : 0 ≤ charge w d r x := by unfold charge; positivity

public theorem expandable (h : Summable (charge w d r)) : Summable (expand w d r) := by
  rw [← summable_norm_iff,summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun x ↦ ?_,?_⟩
  · simp only [expand,norm_mul]
    exact (batch_mass _ _).summable.mul_left _
  refine (h.mul_right ((cap^r)^Fintype.card ι)).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg (fun _ ↦ norm_nonneg _)) ?_
  intro x
  simp only [expand,norm_mul,tsum_mul_left,charge]
  have p : (0:ℝ) < size (d x) := Nat.cast_pos.mpr (size_pos _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (cost_bound r _) (norm_nonneg _)

public theorem expansion (p : 0 < r) (h : Summable (charge w d r))
    (s : HasSum (select w d) a) :
    HasSum (expand w d r) (a * scale r (Fintype.card ι)) := by
  have u := expandable h
  have b (x : α) : HasSum (fun k ↦ expand w d r (x,k))
      (select w d x * scale r (Fintype.card ι)) := by
    convert (batch_sum p (d x)).mul_left (w x) using 1
    · rfl
    unfold select
    split <;> simp
  rw [← (u.hasSum.prod_fiberwise b).unique (s.mul_right _)]
  exact u.hasSum

public theorem natural_charge {b : α → ℕ}
    (x : α) :
    charge (fun x ↦ 1/(b x:ℝ)) d r x = 1/((b x:ℝ) * (size (d x):ℝ)^r) := by
  rw [charge,Real.norm_eq_abs,abs_of_nonneg (one_div_nonneg.mpr
    (Nat.cast_nonneg _)),div_div]

end
end MandelbrotArea.Factors
