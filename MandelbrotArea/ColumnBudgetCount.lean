module

public import MandelbrotArea.ColumnBudgetSum
public import MandelbrotArea.ColumnBudgetCost
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Uniform count of unoriented passages of span above two
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}

/-- Bound for any list of distinct ordered deck classes. -/
public theorem Passage.ordered_budget [Fintype Idx] [Fintype Λ]
    (e : Λ → Passage S) (a : ∀ i, 2 < (e i).span)
    (d : Pairwise fun i j => ¬ (e i).related (e j)) :
    Fintype.card Λ * (99/100 : ℝ) ≤ 2 * π * Fintype.card Idx := by
  calc
    _ = ∑ _i : Λ, (99/100 : ℝ) := by simp
    _ ≤ ∑ i, S.mass (e i).patch :=
      Finset.sum_le_sum fun i _ => ((e i).patch_cost (a i)).le
    _ ≤ _ := S.sum_mass (fun i => (e i).patch) (fun i => (e i).patch_meas)
      (fun i => (e i).patch_in) (fun _ _ h => patch_disjoint (d h))

/-- Count both orientations, even when the ends belong to the same
physical hole. No assumption of finiteness on the entire set of passages. -/
public theorem Passage.count [Fintype Idx] [Fintype Λ]
    (e : Λ → Passage S) (a : ∀ i, 2 < (e i).span)
    (d : Pairwise fun i j => ¬ (e i).paired (e j)) :
    (Fintype.card Λ : ℝ) ≤ 16/5 * Fintype.card Idx := by
  have b := ordered_budget (fun i : Λ × Bool => (e i.1).direct i.2)
    (fun i => by rw [direct_span]; exact a i.1) (direct_apart e d)
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at b
  have l := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (Nat.cast_nonneg (α := ℝ) (Fintype.card Idx))
  linarith only [b,l,Nat.cast_nonneg (α := ℝ) (Fintype.card Idx)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
