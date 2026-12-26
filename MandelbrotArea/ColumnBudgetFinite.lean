module

public import MandelbrotArea.ColumnBudgetLanes
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Finiteness and cardinal bound of the entire quotient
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

/-- There are only finitely many long unoriented passages, regardless of
the size of the individual end periods. -/
public theorem Lane.finite [Fintype Idx] (S : Layout Idx) : Finite (Lane S) := by
  by_contra h
  have : Infinite (Lane S) := ⟨h⟩
  obtain ⟨t,e⟩ := Infinite.exists_subset_card_eq (Lane S) (4 * Fintype.card Idx + 1)
  have k := Passage.count (fun i : t => Lane.rep i.val) (fun i => Lane.long i.val)
    (fun _ _ ne => Lane.separate S (fun r => ne (Subtype.ext r)))
  rw [Fintype.card_coe,e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at k
  linarith only [k,Nat.cast_nonneg (α := ℝ) (Fintype.card Idx)]

public theorem Lane.card [Fintype Idx] (S : Layout Idx) [Fintype (Lane S)] :
    (Fintype.card (Lane S) : ℝ) ≤ 16/5 * Fintype.card Idx :=
  Passage.count rep long (separate S)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
