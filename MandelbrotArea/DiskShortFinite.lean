module

public import MandelbrotArea.DiskShortBasic

/-!
# Finitely many disjoint gaps of uniformly positive length
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {ε : ℝ}

public theorem finite_separated_gaps {S : Set (ℝ × ℝ)} (e : 0 < ε)
    (u : ∀ z ∈ S, (0 : ℝ) ≤ z.1 ∧ z.2 ≤ 1 ∧ ε ≤ z.2-z.1)
    (v : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → z.2 ≤ w.1 ∨ w.2 ≤ z.1) : S.Finite := by
  let cell (z : ℝ × ℝ) := ⌊z.1 / ε⌋₊
  have maps : MapsTo cell S (Iic ⌊(1 : ℝ) / ε⌋₊) := by
    intro z hz
    obtain ⟨_, upper, len⟩ := u z hz
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) e.le)
  have before (z w : ℝ × ℝ) (hz : z ∈ S) (sep : z.2 ≤ w.1) : cell z < cell w := by
    obtain ⟨lower, _, len⟩ := u z hz
    have scale : z.1 / ε + 1 ≤ w.1 / ε := by
      rw [← div_self e.ne', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) e.le
    have step := Nat.floor_mono scale
    rw [Nat.floor_add_one (div_nonneg lower e.le)] at step
    exact step
  refine Set.Finite.of_injOn maps ?_ (finite_Iic _)
  intro z hz w hw eq
  by_contra ne
  rcases v z hz w hw ne with h | h
  · exact (before z w hz h).ne eq
  · exact (before w z hw h).ne eq.symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
