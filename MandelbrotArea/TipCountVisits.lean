module

public import MandelbrotArea.TipCountGap

/-!
# Counting critical visits by complete turns
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m j n : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}

/-- The turn number increases strictly between successive critical visits. -/
public theorem criticalTimes_bound (c : Cycles m x P) (a : ℂ) (q : j ≤ n*(m+1)) :
    (criticalTimes x P j a).card ≤ n := by
  have into : MapsTo (fun l => l/(m+1)) (↑(criticalTimes x P j a)) (↑(Finset.range n)) := by
    intro l h
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr
      ((mem_criticalTimes.mp h).1.trans_le q))
  have step : StrictMonoOn (fun l => l/(m+1)) (↑(criticalTimes x P j a)) := by
    intro l h u k p
    have gap := Nat.div_le_div_right (c := m+1) (critical_gap c p h k)
    rw [Nat.add_div_right _ (Nat.succ_pos m)] at gap
    exact gap
  exact (Finset.card_le_card_of_injOn _ into step.injOn).trans_eq (Finset.card_range n)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
