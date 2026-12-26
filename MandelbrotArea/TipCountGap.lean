module

public import MandelbrotArea.TipCountBasic

/-!
# Separation of visits to the critical point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {m j l u : ℕ} {x a : ℂ} {P : ℂ ≃ₜ ℂ}

/-- After any visit to zero the orbit follows the distinct cyclic labels,
even if the initial point lies outside the cycle. -/
public theorem critical_gap (c : Cycles m x P) (p : l < u)
    (h : l ∈ criticalTimes x P j a) (k : u ∈ criticalTimes x P j a) :
    l + (m+1) ≤ u := by
  have ret := (mem_criticalTimes.mp k).2
  rw [← Nat.sub_add_cancel p.le, iterate_add_apply, (mem_criticalTimes.mp h).2] at ret
  by_contra short
  have t : u - l < m + 1 := by omega
  have d := c.iterate_label (Nat.zero_le m) (u-l)
  rw [iterate_zero_apply, ret, Nat.zero_add, Nat.mod_eq_of_lt t] at d
  exact (Nat.sub_pos_of_lt p).ne' (c.distinct (Nat.le_of_lt_succ t) (Nat.zero_le m) d.symm)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
