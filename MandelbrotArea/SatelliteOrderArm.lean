module

public import MandelbrotArea.SatelliteOrderBasic

/-!
# Exact central periods from intersections of translated tiles
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage
open Julia Envelope Fan

variable {c : ℂ} {q i j : ℕ} {U V : Set ℂ}

public theorem contact_mark (s : Level c q U V) (u : i < j) (v : j < q)
    (b : ¬ Disjoint (tile c q U i) (tile c q U j)) :
    ∃ d x, 0 < d ∧ d ∣ q ∧ d ∣ j-i ∧ x ∈ filled ((quad c)^[q]) U ∧ ExactMark c x d := by
  obtain ⟨d, x, g⟩ := grouping s
  obtain ⟨y, a, e⟩ := not_disjoint_iff_nonempty_inter.mp b
  have div : d ∣ j-i := (Nat.modEq_iff_dvd' u.le).mp (g.residue (u.trans v) v a e)
  have lt := Nat.le_of_dvd (Nat.sub_pos_of_lt u) div
  have ne : d ≠ q := by omega
  refine ⟨d, x, g.pos, g.divides, div, g.inside, (g.marked.resolve_left ne).eq, ?_⟩
  intro n p l h
  have small := (show IsPeriodicPt (quad c) n x from h).minimalPeriod_le p
  rw [g.period s ne] at small
  exact l.not_ge small

end MandelbrotArea.Periods.Renorm.Coverage
