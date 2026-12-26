module

public import MandelbrotArea.StripArcBasic

/-!
# Departure heights in the starting and opposite strips
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {S : Layout Idx} {X D : Side S} {g : ℂ → ℂ} {v : I → ℂ}

public theorem LowStart.low (h : LowStart X v) : LowDeparture (X.place ∘ v) := by
  intro δ p
  obtain ⟨u, a, b⟩ := h δ p
  filter_upwards [Ioo_mem_nhdsGT a] with t m
  exact ⟨(X.orient.to_band (b m).1).1, (b m).2⟩

public theorem LowStart.high (h : LowStart X v) (e : X.arc ≠ D.arc) :
    HighDeparture (D.place ∘ v) := by
  intro δ p
  obtain ⟨u, a, b⟩ := h (1 - δ) (sub_pos.mpr p)
  filter_upwards [Ioo_mem_nhdsGT a] with t m
  have l := b m
  exact lt_of_add_lt_add_left ((lt_sub_iff_add_lt.mp l.2).trans (X.height_sum D e l.1))

public theorem LowStart.high_move (h : LowStart X v) (e : X.arc ≠ D.arc)
    (d : ClosedDeck S.proj g) : HighDeparture ((D.move d).place ∘ (g ∘ v)) := by
  intro δ p
  obtain ⟨u, a, b⟩ := h 1 one_pos
  filter_upwards [Ioo_mem_nhdsGT a, h.high e δ p] with t m k
  change δ < ((D.move d).place (g (v t))).im
  rw [D.move_height d (b m).1]
  exact k

end MandelbrotArea.Periods.Renorm.Coverage.Surface
