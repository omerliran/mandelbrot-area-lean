module

public import MandelbrotArea.RailChartBasic
import Mathlib.Tactic.NormNum

/-!
# Finite base width and separation of a buffered target from the starting island
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval ENNReal

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {x₀ : ℂ} {n h : ℕ} {D Y Z : Set ℂ} {P G F : ℂ → ℂ}
  {J : Set ℝ} {i : Idx} {s : ℝ}

public theorem LiftedLane.base_finite (l : LiftedLane E B x₀ n D P G F J i Y) :
    volume J ≠ ⊤ :=
  measure_ne_top_of_subset l.sub isCompact_Icc.measure_lt_top.ne

public theorem LiftedLane.start_apart (l : LiftedLane E B x₀ n D P G F J i Y)
    (g : s ∈ bufferedBase (E.earlyBase B P G J h Z)) :
    Z ∈ B.lifted P ∧ Disjoint Y Z := by
  obtain ⟨U, sub, _, _, _, _, width, _⟩ := bufferedBase_extract g
  have nz : volume.real U ≠ 0 := by rw [width]; norm_num
  obtain ⟨a, ha⟩ := nonempty_of_measureReal_ne_zero nz
  obtain ⟨t, hit⟩ := sub ha
  exact ⟨hit.target, (l.distinct hit.target hit.first).symm⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
