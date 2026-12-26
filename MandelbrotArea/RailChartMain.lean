module

public import MandelbrotArea.RailChartAnalytic
public import MandelbrotArea.RailChartInverse
public import MandelbrotArea.RailChartTransition
public import MandelbrotArea.RailChartShort
public import MandelbrotArea.RailChartBuffered
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Selecting flanks in the actual auxiliary lift
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {U V W J K T : Set ℝ} {a b x y s r t : ℝ} {h : ℕ}
  {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {G P : ℂ → ℂ} {Y Z : Set ℂ}
  {U' W' K' : Set ℝ} {R : Set (ℝ × ℝ)}
  {F H : ℂ → ℂ} {z w : ℂ}
open scoped ENNReal
variable {D Z Y₀ : Set ℂ} {f : ℂ → ℂ}
  {n : ℕ} {x₀ : ℂ} {i : Idx} {E' : Passage A}
  {G' F' : ℂ → ℂ} {Z₀ Y₁ : Set ℂ} {j : Idx}
  {u v c d : ℝ}

/-- Apply the pair area estimate to two actual charts. The inverse
chart is used just on the intersection of the two images. -/
public theorem RailChart.pair_bound (l : RailChart K F) (r₀ : RailChart K' H)
    (m : volume K ≠ ⊤) (n₀ : volume K' ≠ ⊤)
    (v : volume.real K ≤ 24) (u : volume.real K' ≤ 24) :
    volume (crossPairs F H K K') ≤ 48 := by
  have e := paired_domain (rowBand_open l.good) l.reg.continuousOn r₀.open_image
  obtain ⟨p,q,b⟩ := l.transition r₀
  refine crossPairs_area m n₀ v u e.measurableSet ?_ inter_subset_left p q b
  intro z t
  exact ((r₀.inverse _ t.2).comp (l.reg z t.1)).differentiableAt

/-- Choose the two pairs after both lifts have been fixed. Each
side belongs to the appropriate group of first arrivals. -/
public theorem LiftedLane.select_pair (l : LiftedLane E B x₀ n D P G F J i Y)
    (r₀ : LiftedLane E' B x₀ n D P G' F' T j Y₁)
    (p : s ∈ bufferedBase (E.earlyBase B P G J h Z))
    (q : t ∈ bufferedBase (E'.earlyBase B P G' T h Z)) :
    ∃ a ∈ E.earlyBase B P G J h Z, ∃ b ∈ E.earlyBase B P G J h Z,
    ∃ c ∈ E'.earlyBase B P G' T h Z, ∃ d ∈ E'.earlyBase B P G' T h Z,
    s ∈ Ioo a b ∧ t ∈ Ioo c d ∧
    Disjoint (openRail (G ∘ E.start.chart) a ∪ openRail (G ∘ E.start.chart) b)
      (openRail (G' ∘ E'.start.chart) c ∪ openRail (G' ∘ E'.start.chart) d) :=
  select_rails Passage.earlyBase_sub Passage.earlyBase_sub l.base_finite r₀.base_finite
    l.good r₀.good p q fun _ z _ w a₀ b₀ =>
    (l.rail_chart a₀ z).pair_bound (r₀.rail_chart b₀ w)
      (measure_ne_top_of_subset z l.base_finite) (measure_ne_top_of_subset w r₀.base_finite)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
