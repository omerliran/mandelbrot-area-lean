module

public import MandelbrotArea.IslandHullMain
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
# Lifting a full bottom and the retained verticals together
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {a b r s t u v : ℝ} {U K B W D Y : Set ℂ} {x y z : ℂ}
  {F G P : ℂ → ℂ} {n : ℕ}

/-- The same lift along every retained vertical, including its ends. -/
@[expose] public def Passage.rise (E : Passage S) (G : ℂ → ℂ) (s t : ℝ) :=
  G (E.leaf s t)

/-- Keep the entire bottom arc, including points under deleted verticals. -/
@[expose] public def Passage.foot (E : Passage S) (G : ℂ → ℂ) (s : ℝ) :=
  E.rise G s 0

/-- A comparison between two feet. The complementary connector
can have multiple intersections and need not be an arc. -/
@[expose] public def Passage.joinTrace (E : Passage S) (G : ℂ → ℂ)
    (D : Set ℂ) (a b : ℝ) :=
  D ∪ E.foot G '' Icc a b

public theorem Recovered.box_cont (h : Recovered x n P (E.physical J) G F) :
    ContinuousOn (G ∘ E.start.chart) (E.retained J) :=
  h.lift.cont.comp (E.box_cont.mono (E.retained_sub J))
    (fun _ i => mem_image_of_mem _ i)

public theorem Recovered.box_left (h : Recovered x n P (E.physical J) G F) :
    EqOn (F ∘ (G ∘ E.start.chart)) E.start.chart (E.retained J) :=
  fun _ i => h.left (mem_image_of_mem _ i)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
