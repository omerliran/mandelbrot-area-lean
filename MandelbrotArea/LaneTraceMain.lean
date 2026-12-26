module

public import MandelbrotArea.LaneTraceJoint
public import MandelbrotArea.LaneTraceDisk
public import MandelbrotArea.LaneTraceEnds
public import MandelbrotArea.LaneTraceDirection
public import MandelbrotArea.LaneTraceUnmarked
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
# Framing the trace of the actual capped rectangles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {l k : Lane S} {u t r v : I}
  {i j : Idx} {x y z : ℂ} {C : ℂ → ℂ} {K : Set ℂ} {a b : Bool}
  {P : Gates S} {w : I}

/-- The actual closed bands and their radial caps, swept simultaneously. -/
@[expose] public def Gates.sweep (P : Gates S) : Sweep (Lane S) S.marks where
  atPt l p := P.path l p.1 p.2
  cont := P.cont
  start := P.start
  finish := P.finish
  away := P.away
  joint _ _ _ _ _ _ := P.joint

public theorem Gates.on_trace (P : Gates S) (l : Lane S) (u t : I) :
    P.path l u t ∈ P.sweep.trace u :=
  P.sweep.trace_mem l u t

public theorem Gates.spokes (P : Gates S) (u : I) (i : Idx) :
    Spokes (S.chart i) (P.sweep.trace u) := by
  intro z m n h
  obtain ⟨f,g⟩ := Layout.chart_unmarked P.apart i m n
  obtain ⟨l,t,s,e⟩ := P.sweep.trace_cases h g
  change P.path l u t = S.chart i z at e
  obtain ⟨a,r,d,c⟩ := P.disk_time s (e.symm ▸ f)
  obtain ⟨v,w⟩ := (P.point l a).from_chart d m (e.symm.trans c)
  refine ⟨_,(P.point l a).unit u,⟨r,v⟩,fun q => ?_⟩
  rw [w,← P.at_cap]
  exact P.on_trace _ _ _

public theorem Gates.framed [Fintype Idx] (P : Gates S) (s : u ∈ Ioo (0 : I) 1) :
    ∃ a : ℝ, (a : ℂ) ∉ P.sweep.trace u ∧
      Framed (invertAt a '' S.marks) (invertAt a '' P.sweep.trace u) := by
  let _ := Lane.finite S
  exact P.sweep.diagram s (P.spokes u)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
