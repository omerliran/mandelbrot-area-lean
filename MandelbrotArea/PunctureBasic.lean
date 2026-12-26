module

public import MandelbrotArea.LaneRoofAvoid
public import MandelbrotArea.DiskCoverExistence
public import MandelbrotArea.DiskLiftContinuous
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
# Continuous lifts for a punctured ball
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Visits.Rescaling.Span
variable {a b x y z w : ℂ} {K U V Z H D : Set ℂ} {P Q F G g : ℂ → ℂ}
  {R r : ℝ} {X : Type} [TopologicalSpace X] {S : Set X} {f h : X → ℂ} {v : X}

/-- The cover is over a punctured ball. Clipping will only be used for
continuous comparisons outside the smaller region of interest. -/
@[expose] public def punctured (V : Set ℂ) (R : ℝ) :=
  ball (0:ℂ) (2*R) \ V

@[expose] public def radialCut (R : ℝ) (z : ℂ) :=
  (R / max R ‖z‖ : ℝ) • z

public theorem punctured_open (V : Set ℂ) (R : ℝ) (k : V.Finite) :
    IsOpen (punctured V R) :=
  isOpen_ball.sdiff k.isClosed

/-- Continuous lifting data over an arbitrary test set. -/
public structure LiftsOn (P : ℂ → ℂ) (S : Set X) (f h : X → ℂ) : Prop where
  cont : ContinuousOn h S
  into : MapsTo h S disk
  proj : ∀ x ∈ S, P (h x) = f x

public theorem LiftsOn.mono {T : Set X} (d : LiftsOn P S f h) (m : T ⊆ S) :
    LiftsOn P T f h :=
  ⟨d.cont.mono m,d.into.mono_left m,fun _ x => d.proj _ (m x)⟩

public theorem LiftsOn.congr {f' : X → ℂ} (d : LiftsOn P S f h) (e : EqOn f f' S) :
    LiftsOn P S f' h :=
  ⟨d.cont,d.into,fun _ i => (d.proj _ i).trans (e i)⟩

public theorem LiftsOn.pre {Y : Type} [TopologicalSpace Y] {T : Set Y} {u : Y → X}
    (d : LiftsOn P S f h) (c : ContinuousOn u T) (m : MapsTo u T S) :
    LiftsOn P T (f ∘ u) (h ∘ u) :=
  ⟨d.cont.comp c m,d.into.comp m,fun _ i => d.proj _ (m i)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
