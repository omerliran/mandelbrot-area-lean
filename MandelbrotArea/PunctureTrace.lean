module

public import MandelbrotArea.PunctureMain
public import MandelbrotArea.PuncturePlane
public import MandelbrotArea.PunctureAnalytic
public import MandelbrotArea.PunctureUnique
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
# Lift an entire comparison trace by its plane extension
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

/-- Lift a compact comparison without choosing a common slit domain.
The supplied plane extension misses the inverse images of the punctures.
Clipping is the identity at every point of the comparison. -/
public theorem Projection.on_trace (q : Projection (punctured V R) P)
    (p : 0 < R) (k : V.Finite) (b : V ⊆ ball 0 R)
    (c : Continuous g) (u : MapsTo g K (closedBall 0 R))
    (d : Envelope.Avoid K (g ⁻¹' V)) (w : x ∈ K) (m : y ∈ disk) (e : P y = g x) :
    ∃ G, LiftsOn P K g G ∧ G x = y := by
  have l := radialCut_maps p b le_rfl (by linarith)
  have i : EqOn (radialCut R ∘ g) g K :=
    fun _ t => radialCut_fix p (mem_closedBall_zero_iff.mp (u t))
  obtain ⟨G,h,n⟩ := q.fix_trace (punctured_open _ _ k) ((radialCut_cont p).comp c)
    (fun _ t => l t) d w m (e.trans (i w).symm)
  exact ⟨G,h.congr i,n⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
