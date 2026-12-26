module

public import MandelbrotArea.BufferedPatchBasic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Passing from open buffered positions to the physical patch
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {Idx : Type} {A B : Layout Idx} {x : ℂ} {n h : ℕ}
  {U T : Set ℂ} {P : ℂ → ℂ}

public theorem BufferedLane.open_image (d : BufferedLane A B x n U P h T)
    (o : IsOpen d.positions) : IsOpen (d.E.start.chart '' d.positions) := by
  have q := d.data.rail_chart d.data.good (Subset.refl _)
  have inj : InjOn d.E.start.chart d.positions :=
    fun _ j _ k e => q.inj j.1 k.1 (congrArg d.G e)
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have reg := d.E.start.reg z hz.1.1
  have nz := inj.deriv_ne_zero o hz reg
  rw [← reg.hasStrictDerivAt.map_nhds_eq nz]
  exact Filter.image_mem_map (o.mem_nhds hz)

public theorem BufferedLane.cont (d : BufferedLane A B x n U P h T) :
    ContinuousOn d.G d.patch :=
  d.data.recovers.lift.cont.mono d.patch_sub

end MandelbrotArea.Periods.Renorm.Coverage.Surface
