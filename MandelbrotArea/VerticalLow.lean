module

public import MandelbrotArea.VerticalBasic

/-!
# Low tails from continuous endpoint values on the lifted arcs
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {v : I → ℂ}

public theorem low_of_endpoint (c : Continuous v) (u : MapsTo v (Ioo 0 1) disk)
    (a : v 0 ∈ X.arc) : LowStart X v := by
  intro r p
  have height : (X.place (v 0)).im = 0 := X.orient.to_axis a
  have cont : ContinuousAt (fun s => (X.place (v s)).im) 0 :=
    Complex.continuous_im.continuousAt.comp ((X.orient.axis_reg _ a).continuousAt.comp c.continuousAt)
  have near := cont.preimage_mem_nhds (Iio_mem_nhds (height.trans_lt p))
  obtain ⟨t, bounds, sub⟩ :=
    exists_Ico_subset_of_mem_nhds' near (show (0 : I) < 1 from zero_lt_one)
  exact ⟨t, bounds.1, fun _ h =>
    ⟨u ⟨h.1, h.2.trans_le bounds.2⟩, sub ⟨h.1.le, h.2⟩⟩⟩

public theorem finish_of_endpoint (c : Continuous v) (u : MapsTo v (Ioo 0 1) disk)
    (a : v 1 ∈ Y.arc) : LowFinish Y v := by
  apply LowStart.reverse
  refine low_of_endpoint (c.comp unitInterval.continuous_symm) (fun _ h => u (reverse_time h)) ?_
  rwa [comp_apply, unitInterval.symm_zero]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
