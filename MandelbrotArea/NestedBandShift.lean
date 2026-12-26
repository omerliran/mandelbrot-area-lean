module

public import MandelbrotArea.NestedBandBasic
import MandelbrotArea.LowCollarPeriod

/-!
# Integral increment of a matched strip lift

In the lower half the fiber rule gives an integer translation at one
pair of points. Uniqueness of lifts extends it over the full strip.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {B D : Layout Idx} {i : Idx} {a : ℝ} {f : ℂ → ℂ}

public theorem LowMatch.shift (d : LowMatch B D i a f) (h : a < 1/2) :
    ∃ n : ℤ, StripShift f 1 (B.width i) (n*D.width i) := by
  have step (z : ℂ) (w : z ∈ band 1) :
      D.strip i (f (z+B.width i)) = D.strip i (f z) := by
    rw [d.over _ ((band_shift _ _ _).mpr w),d.over _ w]
    exact (B.turn i).project_step B.cover w
  obtain ⟨δ,p,m⟩ := d.low
  obtain ⟨x,s⟩ := (band_connected (lt_min one_pos p)).nonempty
  have u := band_thin (min_le_left 1 δ) s
  have v := band_thin (min_le_right 1 δ) s
  have k : MapsTo f (band δ) (band (1/2)) := m.mono_right (band_thin h.le)
  obtain ⟨n,e⟩ := (D.fibers i (k ((band_shift _ (B.width i) _).mpr v)) (k v)).mp (step x u)
  exact ⟨n,D.extend_period i one_pos (B.width_pos i) d.analytic d.into step u e⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
