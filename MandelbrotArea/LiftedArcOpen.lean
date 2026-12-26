module

public import MandelbrotArea.LiftedArcBasic

/-!
# Local openness of a reflected lift along the real axis
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {V : Set ℂ} {x : ℂ} {ε : ℝ} {u : ℂ → ℂ}

/-- Every neighborhood of a point on the axis meets the upper band,
so the reflected map cannot be locally constant there. -/
public theorem Bank.open_at (d : Bank ε u) (i : x ∈ axis) :
    𝓝 (u x) ≤ Filter.map u (𝓝 x) := by
  apply (d.regular x i).eventually_constant_or_nhds_le_map_nhds.resolve_left
  intro h
  obtain ⟨z, e, j⟩ := mem_closure_iff_nhds.mp (band_near d.pos (x := x) i) _ h
  have eq : u z = u x := e
  exact (mem_ball_zero_iff.mp (d.inside j)).ne ((congrArg norm eq).trans (d.unit x i))

/-- Near a boundary value, points in the open disk come from the upper
band and points on the unit circle come from the axis. -/
public theorem Bank.touch (d : Bank ε u) (i : x ∈ axis) (j : V ∈ 𝓝 x) :
    ∀ᶠ w in 𝓝 (u x), (w ∈ disk → w ∈ u '' (V ∩ band ε)) ∧
      (‖w‖ = 1 → w ∈ u '' (V ∩ axis)) := by
  apply Eventually.filter_mono (d.open_at i)
  rw [eventually_map]
  have high : ∀ᶠ z in 𝓝 x, z.im < ε :=
    (isOpen_lt Complex.continuous_im continuous_const).eventually_mem
      ((show x.im = 0 from i).trans_lt d.pos)
  filter_upwards [j, high, d.outside x i] with z v h q
  rcases lt_trichotomy z.im 0 with l | e | l
  · exact ⟨fun w => ((q l).not_gt (mem_ball_zero_iff.mp w)).elim,
      fun w => ((q l).ne w.symm).elim⟩
  · exact ⟨fun w => ((mem_ball_zero_iff.mp w).ne (d.unit z e)).elim,
      fun _ => ⟨z, ⟨v, e⟩, rfl⟩⟩
  have p : z ∈ band ε := ⟨l, h⟩
  exact ⟨fun _ => ⟨z, ⟨v, p⟩, rfl⟩,
    fun w => ((mem_ball_zero_iff.mp (d.inside p)).ne w).elim⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
