module

public import MandelbrotArea.LiftedArcBasic
import MandelbrotArea.EndStripBand

/-!
# Agreement of lifts on the boundary line
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {ε : ℝ} {P f g u v : ℂ → ℂ}

public theorem axis_eq (t : 0 < ε) (a : ∀ z ∈ axis, ContinuousAt f z)
    (b : ∀ z ∈ axis, ContinuousAt g z) (e : EqOn f g (band ε)) : EqOn f g axis := by
  intro z i
  have : NeBot (𝓝[band ε] z) := mem_closure_iff_nhdsWithin_neBot.mp (band_near t i)
  have same : f =ᶠ[𝓝[band ε] z] g := by
    filter_upwards [self_mem_nhdsWithin] with x j using e j
  exact tendsto_nhds_unique_of_eventuallyEq (a z i).continuousWithinAt
    (b z i).continuousWithinAt same

public theorem Bank.pass (d : Bank ε u) (q : Bank ε v) (w : ClosedDeck P g) (n : ℤ)
    (e : ∀ z ∈ band ε, g (u z) = v (z + (n:ℂ))) :
    ∀ z ∈ axis, g (u z) = v (z + (n:ℂ)) := by
  have left (z : ℂ) (i : z ∈ axis) : ContinuousAt (g ∘ u) z :=
    (w.regular (u z) (mem_closedBall_zero_iff.mpr (d.unit z i).le)).continuousAt.comp
      (d.regular z i).continuousAt
  have right (z : ℂ) (i : z ∈ axis) : ContinuousAt (fun y ↦ v (y + (n:ℂ))) z := by
    have j : z + (n:ℂ) ∈ axis := by simpa [axis] using i
    exact (q.regular _ j).continuousAt.comp (f := fun y : ℂ ↦ y + (n:ℂ))
      (continuousAt_id.add continuousAt_const)
  exact fun _ i ↦ axis_eq d.pos left right (fun z j ↦ e z j) i

/-- Integer translation maps the whole boundary line onto itself. -/
public theorem Bank.push (d : Bank ε u) (q : Bank ε v) (w : ClosedDeck P g) (n : ℤ)
    (e : ∀ z ∈ band ε, g (u z) = v (z + (n:ℂ))) :
    g '' shore u = shore v := by
  have h := d.pass q w n e
  apply Subset.antisymm
  · rintro _ ⟨_,⟨z,i,rfl⟩,rfl⟩
    exact ⟨z + (n:ℂ),by simpa [axis] using i,(h z i).symm⟩
  rintro _ ⟨z,i,rfl⟩
  have j : z - (n:ℂ) ∈ axis := by simpa [axis] using i
  exact ⟨_,⟨_,j,rfl⟩,by rw [h _ j,sub_add_cancel]⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
