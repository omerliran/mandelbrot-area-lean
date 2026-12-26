module

public import MandelbrotArea.DiskCoverBasic

/-!
# An interior value of a holomorphic limit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U : Set ℂ} {x : ℂ} {f : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F : ι → ℂ → ℂ}

/-- A holomorphic limit of disk-valued maps stays in the open disk
if it takes one interior value on the connected domain. -/
public theorem into_of_limit_disk (o : IsOpen U) (s : IsPreconnected U)
    (k : ∀ᶠ i in (L : Filter ι), MapsTo (F i) U disk)
    (t : TendstoLocallyUniformlyOn F f (L : Filter ι) U)
    (d : AnalyticOnNhd ℂ f U) (p : x ∈ U) (v : f x ∈ disk) : MapsTo f U disk := by
  rcases d.is_constant_or_isOpen s with ⟨_,e⟩ | op
  · intro y hy
    rwa [e y hy, ← e x p]
  have bound : f '' U ⊆ closedBall 0 1 := by
    rintro _ ⟨y,hy,rfl⟩
    exact mem_closedBall_zero_iff.mpr (le_of_tendsto (t.tendsto_at hy).norm
      (k.mono fun _ m => (mem_ball_zero_iff.mp (m hy)).le))
  have sub := interior_maximal bound (op U Subset.rfl o)
  rw [interior_closedBall'] at sub
  exact image_subset_iff.mp sub

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
