module

public import MandelbrotArea.PrimaryMotionBasic
import MandelbrotArea.CommonReturnAlong
import MandelbrotArea.ReturnFrameOrbit

/-!
# Persistence of compact sets in moving physical charts
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {φ : ℂ → ℂ} {K : Set ℂ}

/-- Compact subsets of a limiting physical chart remain inside the moving charts. -/
public theorem physical_persists (u : Ultrafilter ℂ) (l : (u : Filter ℂ) ≤ 𝓝 x)
    {A : ℂ → ℂ → ℂ} (v : dyn x m ≠ 0) (a : DiskMap φ (φ '' disk))
    (h : ∀ᶠ y in (u : Filter ℂ), DiskMap (A y) (A y '' disk))
    (c : TendstoLocallyUniformlyOn A φ (u : Filter ℂ) disk)
    (k : IsCompact K) (s : K ⊆ physical m x '' (φ '' disk)) :
    ∀ᶠ y in (u : Filter ℂ), K ⊆ physical m y '' (A y '' disk) := by
  by_contra bad
  let Z := fun y ↦ Classical.epsilon fun z ↦ z ∈ K ∧ z ∉ physical m y '' (A y '' disk)
  have miss : ∀ᶠ y in (u : Filter ℂ), Z y ∈ K ∧ Z y ∉ physical m y '' (A y '' disk) := by
    filter_upwards [Ultrafilter.eventually_not.mpr bad] with y hy
    exact Classical.epsilon_spec (not_subset.mp hy)
  have mem : K ∈ u.map Z := Ultrafilter.mem_map.mpr (miss.mono fun _ e ↦ e.1)
  obtain ⟨z, hz, lim⟩ := k.ultrafilter_le_nhds' _ mem
  rw [Ultrafilter.coe_map] at lim
  have tz : Tendsto Z (u : Filter ℂ) (𝓝 z) := lim
  have dy : Tendsto (fun y ↦ dyn y m) (u : Filter ℂ) (𝓝 (dyn x m)) :=
    dyn_tendsto m (tendsto_id.mono_left l)
  have inside : z * dyn x m ∈ φ '' disk := by
    obtain ⟨w, hw, eq⟩ := s hz
    rwa [← eq, physical, div_mul_cancel₀ _ v]
  have hit := (inverse_move a h c inside (tz.mul dy)).1
  obtain ⟨y, ⟨_, out⟩, hy, ne⟩ := (miss.and (hit.and (dy.eventually_ne v))).exists
  exact out ⟨_, hy, mul_div_cancel_right₀ _ ne⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
