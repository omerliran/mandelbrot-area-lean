module

public import MandelbrotArea.CommonReturnTrails
public import MandelbrotArea.CommonReturnTrailShift
import MandelbrotArea.CommonReturnAlong
import MandelbrotArea.ReturnFrameOrbit
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact

/-!
# Moving a path inside a physical chart

The inverse chart estimate applies to every converging choice of path
time after multiplying the shifted values by the dynamical scale.
Compactness of the time interval gives the whole inclusion.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {ψ : ℂ → ℂ} {γ : C(I,ℂ)} {a' c' : ℂ → ℂ}

/-- Evaluation of an adjusted path is stable even when the time moves. -/
public theorem shift_eval (u : Ultrafilter ℂ) (l : (u : Filter ℂ) ≤ 𝓝 x)
    (d : Continuous a') (e : Continuous c') (γ : C(I,ℂ)) {T : ℂ → I} {t : I}
    (v : Tendsto T (u : Filter ℂ) (𝓝 t)) :
    Tendsto (fun y => shiftPath a' c' x y γ (T y)) (u : Filter ℂ) (𝓝 (γ t)) := by
  have y : Tendsto id (u : Filter ℂ) (𝓝 x) := tendsto_id.mono_left l
  have k : Tendsto (fun z ↦ shiftPath a' c' x z γ) (u : Filter ℂ)
      (𝓝 (shiftPath a' c' x x γ)) :=
    ((shift_continuous d e x).tendsto (x,γ)).comp (y.prodMk_nhds tendsto_const_nhds)
  rw [shift_self] at k
  exact (continuous_eval.tendsto (γ,t)).comp (k.prodMk_nhds v)

/-- To cover the whole shifted path eventually, it suffices to test
the image at every converging choice of path time. -/
public theorem shift_range (u : Ultrafilter ℂ) (_l : (u : Filter ℂ) ≤ 𝓝 x)
    (_d : Continuous a') (_e : Continuous c') {D : ℂ → Set ℂ}
    (h : ∀ t, ∀ T : ℂ → I, Tendsto T (u : Filter ℂ) (𝓝 t) →
      ∀ᶠ y in (u : Filter ℂ), shiftPath a' c' x y γ (T y) ∈ D y) :
    ∀ᶠ y in (u : Filter ℂ), ∀ t, shiftPath a' c' x y γ t ∈ D y := by
  let T := fun y ↦ Classical.epsilon fun t ↦ shiftPath a' c' x y γ t ∉ D y
  have v : Tendsto T (u : Filter ℂ) (𝓝 (u.map T).lim) := (u.map T).le_nhds_lim
  filter_upwards [h _ T v] with y good
  by_contra bad
  exact Classical.epsilon_spec (not_forall.mp bad) good

/-- Paths from the returning critical value to zero persist in the
physical coordinates of a moving chart. -/
public theorem physical_move (u : Ultrafilter ℂ) (l : (u : Filter ℂ) ≤ 𝓝 x)
    {P : ℂ → ℂ → ℂ}
    (v : dyn x m ≠ 0) (a : DiskMap ψ (ψ '' disk))
    (h : ∀ᶠ y in (u : Filter ℂ), DiskMap (P y) (P y '' disk))
    (c : TendstoLocallyUniformlyOn P ψ (u : Filter ℂ) disk)
    (s : γ ∈ trails (critical m x) 0 (physical m x '' (ψ '' disk))) :
    ∀ᶠ y in (u : Filter ℂ), shiftPath (critical m) (fun _ => 0) x y γ ∈
      trails (critical m y) 0 (physical m y '' (P y '' disk)) := by
  have dy : Tendsto (fun y ↦ dyn y m) (u : Filter ℂ) (𝓝 (dyn x m)) :=
    dyn_tendsto m (tendsto_id.mono_left l)
  have step : ∀ᶠ y in (u : Filter ℂ), ∀ t,
      shiftPath (critical m) (fun _ => 0) x y γ t ∈ physical m y '' (P y '' disk) := by
    refine shift_range u l (critical_entire m).continuous continuous_const ?_
    intro t T ht
    have move := shift_eval u l (critical_entire m).continuous
      (continuous_const (y:=(0:ℂ))) γ ht
    have mem : γ t * dyn x m ∈ ψ '' disk := by
      obtain ⟨w,hw,eq⟩ := s.2.2 t
      rwa [← eq,physical,div_mul_cancel₀ _ v]
    filter_upwards [(inverse_move a h c mem (move.mul dy)).1,dy.eventually_ne v] with y hy ne
    exact ⟨_,hy,mul_div_cancel_right₀ _ ne⟩
  filter_upwards [step] with y hy
  have k := shift_ends (a':=critical m) (c':=fun _ ↦ 0) s.1 s.2.1 y
  exact ⟨k.1,k.2,hy⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
