module

public import MandelbrotArea.BoundaryTrailBasic
import MandelbrotArea.CommonReturnTrailMove
import MandelbrotArea.CommonReturnAlong
import MandelbrotArea.ReturnFrameOrbit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Persistence of paths with a fixed finite itinerary

Compare each iterate at a moving path time in inverse source coordinates.
The strict bound on these coordinates is open, including for radius one.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m i j : ℕ} {x : ℂ} {r : ℝ} {ψ : ℂ → ℂ} {P : ℂ → ℂ → ℂ} {γ : C(I,ℂ)}

/-- A path staying inside a chart through time `j` still does so after shifting
the marked endpoint and moving the chart along the given ultrafilter. -/
public theorem cut_move (u : Ultrafilter ℂ) (l : (u : Filter ℂ) ≤ 𝓝 x)
    (v : dyn x m ≠ 0) (a : DiskMap ψ (ψ '' disk))
    (p : ∀ᶠ y in (u : Filter ℂ), DiskMap (P y) (P y '' disk))
    (d : TendstoLocallyUniformlyOn P ψ (u : Filter ℂ) disk) (q : r ≤ 1)
    (s : γ ∈ trails 0 ((mark m i).eval x) (cut m x (ψ '' ball 0 r) j)) :
    ∀ᶠ y in (u : Filter ℂ), shiftPath (fun _ => 0) (mark m i).eval x y γ ∈
      trails 0 ((mark m i).eval y) (cut m y (P y '' ball 0 r) j) := by
  have co : Continuous (mark m i).eval := (mark m i).continuous
  have sub : ball (0 : ℂ) r ⊆ disk := ball_subset_ball q
  have step : ∀ᶠ y in (u : Filter ℂ), ∀ t,
      shiftPath (fun _ ↦ 0) (mark m i).eval x y γ t ∈ cut m y (P y '' ball 0 r) j := by
    refine shift_range u l continuous_const co ?_
    intro t T ht
    let Z := fun y ↦ shiftPath (fun _ ↦ 0) (mark m i).eval x y γ (T y)
    have it (k : ℕ) : Tendsto (fun y ↦ (normalized m y)^[k] (Z y)) (u : Filter ℂ)
        (𝓝 ((normalized m x)^[k] (γ t))) := by
      induction k with
      | zero => exact shift_eval u l (continuous_const (y := (0 : ℂ))) co γ ht
      | succ k ih =>
        simp only [iterate_succ_apply']
        exact normalized_tendsto m v (tendsto_id.mono_left l) ih
    refine (eventually_all_finite (finite_Iic j)).mpr ?_
    intro k hk
    have mem := s.2.2 t k hk
    obtain ⟨inside, lim⟩ := inverse_move a p d (image_mono sub mem) (it k)
    have coord : invFunOn ψ disk ((normalized m x)^[k] (γ t)) ∈ ball 0 r := by
      obtain ⟨w, hw, eq⟩ := mem
      rwa [← eq, a.bij.invOn_invFunOn.1 (sub hw)]
    filter_upwards [inside, lim.eventually (isOpen_ball.mem_nhds coord)] with y hy bound
    exact ⟨_, bound, invFunOn_eq hy⟩
  filter_upwards [step] with y hy
  have ends := shift_ends (a' := fun _ ↦ 0) (c' := (mark m i).eval) s.1 s.2.1 y
  exact ⟨ends.1, ends.2, hy⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
