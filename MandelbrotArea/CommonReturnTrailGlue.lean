module

public import MandelbrotArea.CommonReturnTrails
import MandelbrotArea.CommonReturnTrailShiftJoin
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Connected.PathConnected

/-!
# Continuous local representatives of persistent path classes

Along each ultrafilter the admissible representative may depend on the filter.
Transport of homotopies lets one shifted path represent the class on a
whole relative neighborhood.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {S : Set ℂ} {x : ℂ} {γ : C(I,ℂ)}
  {a' c' : ℂ → ℂ} {p : ℕ → ℂ → ℂ} {G : ℂ → Set C(I,ℂ)}

/-- A fixed representative at `x` gives continuous local representatives up to
homotopy, even when the persistence witness varies with the ultrafilter. -/
public theorem Persists.local_paths (h : Persists S a' c' G) (d : Continuous a') (e : Continuous c')
    (k : ∀ i < m, Continuous (p i))
    (agree : ∀ y ∈ S, ∀ α ∈ G y, ∀ β ∈ G y,
      JoinedIn (trails (a' y) (c' y) (avoid m p y)) α β)
    (hx : x ∈ S) (s : γ ∈ G x) :
    ∃ U ∈ 𝓝[S] x, U ⊆ S ∧ ∃ θ : ℂ → C(I,ℂ), ContinuousOn θ U ∧
      ∀ y ∈ U, ∀ β ∈ G y, JoinedIn (trails (a' y) (c' y) (avoid m p y)) β (θ y) := by
  let θ := fun y ↦ shiftPath a' c' x y γ
  have co : Continuous θ := (shift_continuous d e x).comp (continuous_id.prodMk continuous_const)
  let U := {y | ∀ β ∈ G y, JoinedIn (trails (a' y) (c' y) (avoid m p y)) β (θ y)}
  have near : U ∈ 𝓝[S] x := by
    refine mem_iff_ultrafilter.mpr fun u hu ↦ ?_
    have us : S ∈ (u : Filter ℂ) := hu self_mem_nhdsWithin
    have ux := hu.trans nhdsWithin_le_nhds
    obtain ⟨α, hα, move⟩ := h x hx u us ux
    have join := (shift_join d e k (agree x hx α hα γ s)).filter_mono ux
    exact ((eventually_mem_set.mpr us).and (move.and join)).mono fun y hy β hβ ↦
      (agree y hy.1 β hβ _ hy.2.1).trans hy.2.2
  exact ⟨S ∩ U, inter_mem self_mem_nhdsWithin near, inter_subset_left,
    θ, co.continuousOn, fun _ hy ↦ hy.2⟩

/-- With one moving puncture, local representatives give the path data needed
to construct a continuous logarithm of the ratio. -/
public theorem ratio_carry (h : Persists S (fun _ => 0) a' G) (d : Continuous a') (e : Continuous c')
    (exists_path : ∀ x ∈ S, (G x).Nonempty)
    (agree : ∀ x ∈ S, ∀ α ∈ G x, ∀ β ∈ G x,
      JoinedIn (ratioPaths (a' x) (c' x)) α β) :
    RatioCarry S a' c' := by
  let γ := fun x ↦ Classical.epsilon fun α ↦ α ∈ G x
  have mem (x) (hx : x ∈ S) : γ x ∈ G x := Classical.epsilon_spec (exists_path x hx)
  have eq (y) : trails 0 (a' y) (avoid 1 (fun _ ↦ c') y) = ratioPaths (a' y) (c' y) := by
    ext α
    simp [trails, avoid, ratioPaths]
  refine ⟨d.continuousOn, e.continuousOn, γ,
    fun x hx ↦ (agree x hx _ (mem x hx) _ (mem x hx)).source_mem, fun x hx ↦ ?_⟩
  obtain ⟨U, near, sub, θ, co, j⟩ := h.local_paths continuous_const d
    (m := 1) (p := fun _ ↦ c') (fun _ _ ↦ e)
    (fun y hy α hα β hβ ↦ by rw [eq]; exact agree y hy α hα β hβ) hx (mem x hx)
  refine ⟨U, near, sub, θ, co, fun y hy ↦ ?_⟩
  rw [← eq]
  exact j y hy _ (mem y (sub hy))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
