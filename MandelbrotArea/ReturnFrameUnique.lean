module

public import MandelbrotArea.ReturnFrameBasic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Uniqueness of centered source charts

Cancel the noncritical tail of the return near its critical value.
Analytic continuation on the disk then gives one sign for the whole chart.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {r : ℝ} {ψ φ : ℂ → ℂ}

public theorem same_lift (v : dyn x m ≠ 0) (a : AnalyticOnNhd ℂ ψ disk)
    (b : AnalyticOnNhd ℂ φ disk) (s : ψ 0 = 0) (t : φ 0 = 0)
    (e : ∀ z ∈ disk, normalized m x (ψ z) = normalized m x (φ z)) :
    (∀ z ∈ disk, ψ z = φ z) ∨ (∀ z ∈ disk, ψ z = -φ z) := by
  have d : deriv ((quad x)^[m]) x ≠ 0 := by rw [(state x x m).2.deriv]; exact v
  have cancel := HasStrictDerivAt.eventually_left_inverse
    (iterate_entire x m x (mem_univ _)).hasStrictDerivAt d
  have near {g : ℂ → ℂ} (an : AnalyticOnNhd ℂ g disk) (z : g 0 = 0) :
      Tendsto (fun w ↦ quad x (g w / dyn x m)) (𝓝 0) (𝓝 x) := by
    have h : ContinuousAt (fun w ↦ quad x (g w / dyn x m)) 0 :=
      (((an 0 Charts.center_mem).continuousAt.div_const _).pow 2).add continuousAt_const
    simpa [quad, z] using h.tendsto
  have sign : ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = φ z ∨ ψ z = -φ z := by
    filter_upwards [(near a s).eventually cancel, (near b t).eventually cancel,
      ball_mem_nhds (0 : ℂ) one_pos] with z h k hz
    have eq := e z hz
    rw [normalized, normalized, mul_right_inj' v, iterate_succ_apply,
      iterate_succ_apply] at eq
    rw [eq] at h
    have q := h.symm.trans k
    rw [quad, quad, add_left_inj, sq_eq_sq_iff_eq_or_eq_neg, ← neg_div, div_left_inj' v,
      div_left_inj' v] at q
    exact q
  rcases frequently_or_distrib.mp (eventually_nhdsWithin_of_eventually_nhds
    (s := {(0 : ℂ)}ᶜ) sign).frequently with h | h
  · exact Or.inl fun _ hz ↦ a.eqOn_of_preconnected_of_frequently_eq b
      (convex_ball _ _).isPreconnected Charts.center_mem h hz
  · exact Or.inr fun _ hz ↦ a.eqOn_of_preconnected_of_frequently_eq (g := -φ)
      (fun z hz ↦ (b z hz).neg) (convex_ball _ _).isPreconnected Charts.center_mem h hz

public theorem same_image (v : dyn x m ≠ 0) (a : AnalyticOnNhd ℂ ψ disk)
    (b : AnalyticOnNhd ℂ φ disk) (s : ψ 0 = 0) (t : φ 0 = 0)
    (e : ∀ z ∈ disk, normalized m x (ψ z) = normalized m x (φ z))
    (even : ∀ z ∈ disk, normalized m x (φ (-z)) = normalized m x (φ z))
    (inj : InjOn φ disk) (hr : r ≤ 1) :
    ψ '' ball 0 r = φ '' ball 0 r ∧ ‖deriv ψ 0‖ = ‖deriv φ 0‖ := by
  have odd (z : ℂ) (hz : z ∈ disk) : φ (-z) = -φ z := by
    have an : AnalyticOnNhd ℂ (fun w ↦ φ (-w)) disk := fun w hw ↦
      (b _ (Charts.neg_mem hw)).comp (by fun_prop : AnalyticAt ℂ (fun u : ℂ ↦ -u) w)
    rcases same_lift v an b (by simpa using t) t even with h | h
    · have k := CharZero.neg_eq_self_iff.mp (inj (Charts.neg_mem hz) hz (h z hz))
      simp [k, t]
    · exact h z hz
  have sub : ball (0 : ℂ) r ⊆ disk := ball_subset_ball hr
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ disk := ball_mem_nhds _ one_pos
  rcases same_lift v a b s t e with h | h
  · have eq : ψ =ᶠ[𝓝 0] φ := near.mono h
    exact ⟨image_congr (fun z hz ↦ h z (sub hz)), congrArg norm eq.deriv_eq⟩
  · have eq : ψ =ᶠ[𝓝 0] -φ := near.mono h
    have neg {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : -z ∈ ball (0 : ℂ) r := by
      simpa [mem_ball_zero_iff] using hz
    refine ⟨Subset.antisymm ?_ ?_, by rw [eq.deriv_eq, deriv.neg, norm_neg]⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨-z, neg hz, (odd z (sub hz)).trans (h z (sub hz)).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨-z, neg hz, by rw [h _ (sub (neg hz)), odd z (sub hz), neg_neg]⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
