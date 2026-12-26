module

public import MandelbrotArea.ReturnFrameBasic
import MandelbrotArea.ReturnFrameOrbit
import MandelbrotArea.TargetChart

/-!
# One shrink factor for the charts and the finite itinerary
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {b : Sizes}

private lemma shrink_bound {a c : ℝ} (l : a < c) (k : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, a < t^k * (t^k * c) := by
  have t : Tendsto (fun t : ℝ ↦ t^k) (𝓝[<] 1) (𝓝 (1^k)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow k
  exact (t.mul (t.mul_const c)).eventually_const_lt (by simpa using l)

private lemma Strict.shrink_collar (h : Strict b m n x ψ φ) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, closure (ψ '' disk) ⊆ φ '' ball 0 (t^2 * (t^2 * b.r^2)) := by
  have compact : IsCompact (φ '' closedBall 0 (b.r^2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (h.base.target.analytic.continuousOn.mono b.small_disk)
  have k := compact.of_isClosed_subset isClosed_closure
    (h.collar.trans (image_mono ball_subset_closedBall))
  have sub : ball (0:ℂ) (b.r^2) ⊆ disk := ball_subset_ball b.small.le
  have nonempty : (closure (ψ '' disk)).Nonempty :=
    ⟨ψ 0,subset_closure (mem_image_of_mem _ Charts.center_mem)⟩
  have c := h.base.target.inverse.continuousOn.norm.mono (h.collar.trans (image_mono sub))
  obtain ⟨z,hz,top⟩ := k.exists_isMaxOn nonempty c
  have l : ‖invFunOn φ disk z‖ < b.r^2 := by
    obtain ⟨w,m,rfl⟩ := h.collar hz
    rw [h.base.target.bij.invOn_invFunOn.1 (sub m)]
    exact mem_ball_zero_iff.mp m
  filter_upwards [shrink_bound l 2] with t ht y hy
  exact ⟨invFunOn φ disk y,mem_ball_zero_iff.mpr ((top hy).trans_lt ht),
    h.base.target.bij.invOn_invFunOn.2 (image_mono sub (h.collar hy))⟩

/-- Shrink the source and target twice while retaining both strict
derivative bounds, the inclusion of the closed source and every visit. -/
public theorem Strict.choose (h : Strict b m n x ψ φ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ b.σ < t * (t * ‖deriv ψ 0‖) ∧
      b.σ < t^2 * (t^2 * ‖deriv φ 0‖) ∧
      closure (ψ '' disk) ⊆ φ '' ball 0 (t^2 * (t^2 * b.r^2)) ∧
      ∀ j ≤ n, (mark m j).eval x ∈ ψ '' ball 0 (t*t) := by
  have visits : ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ j ≤ n, (mark m j).eval x ∈ ψ '' ball 0 (t*t) := by
    refine (eventually_all_finite (finite_Iic n)).mpr ?_
    intro j hj
    obtain ⟨z,mz,e⟩ := h.visits _ hj
    filter_upwards [shrink_bound (mem_ball_zero_iff.mp mz) 1] with t ht
    exact ⟨z,mem_ball_zero_iff.mpr (by simpa using ht),e⟩
  apply Filter.Eventually.exists (f := 𝓝[<] (1:ℝ))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1),shrink_bound h.src 1,
    shrink_bound h.tgt 2,h.shrink_collar,visits] with t ht s u v w
  exact ⟨ht.1,ht.2,by simpa using s,u,v,w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
