module

public import MandelbrotArea.StationaryIntegratedPhase
public import MandelbrotArea.StationaryZoomOverlap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Vanishing phase at zero reciprocal normalization

On a regular disk the continuous nonnegative phase has zero integral,
so it vanishes at the center. For a compact set meeting limiting marks,
only finitely many exceptional points remain.
-/

open Set Filter Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

private lemma vanishes_on_open {D : Set ℂ} {f : ℂ → ℝ} (op : IsOpen D)
    (cont : ContinuousOn f D) (nn : ∀ x, 0 ≤ f x)
    (bound : ∀ B : Set ℂ, IsCompact B → B ⊆ D → (∫ z in B, f z) ≤ 0) :
    ∀ x ∈ D, f x = 0 := by
  intro x hx
  obtain ⟨r, rp, sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  have k := isCompact_closedBall x r
  have h := cont.mono sub
  have zero := (bound _ k sub).antisymm (integral_nonneg nn)
  have ae := (integral_eq_zero_iff_of_nonneg nn (h.integrableOn_compact k)).mp zero
  have dense : closedBall x r ⊆ closure (interior (closedBall x r)) := by
    rw [interior_closedBall _ rp.ne', closure_ball _ rp.ne']
  exact Measure.eqOn_of_ae_eq ae h continuous_const.continuousOn dense
    (mem_closedBall_self rp.le)

/-- If the reciprocal normalization tends to zero, the integrated phase
vanishes even on compact sets containing limiting marks, provided the
extended coefficient does not vanish there. -/
public theorem zero_phase {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}
    {q v : ℂ → ℂ} {θ : ℂ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (td : Tendsto (fun i ↦ (A i).α) (U : Filter ι) (𝓝 0))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (av : Differentiable ℂ v)
    (dir : Tendsto (fun i ↦ (A i).τ / (‖(A i).τ‖:ℂ)) (U : Filter ι) (𝓝 θ))
    {Q S : ℂ → ℂ} (aQ : Differentiable ℂ Q) (aS : Differentiable ℂ S)
    (eq : ∀ z ∈ (E A U)ᶜ, Q z = q z ∧ S z = 2 * deriv v z * q z + v z * deriv q z)
    (unit : ‖θ‖ = 1) (K : Set ℂ) (hk : IsCompact K) (sub : ∀ z ∈ K, Q z ≠ 0) :
    (∫ z in K, phase θ (S z) (Q z)) ≤ 0 := by
  let D := {z : ℂ | z ∉ E A U ∧ Q z ≠ 0}
  have op : IsOpen D := (E_closed A U).isOpen_compl.inter
    (isOpen_ne_fun aQ.continuous continuous_const)
  have cont : ContinuousOn (fun z ↦ phase θ (S z) (Q z)) D :=
    phase_continuousOn θ aQ.continuous.continuousOn aS.continuous.continuousOn (fun _ h ↦ h.2)
  have vanish : ∀ z ∈ D, phase θ (S z) (Q z) = 0 := by
    refine vanishes_on_open op cont (fun _ ↦ phase_nn unit _ _) ?_
    intro B k inside
    have reg : B ⊆ {z : ℂ | z ∉ E A U ∧ q z ≠ 0} := by
      intro z hz
      obtain ⟨m, ne⟩ := inside hz
      exact ⟨m, (eq z m).1.symm.trans_ne ne⟩
    obtain ⟨N, ov⟩ := zoom_overlap mu B k
    have est := integrated_phase mu an t td conv av dir B k reg ov
    rw [mul_zero] at est
    refine le_trans (le_of_eq (setIntegral_congr_fun k.measurableSet ?_)) est
    intro z hz
    obtain ⟨left, right⟩ := eq z (reg hz).1
    exact congrArg₂ (phase θ) right left
  have finite := E_finite (A := A) (U := U) hk
  have ae : (fun z ↦ phase θ (S z) (Q z)) =ᵐ[volume.restrict K] (fun _ ↦ 0) := by
    filter_upwards [ae_restrict_mem hk.measurableSet, finite.countable.ae_notMem _] with z hz off
    exact vanish z ⟨fun m ↦ off ⟨hz, m⟩, sub z hz⟩
  rw [integral_congr_ae ae, integral_zero]

end MandelbrotArea.Periods.Stationary.Focus
