module

public import MandelbrotArea.StationaryMass
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The total inverse-branch error of a stationary multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t u ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}

private lemma away (a c : ℂ) : ∀ᵐ x : ℂ ∂volume, quad c x ≠ a := by
  obtain ⟨w,d⟩ := IsAlgClosed.exists_pow_nat_eq (a-c) (by decide : 0 < (2:ℕ))
  filter_upwards [Pushforward.ae_different w,Pushforward.ae_different (-w)] with x h k
  intro u
  have s : x^2 = w^2 := by rw [d,← u,quad,add_sub_cancel_right]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp s).elim h k

/-- Exhaustion that avoids the preimages of all poles. -/
private lemma exhaust (c z : ℂ) (q : ℕ) :
    ∃ K : ℕ → Set ℂ, AECover volume atTop K ∧
      ∀ j, IsCompact (K j) ∧ ∀ i < q, point c z i ∉ quad c '' K j := by
  let K := fun j : ℕ ↦ closedBall (0:ℂ) j ∩ ⋂ i < q,
    {x : ℂ | 1/((j:ℝ)+1) ≤ dist (quad c x) (point c z i)}
  have co : Continuous (quad c) :=
    continuous_iff_continuousAt.mpr fun y ↦ (quad_deriv _ _).continuousAt
  have compact (j : ℕ) : IsCompact (K j) := (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const
      (co.dist continuous_const))
  refine ⟨K,⟨?_,fun j ↦ (compact j).measurableSet⟩,fun j ↦ ⟨compact j,?_⟩⟩
  · have h : ∀ᵐ x : ℂ ∂volume, ∀ i, quad c x ≠ point c z i :=
      ae_all_iff.mpr fun _ ↦ away _ _
    filter_upwards [h] with x g
    have u : ∀ᶠ j : ℕ in atTop, ∀ i ∈ Finset.range q,
        1/((j:ℝ)+1) ≤ dist (quad c x) (point c z i) := by
      refine (eventually_all_finset _).mpr fun i _ ↦ ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (ge_mem_nhds (dist_pos.mpr (g i)))
    filter_upwards [u,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ‖x‖)] with j v w
    exact ⟨mem_closedBall_zero_iff.mpr w,mem_iInter₂.mpr fun i a ↦ v i (Finset.mem_range.mpr a)⟩
  · rintro i hi ⟨x,h,d⟩
    have l : 1/((j:ℝ)+1) ≤ dist (quad c x) (point c z i) :=
      mem_iInter₂.mp h.2 i hi
    rw [d,dist_self] at l
    exact (show 0 < 1/((j:ℝ)+1) by positivity).not_ge l

/-- The source-plane triangle defect is globally integrable even though
the invariant differential has nonintegrable double poles. -/
public theorem total (e : ExactMark c z (n+1)) (h : 1 < ‖mulAt c z (n+1)‖)
    (b : ℕ → ℂ) (eq : Q = differential (n+1) (point c z) b)
    (s : Pushforward.Sends c Q Q) :
    Integrable (loss Q) ∧ (∫ y, loss Q y) ≤ 4*π*(‖mulAt c z (n+1)‖^4-1) := by
  obtain ⟨K,cov,g⟩ := exhaust c z (n+1)
  have a (j) := loss_bound e h b eq s (g j).1 (g j).2
  have lim := Eventually.of_forall (f := (atTop : Filter ℕ)) (fun j ↦ (a j).2)
  have u := cov.integrable_of_integral_bounded_of_nonneg_ae _ (fun j ↦ (a j).1)
    (Eventually.of_forall (loss_nn _)) lim
  exact ⟨u,le_of_tendsto (cov.integral_tendsto_of_countably_generated u) lim⟩

/-- Singularity produces a concrete invariant differential with a
period-independent error bound. -/
public theorem witness (e : ExactMark c z (n+1)) (h : 1 < ‖mulAt c z (n+1)‖)
    (s : ¬ Bijective (fderiv ℂ (cycleSystem n) (c,z))) :
    ∃ b : ℕ → ℂ, b (n+1) = b 0 ∧
      (∀ i < n+1, b i = 2*point c z i*b (i+1) + 1/point c z i) ∧
      (∑ i ∈ Finset.range (n+1), b (i+1)) = 0 ∧
      let Q := differential (n+1) (point c z) b
      Pushforward.Sends c Q Q ∧ Integrable (loss Q) ∧
        (∫ x, loss Q x) ≤ 4*π*(‖mulAt c z (n+1)‖^4-1) := by
  obtain ⟨b,close,step,zero,send⟩ := transfer e h s
  exact ⟨b,close,step,zero,send,total e h b rfl send⟩

end
end MandelbrotArea.Periods.Stationary
