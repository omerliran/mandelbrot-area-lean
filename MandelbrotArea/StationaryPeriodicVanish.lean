module

public import MandelbrotArea.StationaryEndControl
import MandelbrotArea.StationaryStripTail
import MandelbrotArea.StationaryExteriorVanish
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith

/-!
# Vanishing on a periodic configuration

The phase budget on a period strip controls the variation at both
ends. A compact cell bounds it in the middle, so Liouville makes it
constant. A nonzero constant would force the coefficient to be bounded
away from zero at both ends, contradicting the displacement growth bound.
-/

open Set Metric MeasureTheory

namespace MandelbrotArea.Periods.Stationary

private lemma constant_on_ends {S : ℂ → ℂ} {R M : ℝ}
    (ent : Differentiable ℂ S) (per : Function.Periodic S 1)
    (ends : ∀ x : ℂ, R < |x.im| → ‖S x‖ ≤ M) : ∃ m : ℂ, ∀ x, S x = m := by
  obtain ⟨D,cell⟩ := (isCompact_closedBall (0:ℂ) (1+R)).exists_bound_of_continuousOn
    ent.continuous.continuousOn
  apply ent.exists_const_forall_eq_of_bounded
  refine isBounded_iff_forall_norm_le.mpr ⟨max M D,?_⟩
  rintro _ ⟨x,rfl⟩
  rcases lt_or_ge R |x.im| with hi|mid
  · exact (ends x hi).trans (le_max_left _ _)
  rw [← per.sub_int_mul_eq ⌊x.re⌋,mul_one]
  refine (cell _ (mem_closedBall_zero_iff.mpr ?_)).trans (le_max_right _ _)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.intCast_re,Complex.intCast_im,sub_zero,
    abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x.re))]
  exact add_le_add (by linarith only [Int.lt_floor_add_one x.re]) mid

/-- A periodic variation with bounded phase mass on a fundamental strip
vanishes under the exterior comparison and product identities. -/
public theorem periodic_vanish {q v S T : ℂ → ℂ} {θ : ℂ} {R K M B : ℝ}
    (aq : AnalyticOnNhd ℂ q {z : ℂ | R < |z.im|}) (av : Differentiable ℂ v)
    (aT : Differentiable ℂ T) (ent : Differentiable ℂ S) (unit : ‖θ‖ = 1) (kp : 1 ≤ K)
    (bounds : ∀ x : ℂ, R < |x.im| → q x ≠ 0 ∧ ‖q x‖ ≤ M ∧
      ∀ y ∈ closedBall x 4, ‖q x‖ ≤ K * ‖q y‖)
    (pq : ∀ z : ℂ, R < |z.im| → q (z + 1) = q z)
    (pv : Function.Periodic v 1) (ps : Function.Periodic S 1)
    (z : v 0 = 0) (o : v 1 = 0) (d : deriv v 0 = 1)
    (dt : ∀ x, deriv T x = v x * S x)
    (eq : ∀ x : ℂ, R < |x.im| → T x = v x ^ 2 * q x)
    (mass : ∀ W : Set ℂ, IsCompact W → W ⊆ {z : ℂ | R < |z.im|} →
      (∀ x ∈ W, ∀ y ∈ W, |x.re - y.re| < 1) →
      (∫ z in W, phase θ (S z) (q z)) ≤ B) : ∀ x : ℂ, S x = 0 := by
  have ct := phase_continuousOn θ aq.continuousOn ent.continuous.continuousOn
    (fun x hx ↦ (bounds x hx).1)
  have tail := strip_tail ct (fun x hx ↦ by rw [ps x,pq x hx]) mass
  obtain ⟨C,cp,control⟩ := end_control aq ent unit kp
    (fun x hx ↦ ⟨(bounds x hx).1,(bounds x hx).2.2⟩) pq ps tail
  obtain ⟨L,high⟩ := control 1 one_pos
  have bounded (x : ℂ) (hx : max R L < |x.im|) : ‖S x‖ ≤ C*M+1 := by
    obtain ⟨hr,hl⟩ := max_lt_iff.mp hx
    exact (high x hl).trans (add_le_add
      (mul_le_mul_of_nonneg_left (bounds x hr).2.1 cp.le) le_rfl)
  obtain ⟨m,same⟩ := constant_on_ends ent ps bounded
  by_cases zero : m = 0
  · exact fun x ↦ (same x).trans zero
  have p := norm_pos_iff.mpr zero
  obtain ⟨H,small⟩ := control _ (half_pos p)
  refine (periodic_growth_false (q := q) (C := ‖m‖) (R₀ := max R H)
    av aT z o d dt (div_pos (half_pos p) cp) pv (fun x ↦ by rw [same]) ?_).elim
  intro x hx
  obtain ⟨hr,hh⟩ := max_lt_iff.mp hx
  refine ⟨eq x hr,(div_le_iff₀ cp).mpr ?_⟩
  have h := small x hh
  rw [same] at h
  linarith only [h]

end MandelbrotArea.Periods.Stationary
