module

public import MandelbrotArea.MultiplierGerm
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometry from a marked inverse branch

The branch may have any positive radius up to one. The formula uses
the exact first term in the area series, improving the disk estimate
by a factor of sixteen for area comparisons.
-/

open Metric Set Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

private lemma rotate {c z : ℂ} {n : ℕ} (fix : (quad c)^[n+1] z = z) :
    (orbit c (quad c z) (n+1)).2 = (orbit c z (n+1)).2 := by
  have e : (orbit c (quad c z) n).1 = z := (state _ _ _).1.trans
    (by rwa [← iterate_succ_apply])
  conv_lhs => rw [orbit]
  change 2 * (orbit c (quad c z) n).1 * (orbit c (quad c z) n).2 = _
  rw [e, ← secant_diag c z, secant_shift, secant_diag, two_mul]

private lemma cyclic {c z : ℂ} {n : ℕ} (fix : (quad c)^[n+1] z = z) (j : ℕ) :
    (orbit c ((quad c)^[j] z) (n+1)).2 = (orbit c z (n+1)).2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have p : (quad c)^[n+1] ((quad c)^[j] z) = (quad c)^[j] z := by
      rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,fix]
    rw [iterate_succ_apply',rotate p,ih]

public theorem same_multiplier {c z y : ℂ} {n : ℕ} (a : Attracts c z (n+1))
    (b : Attracts c y (n+1)) : (orbit c z (n+1)).2 = (orbit c y (n+1)).2 := by
  obtain ⟨j,_,rfl⟩ := a.same_orbit b
  exact (cyclic a.fix j).symm

namespace Branch

variable {a : ℂ} {n : ℕ} {R : ℝ} (b : Branch a n R)

public lemma multiplier {t : ℂ} (h : t ∈ ball (0:ℂ) R) :
    Attracts (b.g t) (b.p t) (n+1) ∧ (orbit (b.g t) (b.p t) (n+1)).2 = t := by
  have e := b.equation t h
  rw [cycleSystem, Prod.mk.injEq,sub_eq_zero] at e
  have l : ‖t‖ < 1 := (mem_ball_zero_iff.mp h).trans_le b.le
  exact ⟨⟨Nat.succ_pos _,(state _ _ _).1.symm.trans e.1,_,(state _ _ _).2,e.2.symm ▸ l⟩,e.2⟩

public theorem injective : InjOn b.g (ball (0:ℂ) R) := by
  intro x hx y hy e
  obtain ⟨u,h⟩ := b.multiplier hx
  obtain ⟨v,k⟩ := b.multiplier hy
  rw [e] at u h
  exact h.symm.trans ((same_multiplier u v).trans k)

public theorem image {U : ↑components} (ha : a ∈ U.val) : b.g '' ball 0 R ⊆ U.val := by
  have sub : b.g '' ball 0 R ⊆ attracting := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_iUnion.mpr ⟨n+1,mem_test.mpr ⟨_,(b.multiplier hx).1⟩⟩
  have e : U.val = connectedComponentIn attracting a := by
    obtain ⟨x,_,hx⟩ := U.property
    rw [← hx] at ha ⊢
    exact connectedComponentIn_eq ha
  rw [e]
  exact ((convex_ball _ _).isPreconnected.image _ b.analytic.continuousOn).subset_connectedComponentIn
    ⟨0,mem_ball_self b.pos,b.center⟩ sub

include b in
public theorem inner_disk {U : ↑components} (ha : a ∈ U.val) :
    ball a (R / (4 * ‖centerDerivative a n‖)) ⊆ U.val := by
  have e := (koebe_quarter' b.analytic b.injective).trans (b.image ha)
  have t := congrArg norm b.derivative
  rw [norm_mul,norm_one] at t
  have p : ‖centerDerivative a n‖ ≠ 0 := left_ne_zero_of_mul_eq_one t
  rw [b.center] at e
  rw [show R / (4 * ‖centerDerivative a n‖) = R * ‖deriv b.g 0‖ / 4 by
    field_simp
    linear_combination -R*t]
  exact e

private lemma first_area {f : ℂ → ℂ} {U : ↑components}
    (an : AnalyticOnNhd ℂ f (ball 0 1)) (inj : InjOn f (ball 0 1))
    (sub : f '' ball 0 1 ⊆ U.val) : π * ‖deriv f 0‖^2 ≤ volume.real U.val := by
  have fin := measure_ne_top_of_subset (component_sub U) Interior.finite_M
  have h := hasSum_volume_image_ball_one an inj (measure_ne_top_of_subset sub fin)
  have t := h.summable.le_tsum 1 (fun _ _ ↦ by positivity)
  rw [h.tsum_eq] at t
  exact (show π * ‖deriv f 0‖^2 ≤ volume.real (f '' ball 0 1) by
    simpa [iteratedDeriv_one] using t).trans (measureReal_mono sub fin)

include b in
public theorem area {U : ↑components} (ha : a ∈ U.val) :
    π * R^2 ≤ ‖centerDerivative a n‖^2 * volume.real U.val := by
  let l : ℂ → ℂ := fun z ↦ (R:ℂ)*z
  have hr := b.pos
  have rn : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have maps : MapsTo l (ball 0 1) (ball 0 R) := by
    intro z hz
    unfold l
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
  have inj : InjOn (b.g ∘ l) (ball 0 1) := fun _ hx _ hy e ↦
    mul_left_cancel₀ rn (b.injective (maps hx) (maps hy) e)
  have an : AnalyticOnNhd ℂ (b.g ∘ l) (ball 0 1) := fun _ hz ↦
    (b.analytic _ (maps hz)).comp (analyticAt_const.mul analyticAt_id)
  have s : (b.g ∘ l) '' ball 0 1 ⊆ U.val := by
    rintro _ ⟨z,hz,rfl⟩
    exact b.image ha ⟨_,maps hz,rfl⟩
  have h := first_area an inj s
  have d : HasDerivAt l (R:ℂ) 0 := by
    simpa [l] using (hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)
  have g := (b.analytic 0 (mem_ball_self hr)).differentiableAt.hasDerivAt
  rw [(g.comp_of_eq 0 d (by simp [l])).deriv,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hr.le] at h
  have t := congrArg norm b.derivative
  rw [norm_mul,norm_one] at t
  calc
    π * R^2 = π * R^2 * (‖centerDerivative a n‖ * ‖deriv b.g 0‖)^2 := by rw [t]; ring
    _ = ‖centerDerivative a n‖^2 * (π * (‖deriv b.g 0‖ * R)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

end Branch
end
end MandelbrotArea.Periods
