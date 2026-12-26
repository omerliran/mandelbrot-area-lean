module

public import MandelbrotArea.StationaryExteriorMean
public import MandelbrotArea.StationaryPhaseDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exterior growth from bounded phase mass

Each disk of radius R centered at distance 2R lies between radii R and
3R. The lower power bound for the coefficient is therefore uniform on
these disks after scaling by R to the same integer power.
-/

open Set Filter Metric MeasureTheory
open scoped Real

namespace MandelbrotArea.Periods.Stationary

private lemma comparable_power (m : ℤ) :
    ∃ d : ℝ, 0 < d ∧ ∀ R t : ℝ, 0 < R → R ≤ t → t ≤ 3*R → d*R^m ≤ t^m := by
  have c : ContinuousOn (fun x : ℝ ↦ x^m) (Icc 1 3) :=
    continuousOn_id.zpow₀ m fun _ h ↦ Or.inl (one_pos.trans_le h.1).ne'
  obtain ⟨d,dp,b⟩ := isCompact_Icc.exists_forall_le' c
    (fun _ h ↦ zpow_pos (one_pos.trans_le h.1) m)
  refine ⟨d,dp,fun R t rp lo hi ↦ ?_⟩
  have e := b (t/R) ⟨(one_le_div rp).mpr lo,(div_le_iff₀ rp).mpr hi⟩
  rwa [div_zpow,le_div_iff₀ (zpow_pos rp m)] at e

private lemma combine_powers {B K G D : ℝ} (bp : 0 ≤ B) (kp : 0 < K)
    (gp : 0 ≤ G) (dp : 0 < D) (m : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
      2 * (K*R^m) * (B/(D*R^m*π*R^2) + G) ≤ C * (1/R^2 + R^m) := by
  let a := 2*K*(B/(D*π))
  let b := 2*K*G
  have ap : 0 ≤ a := by unfold a; positivity
  have bn : 0 ≤ b := by unfold b; positivity
  have aa : a < a + b + 1 := (le_add_of_nonneg_right bn).trans_lt (lt_add_one _)
  have bb : b < a + b + 1 := (le_add_of_nonneg_left ap).trans_lt (lt_add_one _)
  refine ⟨a + b + 1,ap.trans_lt aa,fun R rp ↦ ?_⟩
  have p := zpow_pos rp m
  calc
    _ = a*(1/R^2) + b*R^m := by
      unfold a b
      field_simp
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right aa.le (by positivity))
        (mul_le_mul_of_nonneg_right bb.le p.le)

/-- A bounded phase integral on exterior compact sets gives a uniform
power estimate for the entire numerator on all sufficiently large disks. -/
public theorem exterior_control {q S : ℂ → ℂ} {θ : ℂ} {R₀ B L H : ℝ} {m : ℤ}
    (aq : AnalyticOnNhd ℂ q {z : ℂ | R₀ < ‖z‖}) (ent : Differentiable ℂ S)
    (unit : ‖θ‖ = 1) (lp : 0 < L) (hp : 0 < H) (bp : 0 ≤ B)
    (bounds : ∀ z : ℂ, R₀ < ‖z‖ → L * ‖z‖ ^ m ≤ ‖q z‖ ∧ ‖q z‖ ≤ H * ‖z‖ ^ m)
    (mass : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | R₀ < ‖z‖} →
      (∫ z in K, phase θ (S z) (q z)) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖S z‖ ≤ C * (1/R^2 + R^m) := by
  have nz (z : ℂ) (hz : max R₀ 0 < ‖z‖) : q z ≠ 0 := by
    obtain ⟨h,p⟩ := max_lt_iff.mp hz
    exact norm_pos_iff.mp ((mul_pos lp (zpow_pos p m)).trans_le (bounds z h).1)
  have a : AnalyticOnNhd ℂ q {z : ℂ | max R₀ 0 < ‖z‖} :=
    aq.mono fun _ hz ↦ (le_max_left R₀ 0).trans_lt hz
  obtain ⟨G,gp,mean⟩ := exterior_mean a ent unit nz
  obtain ⟨d,dp,cmp⟩ := comparable_power m
  have kp := mul_pos hp (zpow_pos (show (0:ℝ) < 2 from zero_lt_two) m)
  obtain ⟨C,cp,est⟩ := combine_powers bp kp gp (mul_pos lp dp) m
  refine ⟨C,cp,?_⟩
  filter_upwards [eventually_gt_atTop (max R₀ 0)] with R large z hz
  obtain ⟨ext,rp⟩ := max_lt_iff.mp large
  have big : max R₀ 0 < 2*R := large.trans (by linarith only [rp])
  have top (x : ℂ) (hx : x ∈ sphere (0:ℂ) (2*R)) :
      ‖q x‖ ≤ H * 2^m * R^m := by
    have h := mem_sphere_zero_iff_norm.mp hx
    apply (bounds x ((max_lt_iff.mp big).1.trans_eq h.symm)).2.trans_eq
    rw [h,mul_zpow,mul_assoc]
  refine le_trans (mean (2*R) big (max_lt_iff.mp big).2 _ _
    (mul_pos kp (zpow_pos rp m)).le top ?_ z (by rwa [mul_div_cancel_left₀ _ two_ne_zero])) (est R rp)
  intro x hx
  have h := mem_sphere_zero_iff_norm.mp hx
  have edge (y : ℂ) (hy : y ∈ closedBall x R) : R ≤ ‖y‖ ∧ ‖y‖ ≤ 3*R := by
    have v := mem_closedBall.mp hy
    rw [dist_eq_norm] at v
    have u := norm_sub_norm_le x y
    rw [norm_sub_rev] at u
    constructor <;> linarith only [u,v,h,norm_sub_norm_le y x]
  have sub : closedBall x R ⊆ {z : ℂ | R₀ < ‖z‖} :=
    fun y hy ↦ ext.trans_le (edge y hy).1
  refine phase_disk unit rp (mul_pos (mul_pos lp dp) (zpow_pos rp m)) ent (aq.mono sub)
    ?_ (mass _ (isCompact_closedBall x R) sub)
  intro y hy
  obtain ⟨lo,hi⟩ := edge y hy
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (cmp R ‖y‖ rp lo hi) lp.le).trans (bounds y (sub hy)).1

end MandelbrotArea.Periods.Stationary
