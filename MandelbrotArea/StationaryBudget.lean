module

public import MandelbrotArea.StationaryWeights
public import MandelbrotArea.StationaryProfile
public import MandelbrotArea.StationaryComparison
import MandelbrotArea.StationaryPrincipalOverlap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.NormNum

/-!
# The defect of the normalized principal pullback

The input and output differentials share the same normalization. On
compact sets avoiding zero, their triangle defect therefore integrates
to at most twice the global loss by overlap along the two periods.
-/

open Set Metric MeasureTheory

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z w : ℂ} {p h : ℕ} {r : ℕ → ℝ} {g Q H : ℂ → ℂ} {M : ℝ}
    (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (hi : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hh : h < p)
    (u : Inverse c (2*p) (chart (point c z h) (r h)) g (ball 0 (1/16)))
    (base : g 0 = point c z h)
include e lo hi s fr hh u base

private lemma profile_comparisons
    (prof : Profile (pull Q (chart (point c z h) (r h))) H M)
    (hw : w ∈ ball (0:ℂ) (1/256)) (ne : w ≠ 0) :
    let T := coord (point c z h) (r h) ∘ g
    let f := chart (point c z h) (r h)
    ‖H w - weighted H T w‖ / ‖w‖^2 = ‖pull Q f w - pull Q g w‖ / M ∧
      (‖weighted H T w‖ + ‖H w - weighted H T w‖ - ‖H w‖) / ‖w‖^2 =
        (‖pull Q g w‖ + ‖pull Q f w - pull Q g w‖ - ‖pull Q f w‖) / M := by
  obtain ⟨an,inj,fix,start,stop,_⟩ := principal_weight e lo hi s fr hh u base
  obtain ⟨lower,_,ht⟩ := (weighted_control an inj fix start stop prof.an prof.bound).2.2 _ hw
  have nt := norm_pos_iff.mp ((div_pos (norm_pos_iff.mpr ne) (by norm_num)).trans_le lower)
  exact (weights (fr h hh).1 (zero_lt_one.trans_le prof.one) u.ana rfl prof.val fix
    hw ne ht nt).2

/-- The normalized discrepancy at a nonzero input is the absolute
transport error in the original charts divided by the profile scale. -/
public theorem weighted_error
    (prof : Profile (pull Q (chart (point c z h) (r h))) H M)
    (hw : w ∈ ball (0:ℂ) (1/256)) (ne : w ≠ 0) :
    let T := coord (point c z h) (r h) ∘ g
    ‖H w - weighted H T w‖ / ‖w‖^2 =
      ‖pull Q (chart (point c z h) (r h)) w - pull Q g w‖ / M :=
  (profile_comparisons e lo hi s fr hh u base prof hw ne).1

/-- The total normalized defect on a compact patch of the punctured
inner disk is bounded by twice the global loss. -/
public theorem budget (inv : Invariant c z p Q)
    (prof : Profile (pull Q (chart (point c z h) (r h))) H M)
    (K : Set ℂ) (hk : IsCompact K) (sub : K ⊆ ball (0:ℂ) (1/256)) (off : 0 ∉ K) :
    let T := coord (point c z h) (r h) ∘ g
    (∫ w in K, (‖weighted H T w‖ + ‖H w - weighted H T w‖ - ‖H w‖) / ‖w‖^2) ≤
      2 * ∫ x, loss Q x := by
  intro T
  let f := chart (point c z h) (r h)
  have mem : K ⊆ ball (0:ℂ) (1/16) := sub.trans (ball_subset_ball (by norm_num))
  have ne (w) (hw : w ∈ K) : w ≠ 0 := fun eq ↦ off (eq ▸ hw)
  have away (w) (hw : w ∈ K) : ∀ i < p, f w ≠ point c z i :=
    chart_avoids fr hh ((mem_ball_zero_iff.mp (sub hw)).trans (by norm_num)) (ne w hw)
  have lim := u.one inv hk mem away (principal_overlap e lo hi s fr hh u base sub)
  norm_num only [Nat.cast_ofNat] at lim
  obtain ⟨a,b⟩ := u.integrable inv hk mem away
  have d : IntegrableOn (fun w ↦ ‖pull Q f w - pull Q g w‖) K := (a.sub b).norm
  have plus : IntegrableOn (fun w ↦ ‖pull Q g w‖ + ‖pull Q f w - pull Q g w‖) K :=
    b.norm.add d
  have nn : 0 ≤ 2 * ∫ x, loss Q x :=
    mul_nonneg (by norm_num) (integral_nonneg (loss_nn Q))
  calc
    _ = ∫ w in K, (‖pull Q g w‖ + ‖pull Q f w - pull Q g w‖ - ‖pull Q f w‖) / M := by
      apply setIntegral_congr_fun hk.measurableSet
      intro w hw
      exact (profile_comparisons e lo hi s fr hh u base prof (sub hw) (ne w hw)).2
    _ = (mass Q g K + error Q f g K - mass Q f K) / M := by
      rw [integral_div,integral_sub plus a.norm,integral_add b.norm d]
      rfl
    _ ≤ (2 * ∫ x, loss Q x) / M :=
      div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr lim) (zero_le_one.trans prof.one)
    _ ≤ _ := div_le_self nn prof.one

end
end MandelbrotArea.Periods.Stationary
