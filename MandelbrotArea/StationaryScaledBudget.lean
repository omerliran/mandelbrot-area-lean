module

public import MandelbrotArea.StationaryForward
public import MandelbrotArea.StationaryFull
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A linear bound on the normalized return defect

The triangle defect of the first and last pullbacks scales by the same
factor as each mass. Factoring the fourth power in the total loss gives
a bound linear in the distance of the multiplier from one.
-/

open Set MeasureTheory
open scoped Real

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- The triangle defect for the differential and its displacement under F. -/
@[expose] public def difference (q F : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖q z‖ + ‖pull q F z - q z‖ - ‖pull q F z‖

public lemma difference_nn (q F : ℂ → ℂ) (z : ℂ) : 0 ≤ difference q F z := by
  rw [difference,sub_nonneg,add_comm]
  exact norm_le_norm_sub_add _ _

namespace Focus

variable (S : Focus)

private lemma linear_loss : (∫ x, loss S.Q x) ≤ 60 * π * ‖S.μ-1‖ := by
  have hi : ‖S.μ‖ ≤ 2 := S.hi
  have bound : ‖S.μ‖^3 + ‖S.μ‖^2 + ‖S.μ‖ + 1 ≤ 15 := by
    linarith only [hi,pow_le_pow_left₀ (norm_nonneg _) hi 2,pow_le_pow_left₀ (norm_nonneg _) hi 3]
  have gap : ‖S.μ‖-1 ≤ ‖S.μ-1‖ := by simpa only [norm_one] using norm_sub_norm_le S.μ (1:ℂ)
  have excess : ‖S.μ‖^4-1 ≤ 15 * ‖S.μ-1‖ := by
    rw [show ‖S.μ‖^4-1 = (‖S.μ‖^3 + ‖S.μ‖^2 + ‖S.μ‖ + 1) * (‖S.μ‖-1) by ring]
    exact mul_le_mul bound gap (sub_nonneg.mpr S.lo.le) (by norm_num)
  exact S.total.trans ((mul_le_mul_of_nonneg_left excess (show 0 ≤ 4 * π by positivity)).trans_eq
    (by ring))

private lemma difference_eq :
    difference S.q S.Hret = fun w ↦
      (‖pull S.Q S.Ψ w‖ + ‖pull S.Q (S.Y S.p) w - pull S.Q S.Ψ w‖ -
        ‖pull S.Q (S.Y S.p) w‖) / S.M := by
  funext w
  rw [difference,← S.full_pull,q,← sub_div,norm_div,norm_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg S.mp.le,← add_div,← sub_div]

/-- Overlap of the forward images charges the total loss at most N times.
The estimate retains the full factor from the chart normalization. -/
public theorem scaled_budget {K : Set ℂ} {N : ℕ}
    (c : IsCompact K) (inj : ∀ j ≤ S.p, InjOn (S.Y j) K)
    (off : ∀ x ∈ K, ∀ j < S.p, S.Y S.p x ≠ S.X j)
    (ov : ForwardMultiplicity S.c S.p S.Ψ K N) :
    IntegrableOn (difference S.q S.Hret) K ∧
      (∫ w in K, difference S.q S.Hret w) ≤ N * (60 * π * ‖S.μ-1‖) * (1/S.M) := by
  have an : AnalyticOnNhd ℂ S.Ψ K :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have a := forward_integrable S.inv c an off (Nat.zero_le _)
  have b : IntegrableOn (pull S.Q (S.Y S.p)) K := forward_integrable S.inv c an off le_rfl
  have h := forward_initial S.inv c an inj off ov (Nat.zero_le _)
  rw [forward_zero] at a h
  have d : IntegrableOn (fun w ↦ ‖pull S.Q (S.Y S.p) w - pull S.Q S.Ψ w‖) K :=
    (b.sub a).norm
  have plus : IntegrableOn (fun w ↦ ‖pull S.Q S.Ψ w‖ +
      ‖pull S.Q (S.Y S.p) w - pull S.Q S.Ψ w‖) K := a.norm.add d
  rw [S.difference_eq]
  refine ⟨Integrable.div_const (plus.sub b.norm) _,?_⟩
  rw [integral_div,integral_sub plus b.norm,integral_add a.norm d,mul_one_div]
  apply div_le_div_of_nonneg_right _ S.mp.le
  exact (sub_le_iff_le_add'.mpr h).trans
    (mul_le_mul_of_nonneg_left S.linear_loss (Nat.cast_nonneg N))

end Focus

end
end MandelbrotArea.Periods.Stationary
