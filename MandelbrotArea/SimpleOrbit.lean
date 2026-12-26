module

public import MandelbrotArea.SimpleLinearize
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Actual iterates between small linearizing coordinates
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
namespace Fan

variable {g χ M H : ℂ → ℂ} {S C U V : Set ℂ} {a z w l L : ℂ} {r k n N : ℕ}

/-- Two sufficiently small points whose linearizing coordinates differ by
any nonnegative iterate of the multiplier belong to the same genuine
forward orbit. Only the radius of the final coordinate matters. -/
public lemma match_orbit (p : 1 < ‖l‖) (cg : ContinuousAt g a) (ga : g a = a)
    (an : AnalyticAt ℂ χ a) (o : χ a = 0) (der : deriv χ a = 1)
    (conj : ∀ᶠ z in 𝓝 a, χ (g z) = l * χ z) :
    ∃ U ∈ 𝓝 a, ∀ z ∈ U, ∀ w ∈ U, ∀ n : ℕ, χ w = l ^ n * χ z → g^[n] z = w := by
  have dn : deriv χ a ≠ 0 := der.trans_ne one_ne_zero
  let f := HasStrictDerivAt.localInverse χ (deriv χ a) a an.hasStrictDerivAt dn
  have left : ∀ᶠ x in 𝓝 a, f (χ x) = x := an.hasStrictDerivAt.eventually_left_inverse dn
  have right : ∀ᶠ x in 𝓝 (χ a), χ (f x) = x :=
    an.hasStrictDerivAt.eventually_right_inverse dn
  have ft : Tendsto f (𝓝 (χ a)) (𝓝 a) := by
    have t : Tendsto f (𝓝 (χ a)) (𝓝 (f (χ a))) := (an.analyticAt_localInverse dn).continuousAt
    rwa [left.self_of_nhds] at t
  have gt := cg.tendsto
  rw [ga] at gt
  have forward : ∀ᶠ x in 𝓝 (χ a), g (f x) = f (l * x) := by
    filter_upwards [right,ft.eventually conj,ft.eventually (gt.eventually left)] with x y q h
    rw [q,y] at h
    exact h.symm
  rw [o] at forward
  obtain ⟨R,r,v⟩ := Metric.eventually_nhds_iff.mp forward
  have near : ∀ᶠ z in 𝓝 a, ‖χ z‖ < R := by
    have h := an.continuousAt.tendsto
    rw [o] at h
    exact (h.eventually (ball_mem_nhds _ r)).mono fun z q ↦ mem_ball_zero_iff.mp q
  refine ⟨_,left.and near,?_⟩
  intro z hz w hw n e
  have b (i : ℕ) (m : i ≤ n) : g^[i] z = f (l^i * χ z) := by
    induction i with
    | zero => simpa only [pow_zero,one_mul,iterate_zero_apply] using hz.1.symm
    | succ i ih =>
      rw [iterate_succ_apply',ih (by omega),v,pow_succ',mul_assoc]
      rw [dist_zero_right]
      apply lt_of_le_of_lt _ hw.2
      rw [e,norm_mul,norm_mul,norm_pow,norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.le (by omega)) (norm_nonneg _)
  rw [b n le_rfl,← e,hw.1]

end Fan

end
end MandelbrotArea.Periods.Renorm.Coverage
