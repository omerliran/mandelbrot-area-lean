module

public import MandelbrotArea.CircleImpulse
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Localizing at a point of the unit circle

Powers of a linear polynomial separate a single direction from every other
direction, including when the support of the distribution is dense.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


@[expose] public def peak (a w : Phase) : ℂ := (a.val + w.val) / (2 * a.val)

public lemma phase_ne (w : Phase) : w.val ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [w.property]; norm_num)

public lemma peak_self (a : Phase) : peak a a = 1 := by
  rw [peak,← two_mul,div_self (mul_ne_zero (by norm_num) (phase_ne a))]

public lemma peak_bound (a w : Phase) : ‖peak a w‖ ≤ 1 := by
  rw [peak,norm_div,norm_mul,a.property,Complex.norm_ofNat]
  have t := norm_add_le a.val w.val
  rw [a.property,w.property] at t
  linarith

public lemma peak_strict (d : w ≠ a) : ‖peak a w‖ < 1 := by
  have t := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (show a.val ≠ w.val from fun h ↦ d (Subtype.ext h.symm))))
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,a.property,w.property] at t
  rw [peak,norm_div,norm_mul,a.property,Complex.norm_ofNat]
  have e : ‖a.val + w.val‖^2 < 4 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,a.property,w.property]
    linarith
  nlinarith [norm_nonneg (a.val + w.val)]

@[expose] public def Distribution.probe (D : Distribution) (f : ℕ → ℂ) (a : Phase)
    (k n : ℕ) : ℂ :=
  ∑' w, (D.weight w:ℂ) * (peak a w ^ k * state f w n)

public lemma Distribution.probe_sum (D : Distribution) (f : ℕ → ℂ) (a : Phase) (k n : ℕ) :
    Summable (fun w ↦ (D.weight w:ℂ) * (peak a w ^ k * state f w n)) := by
  apply D.bounded (K := ∑ i ∈ Finset.range n, ‖f i‖)
  intro w
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (peak_bound _ _))).trans (state_norm _ _ _)

public lemma probe_step (D : Distribution) (f : ℕ → ℂ) (a : Phase) (k n : ℕ) :
    D.probe f a (k+1) n =
      (a.val * D.probe f a k n + D.probe f a k (n+1) -
        (∑' w : Phase, (D.weight w:ℂ) * (peak a w ^ k * w.val)) * f n) / (2 * a.val) := by
  have h := D.bounded (K := 1) (h := fun w ↦ peak a w ^ k * w.val) fun w ↦ by
    rw [norm_mul,norm_pow,w.property,mul_one]
    exact pow_le_one₀ (norm_nonneg _) (peak_bound _ _)
  unfold Distribution.probe
  rw [div_eq_mul_inv,← tsum_mul_left,← tsum_mul_right,
    ← ((D.probe_sum f a k n).mul_left _).tsum_add (D.probe_sum f a k (n+1)),
    ← (((D.probe_sum f a k n).mul_left _).add (D.probe_sum f a k (n+1))).tsum_sub
      (h.mul_right _),← tsum_mul_right]
  apply tsum_congr
  intro w
  rw [state,pow_succ]
  unfold peak
  ring

public theorem Impulse.probe_zero (h : Impulse D C f) (a : Phase) (k : ℕ) :
    Tendsto (D.probe f a k) atTop (𝓝 0) := by
  induction k with
  | zero => exact h.mix_zero.congr' (Eventually.of_forall fun n ↦ by
      simp [Distribution.probe,Distribution.mix])
  | succ k ih =>
    let b := ∑' w : Phase, (D.weight w:ℂ) * (peak a w ^ k * w.val)
    have t := (((ih.const_mul a.val).add ((tendsto_add_atTop_iff_nat 1).mpr ih)).sub
      (h.decay.const_mul b)).div_const (2 * a.val)
    simp only [mul_zero,add_zero,sub_zero,zero_div] at t
    exact t.congr' (Eventually.of_forall fun n ↦ (probe_step D f a k n).symm)

end
end MandelbrotArea.Periods.Resolvent
