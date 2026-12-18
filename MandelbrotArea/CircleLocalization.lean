module

public import MandelbrotArea.CirclePeak
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Elimination of each atom

The norm estimate on the distribution makes the approximation by powers of
the peak polynomial uniform over time. This allows an arbitrary summable
atomic distribution, without any separation assumption on its atoms.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


open Classical in
@[expose] public def noise (D : Distribution) (a : Phase) (k : ℕ) (w : Phase) :=
  if w = a then 0 else D.weight w * ‖peak a w ^ k‖^2

public lemma noise_bound (D : Distribution) (a : Phase) (k : ℕ) (w : Phase) :
    ‖noise D a k w‖ ≤ D.weight w := by
  unfold noise
  split
  · simpa using D.nonneg w
  rw [Real.norm_of_nonneg (mul_nonneg (D.nonneg _) (sq_nonneg _)),norm_pow]
  exact mul_le_of_le_one_right (D.nonneg w)
    (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (peak_bound _ _)))

public theorem noise_zero (D : Distribution) (a : Phase) :
    Tendsto (fun k ↦ ∑' w, noise D a k w) atTop (𝓝 0) := by
  have t (w : Phase) : Tendsto (fun k ↦ noise D a k w) atTop (𝓝 0) := by
    by_cases e : w = a
    · simp [noise,e]
    have p := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (peak_strict e)).norm).pow 2).const_mul (D.weight w)
    simpa [noise,e] using p
  simpa using tendsto_tsum_of_dominated_convergence D.finite (g := fun _ ↦ 0)
    (f := fun k w ↦ noise D a k w) t
    (Eventually.of_forall fun k ↦ noise_bound D a k)

public lemma Impulse.probe_error (h : Impulse D C f) (a : Phase) (k n : ℕ)
    {δ : ℝ} (d : 0 < δ) :
    2 * δ * ‖D.probe f a k n - D.weight a * state f a n‖ ≤
      (∑' w, noise D a k w) + δ^2 * C := by
  classical
  let e : Phase → ℂ := fun w ↦ if w = a then 0 else
    (D.weight w:ℂ) * (peak a w ^ k * state f w n)
  have p : D.probe f a k n - D.weight a * state f a n = ∑' w, e w := by
    rw [Distribution.probe,(D.probe_sum f a k n).tsum_eq_add_tsum_ite a,
      peak_self,one_pow,one_mul,add_sub_cancel_left]
  have se : Summable (fun w ↦ ‖e w‖) := by
    refine ((D.probe_sum f a k n).norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    intro w
    dsimp only [e]
    split
    · rw [norm_zero]; exact norm_nonneg _
    exact le_rfl
  have sn := Summable.of_norm_bounded D.finite (noise_bound D a k)
  have st := (D.energy_sum f n).mul_left (δ^2)
  rw [p]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm se) (by positivity :
      0 ≤ 2 * δ)).trans ?_
  refine le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_left (h.bounded n) (sq_nonneg δ)) _)
  rw [Distribution.energy,← tsum_mul_left,← tsum_mul_left,← sn.tsum_add st]
  refine (se.mul_left _).tsum_le_tsum ?_ (sn.add st)
  intro w
  by_cases b : w = a
  · simpa [e,noise,b] using
      mul_nonneg (sq_nonneg δ) (mul_nonneg (D.nonneg a) (sq_nonneg ‖state f a n‖))
  simp only [e,noise,ite_eq_right b,norm_mul,Complex.norm_real,Real.norm_of_nonneg (D.nonneg w)]
  nlinarith only [mul_nonneg (D.nonneg w) (sq_nonneg (‖peak a w ^ k‖ - δ * ‖state f w n‖))]

public theorem Impulse.atom_zero (h : Impulse D C f) (a : Phase) :
    Tendsto (fun n ↦ (D.weight a:ℂ) * state f a n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε/(2*C)
  have pc := h.pos
  have d : 0 < δ := by unfold δ; positivity
  have de : δ * C = ε/2 := by unfold δ; field_simp
  obtain ⟨k,hk⟩ := ((noise_zero D a).eventually
    (gt_mem_nhds (show 0 < δ^2*C by positivity))).exists
  filter_upwards [(h.probe_zero a k).eventually
    (Metric.ball_mem_nhds (0:ℂ) (half_pos ep))] with n hn
  rw [dist_zero_right] at hn
  have q := h.probe_error a k n d
  have r : ‖D.probe f a k n - D.weight a * state f a n‖ < ε/2 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2 * δ)
    linarith only [q,hk,congrArg (fun x : ℝ ↦ δ*x) de]
  rw [dist_zero_right]
  have t := norm_sub_le (D.probe f a k n) (D.probe f a k n - D.weight a * state f a n)
  rw [sub_sub_cancel] at t
  linarith

end
end MandelbrotArea.Periods.Resolvent
