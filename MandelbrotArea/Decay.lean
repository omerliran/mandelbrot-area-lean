module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A calculus criterion for ruling out linear differential equations.

In the coordinate x = 1 - exp(-s), the scaled derivatives
vⱼ(s) = (1-x)^j f⁽ʲ⁾(x) satisfy vⱼ' = vⱼ₊₁ - j vⱼ.
Suppose all are O(v₀), and v₀ decreases to zero too slowly for
s^k v₀(s) → 0 for some k. No nontrivial constant linear combination
of the vⱼ can then be O(exp(-s)).
-/

open Asymptotics Real Filter Set Finset
open scoped Topology

namespace MandelbrotArea.Decay

noncomputable section

variable {f w h : ℝ → ℝ}

/-- A vanishing primitive inherits exponential decay by Cauchy's mean value theorem. -/
private lemma primitive (hw : Tendsto w atTop (𝓝 0))
    (hd : ∀ s > 0, HasDerivAt w (f s) s)
    (hf : f =O[atTop] fun s ↦ exp (-s)) : w =O[atTop] fun s ↦ exp (-s) := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_pos
  obtain ⟨S, hS⟩ := eventually_atTop.mp hbound.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop S, eventually_gt_atTop 0] with s hs hs0
  have ht : Tendsto (fun t ↦ ‖w t - w s‖) atTop (𝓝 ‖w s‖) := by
    simpa using (hw.sub_const (w s)).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop s] with t hst
  have dw : ContinuousOn w (Icc s t) :=
    fun y hy ↦ (hd y (hs0.trans_le hy.1)).continuousAt.continuousWithinAt
  have dE (y : ℝ) : HasDerivAt (fun x ↦ exp (-x)) (-exp (-y)) y := by
    simpa using (hasDerivAt_id' y).neg.exp
  obtain ⟨u, hu, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope w f hst dw
    (fun y hy ↦ hd y (hs0.trans hy.1)) (fun x ↦ exp (-x)) (fun x ↦ -exp (-x))
    (fun y _ ↦ (dE y).continuousAt.continuousWithinAt) (fun y _ ↦ dE y)
  have b := hS u (hs.trans hu.1.le)
  have hu0 : 0 < exp (-u) := exp_pos _
  have hs1 : 0 < exp (-s) := exp_pos _
  have ht1 : exp (-t) ≤ exp (-s) := exp_le_exp.mpr (neg_le_neg hst.le)
  simp only [Real.norm_eq_abs, abs_of_pos hu0, abs_of_pos hs1] at b ⊢
  apply le_of_mul_le_mul_right _ hu0
  calc
    _ = |(w t - w s) * -exp (-u)| := by rw [abs_mul, abs_neg, abs_of_pos hu0]
    _ = (exp (-s) - exp (-t)) * |f u| := by
      rw [← e, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht1)]
    _ ≤ exp (-s) * (C * exp (-u)) :=
      mul_le_mul (sub_le_self _ (exp_pos _).le) b (abs_nonneg _) hs1.le
    _ = _ := by ring

/-- The mean value theorem on [s,2s] gains one inverse power of s.
Iterating gives every power, even though only finitely many are needed. -/
private lemma gain {a : ℝ} (ha : a ≠ 0)
    (hn : ∀ s > 0, 0 ≤ h s) (hm : AntitoneOn h (Ioi 0))
    (hl : Tendsto h atTop (𝓝 0)) (hw : w =O[atTop] h)
    (hd : ∀ s > 0, HasDerivAt w (f s - a * h s) s)
    (hf : f =O[atTop] fun s ↦ exp (-s)) (k : ℕ) :
    Tendsto (fun s ↦ s ^ k * h s) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_pos
  obtain ⟨S, hS⟩ := eventually_atTop.mp hbound.bound
  induction k with
  | zero => simpa using hl
  | succ k ih =>
    have wlim := ((isBigO_refl (fun s : ℝ ↦ s ^ k) atTop).mul hw).trans_tendsto ih
    have w2 := wlim.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have up : Tendsto (fun s : ℝ ↦
        (C * (s ^ (k+1) * exp (-s)) + |(2*s) ^ k * w (2*s)| + |s ^ k * w s|) / |a|)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((((tendsto_pow_mul_exp_neg_atTop_nhds_zero (k+1)).const_mul C).add
          w2.abs).add wlim.abs).div_const |a|
    have mid : Tendsto (fun s : ℝ ↦ s ^ (k+1) * h (2*s)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ up
      · filter_upwards [eventually_gt_atTop 0] with s hs
        exact mul_nonneg (by positivity) (hn _ (by positivity))
      filter_upwards [eventually_ge_atTop S, eventually_gt_atTop 0] with s hs hs0
      have h2 : s < 2*s := by linarith
      have dw : ContinuousOn w (Icc s (2*s)) :=
        fun y hy ↦ (hd y (hs0.trans_le hy.1)).continuousAt.continuousWithinAt
      obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope w (fun y ↦ f y - a * h y)
        h2 dw (fun y hy ↦ hd y (hs0.trans hy.1))
      rw [show 2*s-s = s by ring, eq_div_iff hs0.ne'] at e
      have b := hS u (hs.trans hu.1.le)
      simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at b
      have bu : |f u| ≤ C * exp (-s) :=
        b.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hu.1.le)) hC.le)
      have hmu := hm (show u ∈ Ioi (0 : ℝ) from hs0.trans hu.1)
        (show 2*s ∈ Ioi (0 : ℝ) from hs0.trans h2) hu.2.le
      have key : s * h (2*s) * |a| ≤ s * (C * exp (-s)) + |w (2*s)| + |w s| := by
        calc
          _ ≤ s * h u * |a| := by gcongr
          _ = |s * (a * h u)| := by
            rw [abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg (hn u (hs0.trans hu.1))]
            ring
          _ = |s * f u - (w (2*s) - w s)| := by
            rw [← e]
            ring_nf
          _ ≤ |s * f u| + (|w (2*s)| + |w s|) :=
            (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
          _ ≤ _ := by
            rw [abs_mul, abs_of_pos hs0, ← add_assoc]
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left bu hs0.le) le_rfl) le_rfl
      rw [le_div_iff₀ (abs_pos.mpr ha)]
      simp only [abs_mul, abs_pow, abs_of_pos hs0, abs_of_pos (hs0.trans h2)]
      have aux := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hs0.le h2.le k) (abs_nonneg (w (2*s)))
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left key (pow_nonneg hs0.le k), aux]
    have lim := (mid.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul
      ((2 : ℝ) ^ (k + 1))
    simpa [Function.comp_def, ← mul_pow, ← mul_assoc, show ∀ s : ℝ, 2 * (s/2) = s from
      fun s ↦ by ring] using lim

/-- Coefficients of a primitive after removing the order-zero term.
Solving backwards guarantees that the last coefficient vanishes. -/
private def anti (c : ℕ → ℝ) (m i : ℕ) : ℝ :=
  if i < m then c (i + 1) + (i + 1 : ℕ) * anti c m (i + 1) else 0
termination_by m - i

private lemma anti_last (c : ℕ → ℝ) (m : ℕ) : anti c m m = 0 := by
  rw [anti, ite_eq_right (lt_irrefl _)]

private lemma anti_step (c : ℕ → ℝ) (m i : ℕ) (hi : i < m) :
    anti c m i = c (i + 1) + (i + 1 : ℕ) * anti c m (i + 1) := by
  rw [anti, ite_eq_left hi]

variable {v : ℕ → ℝ → ℝ}

private lemma anti_deriv
    (hd : ∀ j s, 0 < s → HasDerivAt (v j) (v (j + 1) s - j * v j s) s)
    (c : ℕ → ℝ) (m : ℕ) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x ↦ ∑ i ∈ range m, anti c m i * v i x)
      ((∑ i ∈ range (m + 1), c i * v i s) - c 0 * v 0 s) s := by
  refine (HasDerivAt.fun_sum (u := range m) fun i _ ↦
    (hd i s hs).const_mul (anti c m i)).congr_deriv ?_
  let r (i : ℕ) := i * anti c m i * v i s
  have ht : ∑ i ∈ range m, (r (i + 1) - r i) = 0 := by
    rw [sum_range_sub]
    simp [r, anti_last]
  rw [sum_range_succ', add_sub_cancel_right]
  conv_rhs => rw [← add_zero (∑ i ∈ range m, c (i + 1) * v (i + 1) s), ← ht, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  dsimp only [r]
  rw [anti_step c m i (mem_range.mp hi)]
  ring

/-- With the stated endpoint behavior even an exponentially small residual
forces every coefficient of the linear combination to vanish. -/
public theorem independent
    (hd : ∀ j s, 0 < s → HasDerivAt (v j) (v (j + 1) s - j * v j s) s)
    (hb : ∀ j, v j =O[atTop] v 0)
    (hn : ∀ s > 0, 0 ≤ v 0 s) (hm : AntitoneOn (v 0) (Ioi 0))
    (hl : Tendsto (v 0) atTop (𝓝 0))
    (slow : ∃ k : ℕ, ¬Tendsto (fun s ↦ s ^ k * v 0 s) atTop (𝓝 0))
    (m : ℕ) (c : ℕ → ℝ)
    (h : (fun s ↦ ∑ i ∈ range m, c i * v i s) =O[atTop] fun s ↦ exp (-s)) :
    ∀ i < m, c i = 0 := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    have hw : (fun s ↦ ∑ i ∈ range m, anti c m i * v i s) =O[atTop] v 0 :=
      IsBigO.fun_sum (A := fun i s ↦ anti c m i * v i s) fun i _ ↦
        (hb i).const_mul_left _
    have dw := anti_deriv hd c m
    have h0 : c 0 = 0 := by
      by_contra ha
      obtain ⟨k, hk⟩ := slow
      exact hk (gain ha hn hm hl hw dw h k)
    simp only [h0, zero_mul, sub_zero] at dw
    have hi := ih (anti c m) (primitive (hw.trans_tendsto hl) dw h)
    intro i hlt
    cases i with
    | zero => exact h0
    | succ i =>
      have il : i < m := by omega
      have iz : anti c m (i + 1) = 0 := by
        rcases (Nat.succ_le_of_lt il).eq_or_lt with eq | lt
        · rw [show i + 1 = m from eq, anti_last]
        · exact hi _ lt
      simpa only [anti_step c m i il, iz, mul_zero, add_zero] using hi i il

end

end MandelbrotArea.Decay
