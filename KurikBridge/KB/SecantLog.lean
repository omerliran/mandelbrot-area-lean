module

public import MLC.YzA
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Complex variation of a zero-free quotient

Schwarz for the logarithm controls the argument and the modulus
together. The loss in the denominator is only logarithmic in the
initial separation, hence linear in the depth gap.
-/

@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate

theorem slow_variation {c u : ℂ} {D T B α : ℝ} {q : ℂ → ℂ}
    (hd : 0 < D) (ht : T ≤ 1/2) (hu : dist u c ≤ T*D)
    (ha : 0 < α) (hq : DifferentiableOn ℂ q (ball c D))
    (hn : ∀ z ∈ ball c D, q z ≠ 0) (hb : ∀ z ∈ ball c D, ‖q z‖ < B)
    (h0 : α ≤ ‖q c‖) (hs : 4*T*Real.log (B/α) ≤ 1/32) :
    ‖q u / q c - 1‖ ≤ 1/16 := by
  have hc : c ∈ ball c D := mem_ball_self hd
  have hp := ha.trans_le h0
  have hB := hp.trans (hb c hc)
  have hu' : ‖u-c‖ ≤ D/2 := by
    rw [← dist_eq_norm]
    linarith only [hu, mul_le_mul_of_nonneg_right ht hd.le]
  have hmem : u ∈ ball c D := mem_ball_iff_norm.mpr (hu'.trans_lt (half_lt_self hd))
  have hc' : IsSimplyConnected (ball c D) := (convex_ball c D).isSimplyConnected ⟨_, hc⟩
  have hne : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  obtain ⟨L, hL, he⟩ := MLC.RayL.exists_log isOpen_ball hc' (hq.div_const (B:ℂ))
    (fun z hz => div_ne_zero (hn z hz) hne)
  have hre (z : ℂ) (hz : z ∈ ball c D) : (L z).re = Real.log (‖q z‖ / B) := by
    have he' := congrArg norm (he z hz)
    rw [Complex.norm_exp, norm_div, Complex.norm_real, Real.norm_of_nonneg hB.le] at he'
    rw [← he', Real.log_exp]
  have hl : ∀ z ∈ ball c D, (L z).re < 0 := by
    intro z hz
    rw [hre z hz]
    exact Real.log_neg (div_pos (norm_pos_iff.mpr (hn z hz)) hB) ((div_lt_one hB).mpr (hb z hz))
  have hv := MLC.Yoc.schwarz_left hL hl hd hu'
  have hbound : ‖L u - L c‖ ≤ 1/32 := by
    refine hv.trans (le_trans ?_ hs)
    have ht' := (div_le_iff₀ hd).mpr (show ‖u-c‖ ≤ T*D by rwa [← dist_eq_norm])
    refine mul_le_mul (mul_le_mul_of_nonneg_left ht' (by norm_num)) ?_ (neg_nonneg.mpr
      (hl c hc).le) (mul_nonneg (by norm_num) ((div_nonneg (norm_nonneg _) hd.le).trans ht'))
    rw [hre c hc, ← Real.log_inv, inv_div]
    exact Real.log_le_log (div_pos hB hp) (div_le_div_of_nonneg_left hB.le ha h0)
  have hx := Complex.norm_exp_sub_one_le (hbound.trans (by norm_num : (1:ℝ)/32 ≤ 1))
  rw [Complex.exp_sub, he u hmem, he c hc, div_div_div_cancel_right₀ hne] at hx
  linarith only [hx, hbound]

end MandelbrotArea.Kurik.Rate
