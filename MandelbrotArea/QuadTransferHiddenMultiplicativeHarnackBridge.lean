module

public import MandelbrotArea.QuadTransferHiddenMaximalDiskHarnackBridge
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Full Multiplicative Schwarz–Harnack Collapse & Clopen Deep-Return Lock on `Periods.hidden`

Pass 124 upgrades Pass 123's additive √-Lipschitz Harnack bound on `closedBall c (R₀ / 2)`
to the **exact multiplicative Schwarz–Harnack inequality on the entire maximal open disk
`ball c R₀ ⊆ Periods.hidden`** (`R₀ := Metric.infDist c Mᶜ > 0`), and tests its direct
elimination / propagation consequences on `Periods.hidden ∩ InfiniteReturns`:

1. `zero_free_ball_exists_holomorphic_log`:
   Self-contained construction of a holomorphic logarithm `L` on `ball c R₀`
   (`DifferentiableOn ℂ L (ball c R₀)`, `∀ w ∈ ball c R₀, Complex.exp (L w) = f w`)
   for any entire `f : ℂ → ℂ` that is zero-free on `ball c R₀`, via radial line integration
   and local comparison with `Complex.log`.
2. `zero_free_ball_multiplicative_harnack`:
   Applying the Cayley transform `φ w = (h w - h c) / (h w + star (h c))` and Mathlib's
   Schwarz lemma (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`) to `h w = L w - log T`
   (with the `‖f c‖ = T` boundary case handled by the maximum modulus principle) proves
   the exact multiplicative Harnack inequality on `ball c R₀`:
   `T * (‖f c‖ / T) ^ ((R₀ + dist c w) / (R₀ - dist c w)) ≤ ‖f w‖ ≤ T * (‖f c‖ / T) ^ ((R₀ - dist c w) / (R₀ + dist c w))`.
3. `hidden_critical_multiplicative_harnack`:
   Specialization to `f = critical n`, `T = 2`, `R₀ = Metric.infDist c Mᶜ` on `Periods.hidden`.
4. `hidden_deep_return_uniform_subdisk_collapse`:
   Along EVERY deep-return sequence `critical (n k) c → 0` at `c ∈ Periods.hidden`,
   on EVERY compact sub-disk `closedBall c r` (`0 < r < R₀`):
   - `critical (n k) → 0` uniformly,
   - `deriv (critical (n k)) → 0` uniformly,
   - `deriv (critical (n k + 1)) → 1` uniformly,
   - `critical (n k + 1 + j) → critical j` uniformly for every fixed `j : ℕ`.
5. `hidden_deep_return_clopen_propagation_and_sphere_lock`:
   Proves the exact bidirectional equivalence
   `Tendsto (fun k => critical (n k) c) atTop (𝓝 0) ↔ Tendsto (fun k => critical (n k) w) atTop (𝓝 0)`
   for all `w ∈ ball c R₀`, deduces that the deep-return locus inside `Periods.hidden` and
   its complement in `Periods.hidden` are BOTH open (clopen in `Periods.hidden`), and
   upgrades Pass 123's master lock on `Periods.hidden ∩ coreExceptional ∩ InfiniteReturns`.
-/

open Filter Set Metric Topology MeasureTheory
open MandelbrotArea.Periods.QuadTransferPersistentPairsSurgeryEightfoldBridge
open MandelbrotArea.QuadTransferPersistentPairsSubregimeFourfoldBridge
open MandelbrotArea.QuadTransferClearDiskDoublingCollapseBridge
open MandelbrotArea.QuadTransferClearDiskWindowRigidityBridge

namespace MandelbrotArea.Periods
noncomputable section

open Renorm Renorm.Visits Ramified Ramified.Landing

private lemma radial_mem_ball {c w : ℂ} {R₀ t : ℝ}
    (hw : w ∈ ball c R₀) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    c + (t : ℂ) * (w - c) ∈ ball c R₀ := by
  rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
  have hsub : c + (t : ℂ) * (w - c) - c = (t : ℂ) * (w - c) := by ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  calc t * ‖w - c‖ ≤ 1 * ‖w - c‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ = ‖w - c‖ := one_mul _
    _ < R₀ := hw

private lemma eq_zero_of_exp_eq_one_of_norm_lt_one {u : ℂ}
    (hexp : Complex.exp u = 1) (hnorm : ‖u‖ < 1) : u = 0 := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.mp hexp
  by_cases hn : n = 0
  · simp [hn]
  · exfalso
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast this
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hnorm_ge : 2 * Real.pi ≤ ‖(n : ℂ) * (2 * ↑Real.pi * Complex.I)‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have : (1 : ℝ) * (2 * Real.pi) ≤ |(n : ℝ)| * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith
    linarith

/-- Original Theorem 1 (Holomorphic logarithm on a zero-free open disk):
For any entire `f : ℂ → ℂ`, center `c : ℂ`, and radius `R₀ > 0` such that `f w ≠ 0` for all
`w ∈ ball c R₀`, there exists `L : ℂ → ℂ` that is holomorphic on `ball c R₀` and satisfies
`Complex.exp (L w) = f w` for all `w ∈ ball c R₀`. -/
public theorem zero_free_ball_exists_holomorphic_log
    {f : ℂ → ℂ} {c : ℂ} {R₀ : ℝ}
    (hf : Differentiable ℂ f) (hR₀ : 0 < R₀)
    (hfree : ∀ w ∈ ball c R₀, f w ≠ 0) :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (ball c R₀) ∧
      ∀ w ∈ ball c R₀, Complex.exp (L w) = f w := by
  let g : ℂ → ℝ → ℂ := fun w t =>
    (deriv f (c + (t : ℂ) * (w - c)) / f (c + (t : ℂ) * (w - c))) * (w - c)
  let L : ℂ → ℂ := fun w => Complex.log (f c) + ∫ t in (0 : ℝ)..1, g w t
  have hderiv_cont : Continuous (deriv f) := (hf.contDiff (n := 2)).continuous_deriv (by norm_num)
  have hf_cont : Continuous f := hf.continuous
  -- Step 1: Complex.exp (L w) = f w on ball c R₀ via FTC along the radial segment [0, 1]
  have hexp : ∀ w ∈ ball c R₀, Complex.exp (L w) = f w := by
    intro w hw
    let A : ℝ → ℂ := fun u => Complex.log (f c) + ∫ t in (0 : ℝ)..u, g w t
    let γ : ℝ → ℂ := fun t => c + (t : ℂ) * (w - c)
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball c R₀ := fun t ht =>
      radial_mem_ball hw ht.1 ht.2
    have hg_contOn : ContinuousOn (g w) (Icc (0 : ℝ) 1) := by
      intro t ht
      have hne : f (γ t) ≠ 0 := hfree (γ t) (hγ_mem t ht)
      have h1 : ContinuousAt (fun s : ℝ => deriv f (γ s)) t :=
        (hderiv_cont.comp hγ_cont).continuousAt
      have h2 : ContinuousAt (fun s : ℝ => f (γ s)) t :=
        (hf_cont.comp hγ_cont).continuousAt
      exact ((h1.div h2 hne).mul continuousAt_const).continuousWithinAt
    have hA_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A (g w t) (Icc (0 : ℝ) 1) t := by
      intro t ht
      -- Extend g w continuously outside [0, 1] by clamping t to [0, 1]
      let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
      have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc (0 : ℝ) 1 := fun s =>
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hclamp_cont : Continuous clamp :=
        continuous_const.max (continuous_const.min continuous_id)
      let g' : ℝ → ℂ := fun s => g w (clamp s)
      have hg'_cont : Continuous g' := by
        refine continuous_iff_continuousAt.mpr fun s => ?_
        have hne : f (γ (clamp s)) ≠ 0 := hfree _ (hγ_mem _ (hclamp_mem s))
        have h1 : ContinuousAt (fun r : ℝ => deriv f (γ (clamp r))) s :=
          (hderiv_cont.comp (hγ_cont.comp hclamp_cont)).continuousAt
        have h2 : ContinuousAt (fun r : ℝ => f (γ (clamp r))) s :=
          (hf_cont.comp (hγ_cont.comp hclamp_cont)).continuousAt
        exact (h1.div h2 hne).mul continuousAt_const
      have hA_eq : EqOn A (fun u => Complex.log (f c) + ∫ s in (0 : ℝ)..u, g' s) (Icc (0 : ℝ) 1) := by
        intro u hu
        dsimp only [A]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hu.1] at hs
        have hcl : clamp s = s := by
          dsimp only [clamp]
          rw [min_eq_right (hs.2.trans hu.2), max_eq_right hs.1]
        dsimp only [g']
        rw [hcl]
      have hderiv' : HasDerivAt (fun u => Complex.log (f c) + ∫ s in (0 : ℝ)..u, g' s) (g' t) t := by
        have hint : IntervalIntegrable g' MeasureTheory.volume 0 t :=
          hg'_cont.intervalIntegrable 0 t
        have hsm : StronglyMeasurableAtFilter g' (𝓝 t) MeasureTheory.volume :=
          hg'_cont.stronglyMeasurableAtFilter _ _
        have hd := intervalIntegral.integral_hasDerivAt_right hint hsm hg'_cont.continuousAt
        simpa using hd.const_add (Complex.log (f c))
      have hcl_t : clamp t = t := by
        dsimp only [clamp]
        rw [min_eq_right ht.2, max_eq_right ht.1]
      have hderiv_w : HasDerivWithinAt (fun u => Complex.log (f c) + ∫ s in (0 : ℝ)..u, g' s)
          (g w t) (Icc (0 : ℝ) 1) t := by
        simpa [g', hcl_t] using hderiv'.hasDerivWithinAt
      exact hderiv_w.congr hA_eq (hA_eq ht)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (w - c) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa [γ] using (h1.mul_const (w - c)).const_add c
    have hfγ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (γ s)) (deriv f (γ t) * (w - c)) t := by
      intro t
      have h := ((hf (γ t)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_deriv t)
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
    -- Differentiate Φ(t) = f(γ(t)) * exp(-A(t)) on [0, 1]
    let Φ : ℝ → ℂ := fun t => f (γ t) * Complex.exp (-A t)
    have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ 0 (Icc (0 : ℝ) 1) t := by
      intro t ht
      have h1 : HasDerivWithinAt (fun s => f (γ s)) (deriv f (γ t) * (w - c)) (Icc (0 : ℝ) 1) t :=
        (hfγ_deriv t).hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun s => Complex.exp (-A s))
          (Complex.exp (-A t) * (-g w t)) (Icc (0 : ℝ) 1) t := by
        exact ((Complex.hasDerivAt_exp (-A t)).comp_hasDerivWithinAt t (hA_deriv t ht).neg)
      have hmul := h1.mul h2
      have hne : f (γ t) ≠ 0 := hfree (γ t) (hγ_mem t ht)
      have hzero : deriv f (γ t) * (w - c) * Complex.exp (-A t) +
          f (γ t) * (Complex.exp (-A t) * (-g w t)) = 0 := by
        have hgw : g w t = (deriv f (γ t) / f (γ t)) * (w - c) := rfl
        rw [hgw]
        field_simp [hne]
        ring
      rw [hzero] at hmul
      exact hmul
    have hΦ_const : Φ 1 = Φ 0 := by
      refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) ?_ ?_
        (by norm_num : (1 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      · exact fun t ht => (hΦ_deriv t ht).differentiableWithinAt
      · intro t ht
        have hd := (hΦ_deriv t ht).hasFDerivWithinAt
        rw [hd.fderivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)]
        ext
        simp
    have hΦ0 : Φ 0 = 1 := by
      dsimp only [Φ, γ, A]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, intervalIntegral.integral_same]
      rw [Complex.exp_neg, Complex.exp_log (hfree c (mem_ball_self hR₀)),
        mul_inv_cancel₀ (hfree c (mem_ball_self hR₀))]
    have hΦ1 : Φ 1 = f w * Complex.exp (-L w) := by
      dsimp only [Φ, γ, A, L]
      simp
    have hmul1 : f w * Complex.exp (-L w) = 1 := by rw [← hΦ1, hΦ_const, hΦ0]
    calc Complex.exp (L w) = 1 * Complex.exp (L w) := (one_mul _).symm
      _ = (f w * Complex.exp (-L w)) * Complex.exp (L w) := by rw [hmul1]
      _ = f w * (Complex.exp (-L w) * Complex.exp (L w)) := by ring
      _ = f w * Complex.exp (-L w + L w) := by rw [← Complex.exp_add]
      _ = f w := by simp
  -- Step 2: ContinuousOn L (ball c R₀) via parametric continuity of intervalIntegral on closed sub-balls
  have hL_cont : ContinuousOn L (ball c R₀) := by
    intro w₀ hw₀
    have hd_lt : dist w₀ c < R₀ := Metric.mem_ball.mp hw₀
    let r : ℝ := (dist w₀ c + R₀) / 2
    have hr_gt : dist w₀ c < r := by dsimp only [r]; linarith
    have hr_lt : r < R₀ := by dsimp only [r]; linarith
    -- Restrict g to closedBall c r × [0, 1] using radial projection to closedBall c r
    let proj : ℂ → ℂ := fun w =>
      if ‖w - c‖ ≤ r then w else c + ((r / ‖w - c‖ : ℝ) : ℂ) * (w - c)
    have hproj_mem : ∀ w : ℂ, proj w ∈ closedBall c r := by
      intro w
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [proj]
      split_ifs with h
      · exact h
      · push Not at h
        have hpos : 0 < ‖w - c‖ := lt_trans (lt_of_le_of_lt dist_nonneg hr_gt) h
        have hsub : c + ((r / ‖w - c‖ : ℝ) : ℂ) * (w - c) - c =
            ((r / ‖w - c‖ : ℝ) : ℂ) * (w - c) := by ring
        rw [hsub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (by linarith [dist_nonneg (x := w₀) (y := c)]) hpos.le)]
        field_simp [hpos.ne']
        exact le_rfl
    have hproj_cont : Continuous proj := by
      -- Express proj w = c + (min 1 (r / max r ‖w - c‖)) * (w - c)
      have hproj_eq : proj = fun w =>
          c + ((r / max r ‖w - c‖ : ℝ) : ℂ) * (w - c) := by
        ext w
        dsimp only [proj]
        split_ifs with h
        · rw [max_eq_left h, div_self (by linarith [dist_nonneg (x := w₀) (y := c)]),
            Complex.ofReal_one, one_mul]
          ring
        · push Not at h
          rw [max_eq_right h.le]
      rw [hproj_eq]
      have hden_ne : ∀ w : ℂ, max r ‖w - c‖ ≠ 0 := fun w =>
        ne_of_gt (lt_of_lt_of_le (by linarith [dist_nonneg (x := w₀) (y := c)]) (le_max_left _ _))
      have hscale : Continuous (fun w : ℂ => r / max r ‖w - c‖) :=
        continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm) hden_ne
      exact continuous_const.add ((Complex.continuous_ofReal.comp hscale).mul
        (continuous_id.sub continuous_const))
    let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc (0 : ℝ) 1 := fun s =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    let G : ℂ → ℝ → ℂ := fun w t => g (proj w) (clamp t)
    have hG_cont : Continuous (Function.uncurry G) := by
      refine continuous_iff_continuousAt.mpr fun ⟨w, t⟩ => ?_
      have hpw : proj w ∈ ball c R₀ :=
        closedBall_subset_ball hr_lt (hproj_mem w)
      have hpt : c + ((clamp t : ℝ) : ℂ) * (proj w - c) ∈ ball c R₀ :=
        radial_mem_ball hpw (hclamp_mem t).1 (hclamp_mem t).2
      have hne : f (c + ((clamp t : ℝ) : ℂ) * (proj w - c)) ≠ 0 := hfree _ hpt
      have harg_cont : Continuous (fun p : ℂ × ℝ =>
          c + ((clamp p.2 : ℝ) : ℂ) * (proj p.1 - c)) :=
        continuous_const.add
          ((Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_snd)).mul
            ((hproj_cont.comp continuous_fst).sub continuous_const))
      have h1 : ContinuousAt (fun p : ℂ × ℝ =>
          deriv f (c + ((clamp p.2 : ℝ) : ℂ) * (proj p.1 - c))) (w, t) :=
        (hderiv_cont.comp harg_cont).continuousAt
      have h2 : ContinuousAt (fun p : ℂ × ℝ =>
          f (c + ((clamp p.2 : ℝ) : ℂ) * (proj p.1 - c))) (w, t) :=
        (hf_cont.comp harg_cont).continuousAt
      have h3 : ContinuousAt (fun p : ℂ × ℝ => proj p.1 - c) (w, t) :=
        ((hproj_cont.comp continuous_fst).sub continuous_const).continuousAt
      exact (h1.div h2 hne).mul h3
    have hL'_cont : Continuous (fun w => Complex.log (f c) + ∫ t in (0 : ℝ)..1, G w t) :=
      continuous_const.add
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont 0 1)
    have hEq : ∀ᶠ w in 𝓝 w₀, L w = Complex.log (f c) + ∫ t in (0 : ℝ)..1, G w t := by
      have hmem_nhds : ball c r ∈ 𝓝 w₀ := isOpen_ball.mem_nhds (Metric.mem_ball.mpr hr_gt)
      filter_upwards [hmem_nhds] with w hw
      dsimp only [L]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpw : proj w = w := by
        dsimp only [proj]
        split_ifs with hle
        · rfl
        · exfalso
          exact hle (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hw).le)
      have hcl : clamp t = t := by
        dsimp only [clamp]
        rw [min_eq_right ht.2, max_eq_right ht.1]
      dsimp only [G]
      rw [hpw, hcl]
    exact (hL'_cont.continuousAt.congr (by filter_upwards [hEq] with w hw; exact hw.symm)).continuousWithinAt
  -- Step 3: DifferentiableOn ℂ L (ball c R₀) via local comparison with L w₀ + Complex.log (f z / f w₀)
  refine ⟨L, ?_, hexp⟩
  intro w₀ hw₀
  have hfw₀ : f w₀ ≠ 0 := hfree w₀ hw₀
  let loc : ℂ → ℂ := fun z => L w₀ + Complex.log (f z / f w₀)
  have hratio_cont : ContinuousAt (fun z => f z / f w₀) w₀ :=
    (hf_cont.continuousAt.div continuousAt_const hfw₀)
  have hratio_val : f w₀ / f w₀ = 1 := div_self hfw₀
  have hslit : ∀ᶠ z in 𝓝 w₀, f z / f w₀ ∈ Complex.slitPlane := by
    have h1 : (1 : ℂ) ∈ Complex.slitPlane := by simp [Complex.slitPlane]
    exact hratio_cont.eventually (Complex.isOpen_slitPlane.mem_nhds (by dsimp only; rw [hratio_val]; exact h1))
  have hloc_diff : DifferentiableAt ℂ loc w₀ := by
    have hratio_diff : DifferentiableAt ℂ (fun z => f z / f w₀) w₀ :=
      (hf w₀).div_const (f w₀)
    have hlog_diff : DifferentiableAt ℂ Complex.log (f w₀ / f w₀) := by
      rw [hratio_val]
      exact Complex.differentiableAt_log (by simp [Complex.slitPlane])
    exact (hlog_diff.comp w₀ hratio_diff).const_add (L w₀)
  have hL_contAt : ContinuousAt L w₀ := hL_cont.continuousAt (isOpen_ball.mem_nhds hw₀)
  have hdiff_contAt : ContinuousAt (fun z => L z - loc z) w₀ :=
    hL_contAt.sub hloc_diff.continuousAt
  have hdiff_val : L w₀ - loc w₀ = 0 := by
    dsimp only [loc]
    rw [hratio_val, Complex.log_one, add_zero, sub_self]
  have hsmall : ∀ᶠ z in 𝓝 w₀, ‖L z - loc z‖ < 1 := by
    have hmem : ball (0 : ℂ) 1 ∈ 𝓝 (L w₀ - loc w₀) := by
      rw [hdiff_val]
      exact Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [hdiff_contAt.eventually hmem] with z hz
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hL_eq_loc : ∀ᶠ z in 𝓝 w₀, L z = loc z := by
    filter_upwards [isOpen_ball.mem_nhds hw₀, hslit, hsmall] with z hz hzs hsm
    have hfz_ne : f z ≠ 0 := hfree z hz
    have hratio_ne : f z / f w₀ ≠ 0 := div_ne_zero hfz_ne hfw₀
    have hexp_loc : Complex.exp (loc z) = f z := by
      dsimp only [loc]
      rw [Complex.exp_add, hexp w₀ hw₀, Complex.exp_log hratio_ne]
      field_simp [hfw₀]
    have hexp_sub : Complex.exp (L z - loc z) = 1 := by
      rw [Complex.exp_sub, hexp z hz, hexp_loc, div_self hfz_ne]
    exact sub_eq_zero.mp (eq_zero_of_exp_eq_one_of_norm_lt_one hexp_sub hsm)
  exact (hloc_diff.congr_of_eventuallyEq hL_eq_loc).differentiableWithinAt

/-- Original Theorem 2 (Exact Multiplicative Schwarz–Harnack Inequality on a Zero-Free Disk):
For any entire `f : ℂ → ℂ`, `c : ℂ`, `R₀ > 0`, `T > 0` such that `f w ≠ 0` and `‖f w‖ ≤ T`
for all `w ∈ ball c R₀`, every `w ∈ ball c R₀` satisfies
`T * (‖f c‖ / T) ^ ((R₀ + dist c w) / (R₀ - dist c w)) ≤ ‖f w‖`
and
`‖f w‖ ≤ T * (‖f c‖ / T) ^ ((R₀ - dist c w) / (R₀ + dist c w))`. -/
public theorem zero_free_ball_multiplicative_harnack
    {f : ℂ → ℂ} {c : ℂ} {R₀ T : ℝ}
    (hf : Differentiable ℂ f) (hR₀ : 0 < R₀) (hT : 0 < T)
    (hfree : ∀ w ∈ ball c R₀, f w ≠ 0)
    (hbd : ∀ w ∈ ball c R₀, ‖f w‖ ≤ T)
    {w : ℂ} (hw : w ∈ ball c R₀) :
    T * (‖f c‖ / T) ^ ((R₀ + dist c w) / (R₀ - dist c w)) ≤ ‖f w‖ ∧
    ‖f w‖ ≤ T * (‖f c‖ / T) ^ ((R₀ - dist c w) / (R₀ + dist c w)) := by
  have hc_mem : c ∈ ball c R₀ := mem_ball_self hR₀
  have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr (hfree c hc_mem)
  have hfc_le : ‖f c‖ ≤ T := hbd c hc_mem
  have hdist_lt : dist c w < R₀ := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hw
  have hRsub_pos : 0 < R₀ - dist c w := by linarith
  have hRadd_pos : 0 < R₀ + dist c w := by linarith [dist_nonneg (x := c) (y := w)]
  rcases eq_or_lt_of_le hfc_le with hfc_eq | hfc_lt
  · -- Boundary case ‖f c‖ = T: by maximum modulus principle, f is constant on ball c R₀
    have hmax : IsMaxOn (norm ∘ f) (ball c R₀) c := by
      intro z hz
      change ‖f z‖ ≤ ‖f c‖
      rw [hfc_eq]
      exact hbd z hz
    have hconst : Set.EqOn f (Function.const ℂ (f c)) (ball c R₀) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball c R₀).isPreconnected isOpen_ball hf.differentiableOn hc_mem hmax
    have hfw_eq : ‖f w‖ = T := by
      rw [hconst hw, Function.const_apply, hfc_eq]
    rw [hfc_eq, div_self hT.ne', Real.one_rpow, Real.one_rpow, mul_one, hfw_eq]
    exact ⟨le_rfl, le_rfl⟩
  · -- Strict case ‖f c‖ < T: holomorphic log + Cayley transform + Schwarz lemma
    obtain ⟨L, hL_diff, hL_exp⟩ := zero_free_ball_exists_holomorphic_log hf hR₀ hfree
    let h : ℂ → ℂ := fun z => L z - (Real.log T : ℂ)
    have hh_diff : DifferentiableOn ℂ h (ball c R₀) :=
      hL_diff.sub (differentiableOn_const _)
    have hh_norm : ∀ z ∈ ball c R₀, Real.exp (h z).re = ‖f z‖ / T := by
      intro z hz
      have hre : (h z).re = (L z).re - Real.log T := by
        simp [h]
      rw [hre, Real.exp_sub, Real.exp_log hT, ← Complex.norm_exp, hL_exp z hz]
    have hh_re_le : ∀ z ∈ ball c R₀, (h z).re ≤ 0 := by
      intro z hz
      have h1 : Real.exp (h z).re ≤ 1 := by
        rw [hh_norm z hz]
        exact (div_le_one hT).mpr (hbd z hz)
      exact Real.exp_le_one_iff.mp h1
    have hhc_re_lt : (h c).re < 0 := by
      have h1 : Real.exp (h c).re < 1 := by
        rw [hh_norm c hc_mem]
        exact (div_lt_one hT).mpr hfc_lt
      exact Real.exp_lt_one_iff.mp h1
    -- Cayley transform φ(z) = (h z - h c) / (h z + star (h c))
    let φ : ℂ → ℂ := fun z => (h z - h c) / (h z + star (h c))
    have hden_ne : ∀ z ∈ ball c R₀, h z + star (h c) ≠ 0 := by
      intro z hz h0
      have hre0 : (h z + star (h c)).re = 0 := by rw [h0]; simp
      have hre_neg : (h z + star (h c)).re < 0 := by
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
        linarith [hh_re_le z hz, hhc_re_lt]
      linarith
    have hφ_diff : DifferentiableOn ℂ φ (ball c R₀) :=
      (hh_diff.sub (differentiableOn_const _)).div
        (hh_diff.add (differentiableOn_const _)) hden_ne
    have hφ_c : φ c = 0 := by
      dsimp only [φ]
      rw [sub_self, zero_div]
    have hφ_maps : Set.MapsTo φ (ball c R₀) (closedBall (φ c) 1) := by
      intro z hz
      rw [hφ_c, Metric.mem_closedBall, dist_zero_right]
      dsimp only [φ]
      rw [norm_div]
      refine (div_le_one (norm_pos_iff.mpr (hden_ne z hz))).mpr ?_
      -- Compare squared norms using Complex.normSq
      have hsq : Complex.normSq (h z - h c) ≤ Complex.normSq (h z + star (h c)) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        have h1 : (h z).re ≤ 0 := hh_re_le z hz
        have h2 : (h c).re < 0 := hhc_re_lt
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg (h z - h c)), ← Real.sqrt_sq (norm_nonneg (h z + star (h c))),
        Complex.sq_norm, Complex.sq_norm]
      exact Real.sqrt_le_sqrt hsq
    have hschwarz : dist (φ w) (φ c) ≤ 1 / R₀ * dist w c :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hφ_diff hφ_maps hw
    rw [hφ_c, dist_zero_right, one_div, inv_mul_eq_div, dist_comm w c] at hschwarz
    -- Set ρ := dist c w / R₀ ∈ [0, 1)
    set ρ : ℝ := dist c w / R₀
    have hρ_nn : 0 ≤ ρ := div_nonneg dist_nonneg hR₀.le
    have hρ_lt : ρ < 1 := (div_lt_one hR₀).mpr hdist_lt
    have hφ_norm : ‖h w - h c‖ ≤ ρ * ‖h w + star (h c)‖ := by
      dsimp only [φ] at hschwarz
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hden_ne w hw))] at hschwarz
      linarith
    -- Drop imaginary part: |x - x₀| ≤ ρ * (-(x + x₀))
    set x : ℝ := (h w).re
    set x₀ : ℝ := (h c).re
    have hx_le : x ≤ 0 := hh_re_le w hw
    have hx₀_lt : x₀ < 0 := hhc_re_lt
    have hsq_ineq : (x - x₀) ^ 2 ≤ ρ ^ 2 * (x + x₀) ^ 2 := by
      have hnsq : Complex.normSq (h w - h c) ≤ ρ ^ 2 * Complex.normSq (h w + star (h c)) := by
        have h1 : ‖h w - h c‖ ^ 2 ≤ (ρ * ‖h w + star (h c)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hφ_norm 2
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at h1
        exact h1
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at hnsq
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
      have him_nn : 0 ≤ ((h w).im - (h c).im) * ((h w).im - (h c).im) := mul_self_nonneg _
      have him_drop : ρ ^ 2 * (((h w).im + -(h c).im) * ((h w).im + -(h c).im)) ≤
          ((h w).im - (h c).im) * ((h w).im - (h c).im) := by
        have heq : (h w).im + -(h c).im = (h w).im - (h c).im := by ring
        rw [heq]
        nlinarith
      change (x - x₀) ^ 2 ≤ ρ ^ 2 * (x + x₀) ^ 2
      nlinarith
    have habs : |x - x₀| ≤ ρ * -(x + x₀) := by
      have hrhs_nn : 0 ≤ ρ * -(x + x₀) := mul_nonneg hρ_nn (by linarith)
      rw [← abs_of_nonneg hrhs_nn, ← sq_le_sq]
      calc (x - x₀) ^ 2 ≤ ρ ^ 2 * (x + x₀) ^ 2 := hsq_ineq
        _ = (ρ * -(x + x₀)) ^ 2 := by ring
    have hupper_x : x ≤ ((R₀ - dist c w) / (R₀ + dist c w)) * x₀ := by
      have h1 : x - x₀ ≤ ρ * -(x + x₀) := (abs_le.mp habs).2
      have h2 : (1 + ρ) * x ≤ (1 - ρ) * x₀ := by linarith
      have h1p : 0 < 1 + ρ := by linarith
      have h3 : x ≤ ((1 - ρ) / (1 + ρ)) * x₀ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1p]
        linarith
      have hratio : (1 - ρ) / (1 + ρ) = (R₀ - dist c w) / (R₀ + dist c w) := by
        dsimp only [ρ]
        field_simp [hR₀.ne', hRadd_pos.ne']
      rwa [hratio] at h3
    have hlower_x : ((R₀ + dist c w) / (R₀ - dist c w)) * x₀ ≤ x := by
      have h1 : -(ρ * -(x + x₀)) ≤ x - x₀ := (abs_le.mp habs).1
      have h2 : (1 + ρ) * x₀ ≤ (1 - ρ) * x := by linarith
      have h1m : 0 < 1 - ρ := by linarith
      have h3 : ((1 + ρ) / (1 - ρ)) * x₀ ≤ x := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1m]
        linarith
      have hratio : (1 + ρ) / (1 - ρ) = (R₀ + dist c w) / (R₀ - dist c w) := by
        dsimp only [ρ]
        field_simp [hR₀.ne', hRsub_pos.ne']
      rwa [hratio] at h3
    have hx₀_log : x₀ = Real.log (‖f c‖ / T) := by
      rw [← hh_norm c hc_mem, Real.log_exp]
    have hfw_exp : ‖f w‖ = T * Real.exp x := by
      have h1 := hh_norm w hw
      field_simp [hT.ne'] at h1 ⊢
      linarith
    have hfc_div_pos : 0 < ‖f c‖ / T := div_pos hfc_pos hT
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_def_of_pos hfc_div_pos, hfw_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hT.le
      rw [← hx₀_log, mul_comm]
      exact hlower_x
    · rw [Real.rpow_def_of_pos hfc_div_pos, hfw_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hT.le
      rw [← hx₀_log, mul_comm]
      exact hupper_x

/-- Original Theorem 3 (Exact Multiplicative Schwarz–Harnack Inequality on `Periods.hidden`):
For every `c ∈ Periods.hidden` (`R₀ := Metric.infDist c Mᶜ > 0`), every `n : ℕ`, and every
`w ∈ ball c R₀`:
`2 * (‖critical n c‖ / 2) ^ ((R₀ + dist c w) / (R₀ - dist c w)) ≤ ‖critical n w‖`
and
`‖critical n w‖ ≤ 2 * (‖critical n c‖ / 2) ^ ((R₀ - dist c w) / (R₀ + dist c w))`. -/
public theorem hidden_critical_multiplicative_harnack
    {c : ℂ} (hh : c ∈ Periods.hidden) (n : ℕ)
    {w : ℂ} (hw : w ∈ ball c (Metric.infDist c Mᶜ)) :
    2 * (‖critical n c‖ / 2) ^
        ((Metric.infDist c Mᶜ + dist c w) / (Metric.infDist c Mᶜ - dist c w)) ≤
      ‖critical n w‖ ∧
    ‖critical n w‖ ≤
      2 * (‖critical n c‖ / 2) ^
        ((Metric.infDist c Mᶜ - dist c w) / (Metric.infDist c Mᶜ + dist c w)) := by
  obtain ⟨hR₀, _, hfree_bd, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
  exact zero_free_ball_multiplicative_harnack (critical_entire n) hR₀ (by norm_num : (0 : ℝ) < 2)
    (fun z hz => (hfree_bd z hz n).1) (fun z hz => (hfree_bd z hz n).2) hw

/-- Original Theorem 4 (Uniform Sub-Disk Collapse of `critical`, `deriv critical`, and Shifted Orbit):
For every `c ∈ Periods.hidden` (`R₀ := Metric.infDist c Mᶜ > 0`), every deep-return sequence
`n : ℕ → ℕ` with `critical (n k) c → 0`, and every compact sub-disk radius `0 < r < R₀`:
1. `critical (n k) → 0` uniformly on `closedBall c r`.
2. `deriv (critical (n k)) → 0` uniformly on `closedBall c r`.
3. `deriv (critical (n k + 1)) → 1` uniformly on `closedBall c r`.
4. `critical (n k + 1 + j) → critical j` uniformly on `closedBall c r` for every fixed `j : ℕ`. -/
public theorem hidden_deep_return_uniform_subdisk_collapse
    {c : ℂ} (hh : c ∈ Periods.hidden) {n : ℕ → ℕ}
    (hcrit_zero : Tendsto (fun k => critical (n k) c) atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Metric.infDist c Mᶜ) :
    (∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r, ‖critical (n k) w‖ < ε) ∧
    (∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r, ‖deriv (critical (n k)) w‖ < ε) ∧
    (∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r, ‖deriv (critical (n k + 1)) w - 1‖ < ε) ∧
    (∀ j : ℕ, ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖critical (n k + 1 + j) w - critical j w‖ < ε) := by
  set R₀ := Metric.infDist c Mᶜ
  obtain ⟨hR₀, _, hfree_bd, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
  have hsub_ball : closedBall c r ⊆ ball c R₀ := closedBall_subset_ball hr
  -- Part 1: uniform collapse of critical (n k) to 0 on closedBall c r
  have hcrit_unif : ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r, ‖critical (n k) w‖ < ε := by
    intro ε hε
    let p : ℝ := (R₀ - r) / (R₀ + r)
    have hp_pos : 0 < p := div_pos (by linarith) (by linarith)
    have hnorm_zero : Tendsto (fun k => ‖critical (n k) c‖ / 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k => ‖critical (n k) c‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hcrit_zero
      simpa using h0.div_const 2
    have hrpow_zero : Tendsto (fun k => 2 * (‖critical (n k) c‖ / 2) ^ p) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ p) 0 :=
        Real.continuousAt_rpow_const 0 p (Or.inr hp_pos.le)
      have h1 : Tendsto (fun k => (‖critical (n k) c‖ / 2) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
        hcont.tendsto.comp hnorm_zero
      rw [Real.zero_rpow hp_pos.ne'] at h1
      simpa using h1.const_mul 2
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hrpow_zero) ε hε
    refine ⟨K, fun k hk w hw => ?_⟩
    have hw_ball : w ∈ ball c R₀ := hsub_ball hw
    have hdist_le : dist c w ≤ r := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hw
    have hexp_ge : p ≤ (R₀ - dist c w) / (R₀ + dist c w) := by
      dsimp only [p]
      rw [div_le_div_iff₀ (by linarith) (by linarith [dist_nonneg (x := c) (y := w)])]
      nlinarith
    have hbase_le : ‖critical (n k) c‖ / 2 ≤ 1 := by
      have := (hfree_bd c (mem_ball_self hR₀) (n k)).2
      linarith
    have hbase_pos : 0 < ‖critical (n k) c‖ / 2 :=
      div_pos (norm_pos_iff.mpr (hfree_bd c (mem_ball_self hR₀) (n k)).1) (by norm_num)
    have hhar := (hidden_critical_multiplicative_harnack hh (n k) hw_ball).2
    have hpow_le : (‖critical (n k) c‖ / 2) ^ ((R₀ - dist c w) / (R₀ + dist c w)) ≤
        (‖critical (n k) c‖ / 2) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hexp_ge
    have hK_bd : 2 * (‖critical (n k) c‖ / 2) ^ p < ε := by
      have hdist := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist
    calc ‖critical (n k) w‖
        ≤ 2 * (‖critical (n k) c‖ / 2) ^ ((R₀ - dist c w) / (R₀ + dist c w)) := hhar
      _ ≤ 2 * (‖critical (n k) c‖ / 2) ^ p := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ < ε := hK_bd
  -- Part 2: uniform collapse of deriv (critical (n k)) to 0 on closedBall c r via Pass 123 Theorem 2
  have hderiv_unif : ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖deriv (critical (n k)) w‖ < ε := by
    intro ε hε
    let C : ℝ := Real.sqrt 176 / (R₀ - r)
    have hC_pos : 0 < C := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
    let δ : ℝ := (ε / (2 * C)) ^ 2
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨K, hK⟩ := hcrit_unif δ hδ_pos
    refine ⟨K, fun k hk w hw => ?_⟩
    have hw_ball : w ∈ ball c R₀ := hsub_ball hw
    have hdist_le : dist c w ≤ r := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp hw
    have hRsub_ge : R₀ - r ≤ R₀ - dist c w := by linarith
    have hbd := ((hidden_zero_free_cauchy_harnack_deriv_bound hh (n k)).2.2 w hw_ball).2
    have hC_le : Real.sqrt 176 / (R₀ - dist c w) ≤ C :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by linarith) hRsub_ge
    have hsqrt_lt : Real.sqrt ‖critical (n k) w‖ < ε / (2 * C) := by
      have hlt : ‖critical (n k) w‖ < δ := hK k hk w hw
      have hsq : Real.sqrt ‖critical (n k) w‖ < Real.sqrt δ :=
        Real.sqrt_lt_sqrt (norm_nonneg _) hlt
      rwa [Real.sqrt_sq (by positivity)] at hsq
    calc ‖deriv (critical (n k)) w‖
        ≤ (Real.sqrt 176 / (R₀ - dist c w)) * Real.sqrt ‖critical (n k) w‖ := hbd
      _ ≤ C * Real.sqrt ‖critical (n k) w‖ :=
          mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hsqrt_lt hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := by linarith
  -- Part 3: uniform convergence of deriv (critical (n k + 1)) to 1 on closedBall c r
  have hderiv_succ_unif : ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖deriv (critical (n k + 1)) w - 1‖ < ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := hderiv_unif (ε / 4) (by linarith)
    refine ⟨K, fun k hk w hw => ?_⟩
    have hsub : deriv (critical (n k + 1)) w - 1 =
        2 * critical (n k) w * deriv (critical (n k)) w := by
      rw [param_succ w (n k)]
      ring
    rw [hsub, norm_mul, norm_mul, Complex.norm_ofNat]
    have hcrit_le : ‖critical (n k) w‖ ≤ 2 := (hfree_bd w (hsub_ball hw) (n k)).2
    have hderiv_lt : ‖deriv (critical (n k)) w‖ < ε / 4 := hK k hk w hw
    calc 2 * ‖critical (n k) w‖ * ‖deriv (critical (n k)) w‖
        ≤ 2 * 2 * ‖deriv (critical (n k)) w‖ := by gcongr
      _ < 2 * 2 * (ε / 4) := by linarith
      _ = ε := by ring
  -- Part 4: uniform convergence of critical (n k + 1 + j) to critical j on closedBall c r
  have horbit_unif : ∀ j : ℕ, ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r,
      ‖critical (n k + 1 + j) w - critical j w‖ < ε := by
    intro j
    induction j with
    | zero =>
      intro ε hε
      obtain ⟨K, hK⟩ := hcrit_unif (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
      refine ⟨K, fun k hk w hw => ?_⟩
      have hdiff : critical (n k + 1 + 0) w - critical 0 w = critical (n k) w ^ 2 := by
        simp only [Nat.add_zero]
        change (critical (n k) w ^ 2 + w) - w = critical (n k) w ^ 2
        ring
      rw [hdiff, norm_pow]
      have hlt : ‖critical (n k) w‖ < Real.sqrt ε := hK k hk w hw
      calc ‖critical (n k) w‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
            pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
        _ = ε := Real.sq_sqrt hε.le
    | succ j ih =>
      intro ε hε
      obtain ⟨K, hK⟩ := ih (ε / 4) (by linarith)
      refine ⟨K, fun k hk w hw => ?_⟩
      have hdiff : critical (n k + 1 + (j + 1)) w - critical (j + 1) w =
          (critical (n k + 1 + j) w - critical j w) *
            (critical (n k + 1 + j) w + critical j w) := by
        have h1 : critical (n k + 1 + (j + 1)) w = critical (n k + 1 + j) w ^ 2 + w := rfl
        have h2 : critical (j + 1) w = critical j w ^ 2 + w := rfl
        rw [h1, h2]
        ring
      rw [hdiff, norm_mul]
      have hsum_le : ‖critical (n k + 1 + j) w + critical j w‖ ≤ 4 := by
        have h1 : ‖critical (n k + 1 + j) w‖ ≤ 2 :=
          (hfree_bd w (hsub_ball hw) (n k + 1 + j)).2
        have h2 : ‖critical j w‖ ≤ 2 := (hfree_bd w (hsub_ball hw) j).2
        calc ‖critical (n k + 1 + j) w + critical j w‖
            ≤ ‖critical (n k + 1 + j) w‖ + ‖critical j w‖ := norm_add_le _ _
          _ ≤ 2 + 2 := add_le_add h1 h2
          _ = 4 := by norm_num
      have hlt : ‖critical (n k + 1 + j) w - critical j w‖ < ε / 4 := hK k hk w hw
      calc ‖critical (n k + 1 + j) w - critical j w‖ *
              ‖critical (n k + 1 + j) w + critical j w‖
          ≤ ‖critical (n k + 1 + j) w - critical j w‖ * 4 :=
            mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
        _ < (ε / 4) * 4 := by linarith
        _ = ε := by ring
  exact ⟨hcrit_unif, hderiv_unif, hderiv_succ_unif, horbit_unif⟩

/-- Original Theorem 5 (Bidirectional Deep-Return Propagation, Clopen Locus on `Periods.hidden`,
and Full Uniform Upgrade of Pass 123's Master Lock):
1. For every `c ∈ Periods.hidden`, every `w ∈ ball c (Metric.infDist c Mᶜ)`, and every
   `n : ℕ → ℕ`,
   `Tendsto (fun k => critical (n k) c) atTop (𝓝 0) ↔ Tendsto (fun k => critical (n k) w) atTop (𝓝 0)`.
2. Both the deep-return locus
   `S := {c : ℂ | c ∈ Periods.hidden ∧ ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k => critical (n k) c) atTop (𝓝 0)}`
   and its complement `Periods.hidden  S` are OPEN subsets of `ℂ` (hence `S` is clopen
   in `Periods.hidden`).
3. On `Periods.hidden ∩ coreExceptional ∩ InfiniteReturns`, Pass 123's lock upgrades to full
   uniform sub-disk collapse of `critical (n k)`, `deriv (critical (n k))`,
   `deriv (critical (n k + 1))`, and `critical (n k + 1 + j)` on every `closedBall c r`
   (`0 < r < R₀`), simultaneously with `ClearDiskDoublingTwin c ∨ DropTwin c` and twin
   hyperbolic centers accumulating on `sphere c R₀`. -/
public theorem hidden_deep_return_clopen_propagation_and_sphere_lock :
    (∀ {c : ℂ} (_ : c ∈ Periods.hidden) {w : ℂ} (_ : w ∈ ball c (Metric.infDist c Mᶜ))
      (n : ℕ → ℕ),
      Tendsto (fun k => critical (n k) c) atTop (𝓝 0) ↔
      Tendsto (fun k => critical (n k) w) atTop (𝓝 0)) ∧
    IsOpen {c : ℂ | c ∈ Periods.hidden ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k => critical (n k) c) atTop (𝓝 0)} ∧
    IsOpen (Periods.hidden \ {c : ℂ | c ∈ Periods.hidden ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k => critical (n k) c) atTop (𝓝 0)}) ∧
    (∀ {c : ℂ}, InfiniteReturns c → c ∈ coreExceptional → c ∈ Periods.hidden →
      let R₀ := Metric.infDist c Mᶜ
      0 < R₀ ∧
      ball c R₀ ⊆ Periods.hidden ∧
      (∀ n : ℕ → ℕ, Tendsto (fun k => critical (n k) c) atTop (𝓝 0) →
        ∀ r : ℝ, 0 < r → r < R₀ →
          (∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r, ‖critical (n k) w‖ < ε) ∧
          (∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r, ‖deriv (critical (n k)) w‖ < ε) ∧
          (∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r, ‖deriv (critical (n k + 1)) w - 1‖ < ε) ∧
          (∀ j : ℕ, ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ w ∈ closedBall c r,
            ‖critical (n k + 1 + j) w - critical j w‖ < ε)) ∧
      (ClearDiskDoublingTwin c ∨ DropTwin c) ∧
      ∃ (w : ℂ) (H G : ℕ → ↑components),
        w ∈ sphere c R₀ ∧
        Tendsto (fun k => (central (H k)).val) atTop (𝓝 w) ∧
        Tendsto (fun k => (central (G k)).val) atTop (𝓝 w) ∧
        Tendsto (fun k => jac (H k)) atTop atTop ∧
        Tendsto (fun k => score c (H k)) atTop atTop) := by
  have hequiv : ∀ {c : ℂ} (_ : c ∈ Periods.hidden) {w : ℂ}
      (_ : w ∈ ball c (Metric.infDist c Mᶜ)) (n : ℕ → ℕ),
      Tendsto (fun k => critical (n k) c) atTop (𝓝 0) ↔
      Tendsto (fun k => critical (n k) w) atTop (𝓝 0) := by
    intro c hh w hw n
    set R₀ := Metric.infDist c Mᶜ
    obtain ⟨hR₀, _, _, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
    have hdist_lt : dist c w < R₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hw
    have hp_pos : 0 < (R₀ - dist c w) / (R₀ + dist c w) :=
      div_pos (by linarith) (by linarith [dist_nonneg (x := c) (y := w)])
    have hq_pos : 0 < (R₀ + dist c w) / (R₀ - dist c w) :=
      div_pos (by linarith [dist_nonneg (x := c) (y := w)]) (by linarith)
    constructor
    · intro hc0
      rw [tendsto_zero_iff_norm_tendsto_zero] at hc0 ⊢
      have hdiv : Tendsto (fun k => ‖critical (n k) c‖ / 2) atTop (𝓝 0) := by
        simpa using hc0.div_const 2
      have hcont : ContinuousAt (fun x : ℝ => x ^ ((R₀ - dist c w) / (R₀ + dist c w))) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr hp_pos.le)
      have hpow : Tendsto
          (fun k => 2 * (‖critical (n k) c‖ / 2) ^ ((R₀ - dist c w) / (R₀ + dist c w)))
          atTop (𝓝 0) := by
        have h1 := hcont.tendsto.comp hdiv
        rw [Real.zero_rpow hp_pos.ne'] at h1
        simpa using h1.const_mul 2
      exact squeeze_zero (fun k => norm_nonneg _)
        (fun k => (hidden_critical_multiplicative_harnack hh (n k) hw).2) hpow
    · intro hw0
      rw [tendsto_zero_iff_norm_tendsto_zero] at hw0 ⊢
      have hdiv : Tendsto (fun k => ‖critical (n k) w‖ / 2) atTop (𝓝 0) := by
        simpa using hw0.div_const 2
      have hcont : ContinuousAt (fun x : ℝ => x ^ ((R₀ - dist c w) / (R₀ + dist c w))) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr hp_pos.le)
      have hpow : Tendsto
          (fun k => 2 * (‖critical (n k) w‖ / 2) ^ ((R₀ - dist c w) / (R₀ + dist c w)))
          atTop (𝓝 0) := by
        have h1 := hcont.tendsto.comp hdiv
        rw [Real.zero_rpow hp_pos.ne'] at h1
        simpa using h1.const_mul 2
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hpow
      have hlow := (hidden_critical_multiplicative_harnack hh (n k) hw).1
      have hdiv_le : (‖critical (n k) c‖ / 2) ^ ((R₀ + dist c w) / (R₀ - dist c w)) ≤
          ‖critical (n k) w‖ / 2 := by linarith
      have hrpow_le := Real.rpow_le_rpow (by positivity) hdiv_le hp_pos.le
      rw [← Real.rpow_mul (by positivity)] at hrpow_le
      have hprod1 : ((R₀ + dist c w) / (R₀ - dist c w)) * ((R₀ - dist c w) / (R₀ + dist c w)) = 1 := by
        field_simp [(show R₀ - dist c w ≠ 0 by linarith),
          (show R₀ + dist c w ≠ 0 by linarith [dist_nonneg (x := c) (y := w)])]
      rw [hprod1, Real.rpow_one] at hrpow_le
      linarith
  have hS_open : IsOpen {c : ℂ | c ∈ Periods.hidden ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k => critical (n k) c) atTop (𝓝 0)} := by
    rw [Metric.isOpen_iff]
    intro c ⟨hh, n, hmono, hc0⟩
    obtain ⟨hR₀, hball_hidden, _, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
    exact ⟨Metric.infDist c Mᶜ, hR₀, fun w hw =>
      ⟨hball_hidden hw, n, hmono, (hequiv hh hw n).mp hc0⟩⟩
  have hSc_open : IsOpen (Periods.hidden \ {c : ℂ | c ∈ Periods.hidden ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun k => critical (n k) c) atTop (𝓝 0)}) := by
    rw [Metric.isOpen_iff]
    intro c ⟨hh, hnot⟩
    obtain ⟨hR₀, hball_hidden, _, _⟩ := hidden_maximal_ball_subset_hidden_and_zero_free hh
    refine ⟨Metric.infDist c Mᶜ, hR₀, fun w hw => ⟨hball_hidden hw, fun ⟨_, n, hmono, hw0⟩ => ?_⟩⟩
    exact hnot ⟨hh, n, hmono, (hequiv hh hw n).mpr hw0⟩
  refine ⟨hequiv, hS_open, hSc_open, ?_⟩
  intro c hinf hcore hh
  obtain ⟨hR₀, hball_hidden, _, hsub, htwin⟩ :=
    hidden_infiniteReturns_deep_return_collapse_and_sphere_lock hinf hcore hh
  refine ⟨hR₀, hball_hidden, ?_, hsub, htwin⟩
  intro n hc0 r hr0 hr
  exact hidden_deep_return_uniform_subdisk_collapse hh hc0 hr0 hr

end
end MandelbrotArea.Periods
