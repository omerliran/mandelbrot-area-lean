module

public import MandelbrotArea.DiskJetPositive
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Complex continuation from a one-sided sign condition on a real Taylor series
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

open FormalMultilinearSeries
open scoped NNReal ENNReal
variable {f : ℝ → ℝ}

@[expose] public def stablySigned (f : ℝ → ℝ) :=
  (∀ᶠ n in atTop, 0 ≤ jet f n) ∨ (∀ᶠ n in atTop, jet f n ≤ 0)

@[expose] public def seriesR (f : ℝ → ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  ofScalars ℝ (coeff f)

@[expose] public def seriesC (f : ℝ → ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun i ↦ (coeff f i:ℂ))

public lemma real_series (h : AnalyticAt ℝ f 0) :
    f =ᶠ[𝓝 0] (seriesR f).sum := by
  obtain ⟨p,R,d⟩ := h
  filter_upwards [eball_mem_nhds _ d.r_pos] with t l
  have e := (d.hasSum l).tsum_eq
  rw [zero_add] at e
  rw [← e,FormalMultilinearSeries.sum]
  refine tsum_congr fun i ↦ ?_
  rw [apply_eq_pow_smul_coeff,apply_eq_pow_smul_coeff,seriesR,coeff_ofScalars,
    d.hasFPowerSeriesAt.coeff_eq_iteratedDeriv_div]
  rfl

public lemma coe_series (f : ℝ → ℝ) (t : ℝ) :
    (seriesC f).sum t = ↑((seriesR f).sum t) := by
  rw [FormalMultilinearSeries.sum,FormalMultilinearSeries.sum,Complex.ofReal_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [apply_eq_pow_smul_coeff,apply_eq_pow_smul_coeff,seriesR,seriesC,
    coeff_ofScalars,coeff_ofScalars,smul_eq_mul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]

public lemma disk_analytic {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (P : FormalMultilinearSeries 𝕜 𝕜 𝕜)
    (h : ∀ s ∈ Ico 0 a, ∃ M : ℝ, ∀ n, ‖P n‖ * s^n ≤ M) :
    AnalyticOnNhd 𝕜 P.sum (ball 0 a) := by
  apply FormalMultilinearSeries.analyticOnNhd.mono
  intro x hx
  obtain ⟨r,b,d⟩ := exists_between (mem_ball.mp hx)
  let v : ℝ≥0 := ⟨r,dist_nonneg.trans b.le⟩
  obtain ⟨M,u⟩ := h r ⟨v.2,d⟩
  rw [mem_eball,edist_dist]
  have e := P.le_radius_of_bound M (r:=v) u
  exact lt_of_lt_of_le (by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt b)).mpr b) e

/-- A real analytic germ with coefficients of one sign beyond
any finite cutoff admits a holomorphic extension to the entire disk. -/
public theorem pringsheim (p : 0 < a) (h : AnalyticOnNhd ℝ f (Ico 0 a))
    (e : stablySigned f) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 a) ∧ ∀ s ∈ Ico 0 a, F s = ↑(f s) := by
  have r : AnalyticOnNhd ℝ (seriesR f).sum (ball 0 a) := by
    apply disk_analytic
    intro s hs
    obtain ⟨M,k⟩ := one_sign_bound h hs e
    exact ⟨M,fun n ↦ by rw [seriesR,ofScalars_norm,Real.norm_eq_abs]; exact k n⟩
  have d : AnalyticOnNhd ℂ (seriesC f).sum (ball 0 a) := by
    apply disk_analytic
    intro s hs
    obtain ⟨M,k⟩ := one_sign_bound h hs e
    exact ⟨M,fun n ↦ by
      rw [seriesC,ofScalars_norm,Complex.norm_real,Real.norm_eq_abs]; exact k n⟩
  have b : Ico (0:ℝ) a ⊆ ball 0 a := by
    intro x hx
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2
  have u : (0:ℝ) ∈ Ico 0 a := ⟨le_rfl,p⟩
  have m := h.eqOn_of_preconnected_of_eventuallyEq (r.mono b)
    isPreconnected_Ico u (real_series (h _ u))
  exact ⟨_,d,fun s hs ↦ (coe_series f s).trans (congrArg Complex.ofReal (m hs).symm)⟩

end Radical

end
end MandelbrotArea.Rigidity.Segment
