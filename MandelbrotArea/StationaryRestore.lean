module

public import MandelbrotArea.StationaryProduct
public import MandelbrotArea.StationaryNormalized
public import MandelbrotArea.StationaryLocalPole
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

/-!
# Transport without the auxiliary normalization
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus
variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q v : ℂ → ℂ} {d : ℝ}

/-- If the reciprocal normalization has a nonzero limit then all
pullbacks, without a normalization, converge to the same differential. -/
public theorem restore (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (td : Tendsto (fun i ↦ (A i).α) (U : Filter ι) (𝓝 d)) (dp : 0 < d)
    {k : ι → ℕ} (hk : ∀ᶠ i in (U : Filter ι), k i ≤ (A i).p) :
    TendstoLocallyUniformlyOn (fun i ↦ pull (A i).Q ((A i).Y (k i)))
      (fun z ↦ q z / (d:ℂ)) (U : Filter ι) (E A U)ᶜ := by
  have op := (E_closed A U).isOpen_compl
  apply op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  let l := (U : Filter ι) ×ˢ 𝓝 x
  have base : Tendsto (fun y : ι × ℂ ↦ q y.2) l (𝓝 (q x)) :=
    (an x hx).continuousAt.tendsto.comp tendsto_snd
  have n := op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
    (normalized_limit mu an t hk) x hx
  have u := base.congr_uniformity n
  have a : Tendsto (fun y : ι × ℂ ↦ ((A y.1).α:ℂ)) l (𝓝 (d:ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp td).comp tendsto_fst
  have tr : Tendsto (fun y : ι × ℂ ↦ pull (A y.1).Q ((A y.1).Y (k y.1)) y.2)
      l (𝓝 (q x / (d:ℂ))) := by
    refine (u.div a (Complex.ofReal_ne_zero.mpr dp.ne')).congr fun y ↦ ?_
    change _ / ((A y.1).M : ℂ) / ((A y.1).α : ℂ) = _
    rw [α,Complex.ofReal_div,Complex.ofReal_one,div_div_eq_mul_div,div_one,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (A y.1).mp.ne')]
  exact ((base.div_const (d:ℂ)).prodMk_nhds tr).mono_right (nhds_le_uniformity _)

public theorem normalized_product_impossible
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (td : Tendsto (fun i ↦ (A i).α) (U : Filter ι) (𝓝 d)) (dp : 0 < d)
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (av : Differentiable ℂ v) (prod : ∀ x ∈ (E A U)ᶜ, (v x)^2 * q x = d)
    (growth : E A U = range (fun m : ℤ ↦ (m:ℂ)) →
      ∃ C : ℝ, ∀ z : ℂ, 1 ≤ |z.im| → ‖q z‖ ≤ C * (1 + ‖z‖)^3) : False := by
  apply product_impossible (q := fun z ↦ q z / (d:ℂ)) mu conv av an.div_const
    (fun _ h ↦ restore mu an t td dp (h.mono fun _ l ↦ l.le))
  · intro x hx
    rw [← mul_div_assoc,prod x hx,div_self (Complex.ofReal_ne_zero.mpr dp.ne')]
  intro m
  obtain ⟨C,b⟩ := growth m
  refine ⟨C/d,fun z hz ↦ ?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg dp.le,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (b z hz) dp.le

end Focus

end
end MandelbrotArea.Periods.Stationary
