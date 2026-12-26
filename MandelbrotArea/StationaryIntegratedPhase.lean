module

public import MandelbrotArea.StationaryPhase
public import MandelbrotArea.StationaryRelativeVariation
public import MandelbrotArea.StationaryLocalPole
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Ring

/-!
# An integral bound on the phase of the first variation

On a compact set of regular points the scaled defects converge uniformly.
Cancel the multiplier displacement in the finite estimate before taking
the limit, retaining the reciprocal normalization even if it tends to zero.
-/

open Set Filter Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Stationary.Focus

private lemma uniform_integral {ι : Type} {l : Filter ι} {F : ι → ℂ → ℝ}
    {f : ℂ → ℝ} {K : Set ℂ} (hk : IsCompact K) (a : ContinuousOn f K)
    (t : TendstoUniformlyOn F f l K) (int : ∀ᶠ i in l, IntegrableOn (F i) K) :
    Tendsto (fun i ↦ ∫ z in K, F i z) l (𝓝 (∫ z in K, f z)) := by
  refine Metric.tendsto_nhds.mpr fun ε ep ↦ ?_
  let δ := ε / (volume.real K + 1)
  have p : 0 < volume.real K + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have dp : 0 < δ := div_pos ep p
  filter_upwards [int, Metric.tendstoUniformlyOn_iff.mp t _ dp] with i hi close
  rw [dist_comm, dist_eq_norm, ← integral_sub (a.integrableOn_compact hk) hi]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (C := δ) hk.measure_lt_top ?_) ?_
  · intro z hz
    rw [← dist_eq_norm]
    exact (close z hz).le
  exact (mul_lt_mul_of_pos_left (lt_add_one _) dp).trans_eq (div_mul_cancel₀ _ p.ne')

private lemma divided_budget (S : Focus) {K : Set ℂ} {N : ℕ} (hk : IsCompact K)
    (inj : ∀ j ≤ S.p, InjOn (S.Y j) K)
    (off : ∀ x ∈ K, ∀ j < S.p, S.Y S.p x ≠ S.X j)
    (ov : ForwardMultiplicity S.c S.p S.Ψ K N) :
    IntegrableOn (fun z ↦ difference S.q S.Hret z / ‖S.τ‖) K ∧
      (∫ z in K, difference S.q S.Hret z / ‖S.τ‖) ≤ N * (60 * π) * S.α := by
  obtain ⟨int, bound⟩ := S.scaled_budget hk inj off ov
  refine ⟨int.div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ (norm_pos_iff.mpr S.tau_ne)]
  refine bound.trans_eq ?_
  unfold α τ
  ring

/-- The factor from the reciprocal normalization survives the limit.
The estimate holds also when that factor tends to zero. -/
public theorem integrated_phase {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}
    {q v : ℂ → ℂ} {d : ℝ} {θ : ℂ} {N : ℕ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (td : Tendsto (fun i ↦ (A i).α) (U : Filter ι) (𝓝 d))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v (U : Filter ι) univ)
    (av : Differentiable ℂ v)
    (dir : Tendsto (fun i ↦ (A i).τ / (‖(A i).τ‖:ℂ)) (U : Filter ι) (𝓝 θ))
    (K : Set ℂ) (hk : IsCompact K) (sub : K ⊆ {z : ℂ | z ∉ E A U ∧ q z ≠ 0})
    (ov : ∀ᶠ i in (U : Filter ι), ForwardMultiplicity (A i).c (A i).p (A i).Ψ K N) :
    (∫ z in K, phase θ (2 * deriv v z * q z + v z * deriv q z) (q z)) ≤
      N * (60 * π) * d := by
  have reg : K ⊆ (E A U)ᶜ := fun _ hz ↦ (sub hz).1
  have ne : ∀ z ∈ K, q z ≠ 0 := fun _ hz ↦ (sub hz).2
  have a := an.continuousOn.mono reg
  have b : ContinuousOn (fun z ↦ 2 * deriv v z * q z + v z * deriv q z) K :=
    ((continuousOn_const.mul av.deriv.continuous.continuousOn).mul a).add
      (av.continuous.continuousOn.mul (an.deriv.continuousOn.mono reg))
  have time : Tendsto (fun i ↦ (A i).τ) (U : Filter ι) (𝓝 0) := by
    have h := Sample.complex_limit (A := fun i ↦ (A i).toSample) mu
    simpa only [sub_self] using h.sub_const 1
  have vari := (first_variation mu an t conv).mono reg
  have lim := difference_limit a b ne (t.mono reg) vari time
    (Eventually.of_forall fun i ↦ (A i).tau_ne) dir
  have uni := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp lim
  have budget := ((full_safe mu K hk reg).and ov).mono fun i h ↦
    divided_budget (A i) hk h.1.1 h.1.2 h.2
  have result := uniform_integral hk (phase_continuousOn θ a b ne) uni
    (budget.mono fun _ h ↦ h.1)
  exact le_of_tendsto_of_tendsto result (td.const_mul (N * (60 * π)))
    (budget.mono fun _ h ↦ h.2)

end MandelbrotArea.Periods.Stationary.Focus
