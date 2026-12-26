module

public import MandelbrotArea.StationaryDefectDisk
public import MandelbrotArea.StationaryZoomOverlap
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Relative pullbacks on the regular set

Off the limiting marks and zeros, the initial and final coefficients
converge to the same nonvanishing function. Their relative change then
tends locally uniformly to zero, and the overlap estimate controls the
integrated triangle defect on each compact subset.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Stationary.Focus

private lemma relative_at (S : Focus) {x : ℂ} (off : x ∉ S.Z)
    (safe : ∀ j < S.p, S.Y S.p x ≠ S.X j) (nz : S.q x ≠ 0) :
    AnalyticAt ℂ (relative S.q S.Hret) x := by
  have away : S.Hret x ∉ S.Z := by
    rintro ⟨j,hj,e⟩
    have d := congrArg S.Ψ e
    rw [B,Hret,G,comp_apply,S.psi_back,S.psi_back] at d
    exact safe j hj d.symm
  have a : AnalyticAt ℂ S.Hret x := (S.G_entire S.p).analyticAt x
  have b : AnalyticAt ℂ (pull S.q S.Hret) x :=
    (a.deriv.pow 2).mul ((S.q_local away).comp a)
  exact (b.div (S.q_local off) nz).sub analyticAt_const

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q : ℂ → ℂ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)

include mu an t

private lemma relative_close (K : Set ℂ) (hc : IsCompact K)
    (sub : K ⊆ {z : ℂ | z ∉ E A U ∧ q z ≠ 0}) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι),
      ∀ x ∈ K, c ≤ ‖(A i).q x‖ ∧ ‖relative (A i).q (A i).Hret x‖ < ε := by
  have mem : K ⊆ (E A U)ᶜ := fun _ hx ↦ (sub hx).1
  obtain ⟨m,mp,lower⟩ := hc.exists_forall_le' (an.continuousOn.norm.mono mem)
    (fun _ hx ↦ norm_pos_iff.mpr (sub hx).2)
  have h := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp (t.mono mem)
  have g := full_limit mu an t K hc mem
  refine ⟨m/2,half_pos mp,?_⟩
  intro ε ep
  have dp := half_pos (mul_pos ep (half_pos mp))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (half_pos mp),
    Metric.tendstoUniformlyOn_iff.mp h _ dp,Metric.tendstoUniformlyOn_iff.mp g _ dp]
    with i h₀ h₁ h₂ x hx
  have low : m/2 ≤ ‖(A i).q x‖ := by
    have a := h₀ x hx
    rw [dist_eq_norm] at a
    linarith only [a,lower x hx,norm_sub_norm_le (q x) ((A i).q x)]
  have p := (half_pos mp).trans_le low
  refine ⟨low,?_⟩
  rw [relative,← (A i).full_pull,div_sub_one (norm_pos_iff.mp p),norm_div,div_lt_iff₀ p,
    ← dist_eq_norm]
  refine (dist_triangle_left _ _ (q x)).trans_lt ?_
  exact ((add_lt_add (h₂ x hx) (h₁ x hx)).trans_eq (add_halves _)).trans_le
    (mul_le_mul_of_nonneg_left low ep.le)

/-- The relative change tends to zero locally uniformly off the limiting
marks and the zeros of the limiting differential. -/
public theorem relative_limit :
    TendstoLocallyUniformlyOn (fun i ↦ relative (A i).q (A i).Hret) (fun _ ↦ (0:ℂ))
      (U : Filter ι) {z : ℂ | z ∉ E A U ∧ q z ≠ 0} := by
  have op : IsOpen {z : ℂ | z ∉ E A U ∧ q z ≠ 0} :=
    an.continuousOn.isOpen_inter_preimage (E_closed A U).isOpen_compl
      (isOpen_compl_singleton (x:=(0:ℂ)))
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact op]
  intro K sub hc
  obtain ⟨_,_,b⟩ := relative_close mu an t K hc sub
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε ep ↦ ?_
  filter_upwards [b ε ep] with i hi x hx
  rw [dist_zero_left]
  exact (hi x hx).2

/-- On each regular compact set the relative pullback is eventually
analytic and small, with a uniform lower bound on the denominator and
a defect integral bounded linearly in the multiplier gap. -/
public theorem relative_data (K : Set ℂ) (hc : IsCompact K)
    (sub : K ⊆ {z : ℂ | z ∉ E A U ∧ q z ≠ 0}) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∀ᶠ i in (U : Filter ι),
      AnalyticOnNhd ℂ (relative (A i).q (A i).Hret) K ∧
      IntegrableOn (difference (A i).q (A i).Hret) K ∧
      (∫ w in K, difference (A i).q (A i).Hret w) ≤ L * ‖(A i).μ-1‖ ∧
      ∀ x ∈ K, c ≤ ‖(A i).q x‖ ∧ ‖relative (A i).q (A i).Hret x‖ ≤ 1 := by
  have mem : K ⊆ (E A U)ᶜ := fun _ hx ↦ (sub hx).1
  obtain ⟨δ,dp,clear⟩ := E_clear hc mem
  obtain ⟨N,ov⟩ := zoom_overlap mu K hc
  obtain ⟨c,cp,near⟩ := relative_close mu an t K hc sub
  refine ⟨c,N*(60*π)+1,cp,by positivity,?_⟩
  filter_upwards [clear,ov,near 1 one_pos,full_safe mu K hc mem] with i gap count b safe
  obtain ⟨it,lim⟩ := (A i).scaled_budget hc safe.1 safe.2 count
  refine ⟨?_,it,?_,fun x hx ↦ ⟨(b x hx).1,(b x hx).2.le⟩⟩
  · intro x hx
    exact (A i).relative_at (fun hx' ↦ dp.not_ge ((gap x hx x hx').trans_eq (dist_self _)))
      (safe.2 x hx) (norm_pos_iff.mp (cp.trans_le (b x hx).1))
  have m : 1/(A i).M ≤ 1 := (div_le_one (A i).mp).mpr (A i).prof.one
  apply (lim.trans (mul_le_of_le_one_right (by positivity) m)).trans
  linarith only [norm_nonneg ((A i).μ-1)]

end MandelbrotArea.Periods.Stationary.Focus
