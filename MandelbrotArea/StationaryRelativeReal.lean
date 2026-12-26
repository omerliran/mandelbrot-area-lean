module

public import MandelbrotArea.StationaryBase
public import MandelbrotArea.StationaryRelative
public import MandelbrotArea.StationaryRegularSet
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A constant limit of the rescaled relative change

On a compact regular set the integrated difference between the norm and
the real part is controlled by the multiplier gap divided by the chosen
scale. When this ratio vanishes, continuity forces the limit to be real
everywhere. The open mapping theorem then gives constancy.
-/

open Set Filter Metric MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus
noncomputable section

private def gap (z : ℂ) : ℝ := ‖z‖ - z.re

private lemma gap_cont : Continuous gap :=
  continuous_norm.sub Complex.continuous_re

private lemma gap_close {x y : ℂ} {ε : ℝ} (near : dist x y < ε/2) :
    gap x ≤ gap y + ε := by
  have h := Complex.abs_re_le_norm (x-y)
  rw [Complex.sub_re] at h
  rw [dist_eq_norm] at near
  unfold gap
  linarith only [near,norm_sub_norm_le x y,(abs_le.mp h).1]

private lemma compact_bound (S : Focus) (a : ℂ) {K : Set ℂ} {c L ε : ℝ} {g : ℂ → ℂ}
    (cp : 0 < c) (hc : IsCompact K) (cg : ContinuousOn g K)
    (it : IntegrableOn (difference S.q S.Hret) K)
    (mass : (∫ w in K, difference S.q S.Hret w) ≤ L * ‖S.τ‖)
    (ctrl : ∀ z ∈ K, c ≤ ‖S.q z‖ ∧ ‖S.φ z‖ ≤ 1)
    (near : ∀ z ∈ K, dist (g z) (S.φ z / (S.scale a:ℂ)) < ε/2) :
    (∫ z in K, gap (g z)) ≤ (2/c*L) * (‖S.τ‖ / S.scale a) + volume.real K * ε := by
  have sp := S.scale_pos a
  have u : IntegrableOn (fun z ↦ gap (g z)) K :=
    (gap_cont.comp_continuousOn cg).integrableOn_compact hc
  have d : IntegrableOn (fun z ↦ (2/c * difference S.q S.Hret z) / S.scale a) K :=
    Integrable.div_const (it.const_mul _) _
  have t : IntegrableOn (fun _ : ℂ ↦ ε) K := integrableOn_const hc.measure_lt_top.ne
  calc
    _ ≤ ∫ z in K, (2/c * difference S.q S.Hret z) / S.scale a + ε := by
      refine setIntegral_mono_on u (d.add t) hc.measurableSet fun z hz ↦ ?_
      apply (gap_close (near z hz)).trans
      apply add_le_add_left
      rw [gap,norm_div,Complex.norm_real,Real.norm_of_nonneg sp.le,Complex.div_ofReal_re,
        ← sub_div]
      exact div_le_div_of_nonneg_right (relative_defect cp (ctrl z hz).1 (ctrl z hz).2) sp.le
    _ ≤ _ := by
      rw [integral_add d t,integral_div,integral_const_mul,setIntegral_const,smul_eq_mul]
      apply add_le_add_left
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mass (by positivity :
        0 ≤ 2/c)) sp.le).trans_eq (by ring)

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {q : ℂ → ℂ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (an : AnalyticOnNhd ℂ q (E A U)ᶜ)
    (t : TendstoLocallyUniformlyOn (fun i ↦ (A i).q) q (U : Filter ι) (E A U)ᶜ)
    (peak : ∃ x ∈ (E A U)ᶜ, 1 ≤ ‖q x‖)
    {a : ℂ} {g : ℂ → ℂ}
    (van : Tendsto (fun i ↦ ‖(A i).τ‖/(A i).scale a) (U : Filter ι) (𝓝 0))
    (ag : AnalyticOnNhd ℂ g {z : ℂ | z ∉ E A U ∧ q z ≠ 0})
    (lim : TendstoLocallyUniformlyOn (fun i z ↦ (A i).φ z / ((A i).scale a:ℂ)) g
      (U : Filter ι) {z : ℂ | z ∉ E A U ∧ q z ≠ 0})

include mu an t van ag lim in
private lemma gap_zero (K : Set ℂ) (hc : IsCompact K)
    (sub : K ⊆ {z : ℂ | z ∉ E A U ∧ q z ≠ 0}) :
    (∫ z in K, gap (g z)) = 0 := by
  obtain ⟨c,L,cp,_,data⟩ := relative_data mu an t K hc sub
  have tend := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
    (lim.mono sub)
  have zero := van.const_mul (2/c*L)
  rw [mul_zero] at zero
  refine le_antisymm (le_of_forall_pos_le_add ?_)
    (integral_nonneg fun _ ↦ sub_nonneg.mpr (Complex.re_le_norm _))
  intro ε ep
  let δ := ε/(volume.real K + 1)
  have p : 0 < volume.real K + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have dp : 0 < δ := div_pos ep p
  have small : volume.real K * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq
      (mul_div_cancel₀ _ p.ne')
  apply ge_of_tendsto (zero.add_const ε)
  filter_upwards [data,tendstoUniformlyOn_iff.mp tend _ (half_pos dp)]
    with i h near
  exact ((A i).compact_bound a cp hc (ag.continuousOn.mono sub) h.2.1 h.2.2.1 h.2.2.2 near).trans
    (add_le_add le_rfl small)

private lemma im_zero {V : Set ℂ} {f : ℂ → ℂ} (op : IsOpen V) (cg : ContinuousOn f V)
    (zero : ∀ K : Set ℂ, IsCompact K → K ⊆ V → (∫ z in K, gap (f z)) = 0) :
    ∀ z ∈ V, (f z).im = 0 := by
  intro z hz
  apply Complex.abs_re_eq_norm.mp
  refine le_antisymm (Complex.abs_re_le_norm _) (le_trans ?_ (le_abs_self _))
  by_contra! bad
  have pos : 0 < gap (f z) := sub_pos.mpr bad
  have near : ∀ᶠ w in 𝓝 z, w ∈ V ∧ gap (f z)/2 < gap (f w) :=
    (op.eventually_mem hz).and (((gap_cont.comp_continuousOn cg).continuousAt
      (op.mem_nhds hz)).tendsto.eventually_const_lt (half_lt_self pos))
  obtain ⟨r,rp,b⟩ := nhds_basis_closedBall.mem_iff.mp near
  have hc := isCompact_closedBall z r
  have sub : closedBall z r ⊆ V := fun _ h ↦ (b h).1
  have area : 0 < volume.real (closedBall z r) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume z rp).ne' hc.measure_lt_top.ne
  apply (mul_pos area (half_pos pos)).not_ge
  rw [← smul_eq_mul,← setIntegral_const,← zero _ hc sub]
  exact setIntegral_mono_on (integrableOn_const hc.measure_lt_top.ne)
    ((gap_cont.comp_continuousOn (cg.mono sub)).integrableOn_compact hc)
    hc.measurableSet (fun _ hw ↦ (b hw).2.le)

include mu an t peak van ag lim in
/-- If the multiplier excess is negligible on the chosen scale, any
analytic limit of the rescaled relative pullbacks is constant on the
regular set. -/
public theorem real_limit :
    ∃ c : ℂ, ∀ z ∈ {z : ℂ | z ∉ E A U ∧ q z ≠ 0}, g z = c := by
  have op := regular_open an
  have im := im_zero op ag.continuousOn (gap_zero mu an t van ag lim)
  exact ag.eq_const_of_im_eq_const im op
    ⟨(regular_dense an peak).nonempty,regular_connected an peak⟩

end
end MandelbrotArea.Periods.Stationary.Focus
