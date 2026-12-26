module

public import MandelbrotArea.SimpleArcDefs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Comparing logarithms along two arcs in a common local chart

Correct each logarithm by the principal logarithm of a secant of the
chart. At a positive time the difference extends continuously through
the landing point. Uniqueness of lifts transports its value to time zero.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Fan
noncomputable section

/-- The logarithm of the difference in the linearizing coordinate. -/
@[expose] public def chartLog (χ : ℂ → ℂ) (a : ℂ) (B : ℝ × ℂ → ℂ) (z : ℂ) :=
  B (0,z) + Complex.log ((χ a - χ z) / (a - z))

private def adjusted (χ : ℂ → ℂ) (p : ℂ × ℂ) :=
  p.1 + Complex.log ((χ (Complex.exp p.1 + p.2) - χ p.2) / Complex.exp p.1)

private lemma local_adjustment {a : ℂ} {χ : ℂ → ℂ}
    (an : AnalyticAt ℂ χ a) (der : deriv χ a = 1) :
    ∃ U ∈ 𝓝 a, ∀ u ∈ U, ∀ z ∈ U, ∀ w : ℂ, Complex.exp w = u - z →
      ContinuousAt (adjusted χ) (w,z) ∧ Complex.exp (adjusted χ (w,z)) = χ u - χ z := by
  have d : HasStrictDerivAt χ 1 a := der ▸ an.hasStrictDerivAt
  have t := hasDerivAtFilter_iff_tendsto.mp d
  obtain ⟨V,hv,W,hw,h⟩ := mem_nhds_prod_iff.mp (t.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨V ∩ W ∩ {y | AnalyticAt ℂ χ y},inter_mem (inter_mem hv hw)
    an.eventually_analyticAt,?_⟩
  intro u hu z hz w e
  have nz : u - z ≠ 0 := e ▸ Complex.exp_ne_zero w
  have b : ‖u-z‖⁻¹ * ‖χ u - χ z - (u-z) • (1:ℂ)‖ < 1 :=
    h (a:=(u,z)) ⟨hu.1.1,hz.1.2⟩
  have sl : (χ u - χ z) / (u-z) ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm,div_sub_one nz,norm_div,div_eq_mul_inv,mul_comm]
    simpa only [smul_eq_mul,mul_one] using b
  have v : Complex.exp w + z = u := by rw [e,sub_add_cancel]
  constructor
  · have ex : ContinuousAt (fun p : ℂ × ℂ ↦ Complex.exp p.1) (w,z) :=
      Complex.continuous_exp.continuousAt.comp continuousAt_fst
    have i : ContinuousAt (fun p : ℂ × ℂ ↦ χ (Complex.exp p.1 + p.2)) (w,z) :=
      hu.2.continuousAt.comp_of_eq (ex.add continuousAt_snd) v
    have j : ContinuousAt (fun p : ℂ × ℂ ↦ χ p.2) (w,z) :=
      hz.2.continuousAt.comp continuousAt_snd
    apply continuousAt_fst.add
    apply ((i.sub j).div ex (Complex.exp_ne_zero w)).clog
    change (χ (Complex.exp w + z) - χ z) / Complex.exp w ∈ Complex.slitPlane
    rwa [v,e]
  · simp only [adjusted,Complex.exp_add,e,sub_add_cancel,
      Complex.exp_log (Complex.slitPlane_ne_zero sl)]
    exact mul_div_cancel₀ _ nz

private lemma at_landing {χ : ℂ → ℂ} {H : Set ℂ} {a z : ℂ}
    {γ : ℝ → ℂ} {B : ℝ × ℂ → ℂ} (b : ArcLog H a γ B) (o : γ 0 = a)
    (hz : z ∈ H) (ne : z ≠ a) :
    adjusted χ (B (0,z),z) = chartLog χ a B z := by
  have e := b.eq (0,z) ⟨⟨le_rfl,zero_le_one⟩,hz,.inr ne⟩
  simp only [adjusted,chartLog,e,o,sub_add_cancel]

/-- The two logarithms differ by one fixed logarithm of the multiplier
near the landing point, even if the punctured body is disconnected. -/
public theorem compare {H : Set ℂ} {a l : ℂ} {g χ : ℂ → ℂ}
    {γ η : ℝ → ℂ} {B C : ℝ × ℂ → ℂ} {D : ℝ}
    (ha : a ∈ H) (cg : ContinuousAt g a) (ga : g a = a)
    (an : AnalyticAt ℂ χ a) (der : deriv χ a = 1)
    (conj : ∀ᶠ z in 𝓝 a, χ (g z) = l * χ z)
    (p : 0 < D) (ct : ContinuousOn γ (Icc 0 1)) (o : γ 0 = a)
    (step : ∀ᶠ t in 𝓝[≥] (0 : ℝ), g (γ t) = η (D*t))
    (b : ArcLog H a γ B) (c : ArcLog H a η C) :
    ∃ L : ℂ, Complex.exp L = l ∧ ∀ᶠ z in 𝓝 a, z ∈ H → z ≠ a →
      g z ∈ H → g z ≠ a → chartLog χ a C (g z) = chartLog χ a B z + L := by
  obtain ⟨U,hu,localAdj⟩ := local_adjustment an der
  let S := {z | z ∈ U ∧ g z ∈ U ∧ χ (g z) = l * χ z}
  have s : S ∈ 𝓝 a := by
    have tg : Tendsto g (𝓝 a) (𝓝 a) := by simpa only [ga] using cg.tendsto
    exact inter_mem hu (inter_mem (tg hu) conj)
  have ray : Tendsto γ (𝓝[≥] 0) (𝓝 a) := by
    have h := (ct 0 ⟨le_rfl,zero_le_one⟩).tendsto
    rwa [nhdsWithin_Icc_eq_nhdsGE zero_lt_one,o] at h
  have tD : Tendsto (fun t ↦ D*t) (𝓝[≥] 0) (𝓝 (0:ℝ)) := by
    have h : ContinuousAt (fun t : ℝ ↦ D*t) 0 := continuousAt_const.mul (continuousAt_id' _)
    simpa only [mul_zero] using (h.continuousWithinAt (s:=Ici 0)).tendsto
  have joint : ∀ᶠ t in 𝓝[≥] (0:ℝ), t ∈ Icc 0 1 ∧ D*t ∈ Icc 0 1 ∧
      γ t ∈ S ∧ g (γ t) = η (D*t) := by
    filter_upwards [Icc_mem_nhdsGE zero_lt_one,tD.eventually (gt_mem_nhds zero_lt_one),
      ray s,step] with t ht hdt hs he
    exact ⟨ht,⟨mul_nonneg p.le ht.1,hdt.le⟩,hs,he⟩
  obtain ⟨r,rp,win⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp joint
  let Z := {z | z ∈ H ∧ g z ∈ H ∧ z ∈ S}
  have za : a ∈ Z := ⟨ha,by rwa [ga],mem_of_mem_nhds s⟩
  let M := fun (t : ℝ) (z : ℂ) ↦
    adjusted χ (C (D*t,g z),g z) - adjusted χ (B (t,z),z)
  have good (t : ℝ) (ht : t ∈ Icc 0 r) (z : ℂ) (hz : z ∈ Z)
      (hb : (t,z) ∈ arcSet H a) (hc : (D*t,g z) ∈ arcSet H a) :
      ContinuousAt (adjusted χ) (B (t,z),z) ∧
      ContinuousAt (adjusted χ) (C (D*t,g z),g z) ∧ Complex.exp (M t z) = l := by
    obtain ⟨_,_,hγ,hη⟩ := win ht
    obtain ⟨db,eb⟩ := localAdj _ hγ.1 _ hz.2.2.1 _ (b.eq _ hb)
    have e : Complex.exp (C (D*t,g z)) = g (γ t) - g z := by
      rw [c.eq _ hc,hη]
    obtain ⟨dc,ec⟩ := localAdj _ hγ.2.1 _ hz.2.2.2.1 _ e
    have nz : χ (γ t) - χ z ≠ 0 := eb ▸ Complex.exp_ne_zero _
    refine ⟨db,dc,?_⟩
    unfold M
    rw [Complex.exp_sub,ec,eb,hγ.2.2,hz.2.2.2.2,← mul_sub,mul_div_cancel_right₀ _ nz]
  have hr : r ∈ Icc 0 r := right_mem_Icc.mpr rp.le
  have br : MapsTo (fun z ↦ (r,z)) Z (arcSet H a) :=
    fun _ hz ↦ ⟨(win hr).1,hz.1,.inl rp.ne'⟩
  have cr : MapsTo (fun z ↦ (D*r,g z)) Z (arcSet H a) :=
    fun _ hz ↦ ⟨(win hr).2.1,hz.2.1,.inl (mul_pos p rp).ne'⟩
  obtain ⟨db,dc,ea⟩ := good r hr a za (br za) (cr za)
  have near : ContinuousWithinAt (M r) Z a := by
    have vb := (b.cont _ (br za)).comp (f:=fun z ↦ (r,z)) (x:=a)
      (continuousWithinAt_const.prodMk continuousWithinAt_id) br
    have vc := (c.cont _ (cr za)).comp (f:=fun z ↦ (D*r,g z)) (x:=a)
      (continuousWithinAt_const.prodMk cg.continuousWithinAt) cr
    exact (dc.comp_continuousWithinAt_of_eq (vc.prodMk cg.continuousWithinAt) rfl).sub
      (db.comp_continuousWithinAt_of_eq (vb.prodMk continuousWithinAt_id) rfl)
  obtain ⟨V,op,mem,inj⟩ := Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (M r a)
  refine ⟨M r a,ea,?_⟩
  filter_upwards [s,eventually_nhdsWithin_iff.mp
    (near.eventually (op.eventually_mem mem))] with z hs hv
  intro h n h' n'
  have hz : z ∈ Z := ⟨h,h',hs⟩
  have bt : MapsTo (fun t ↦ (t,z)) (Icc (0:ℝ) r) (arcSet H a) :=
    fun _ ht ↦ ⟨(win ht).1,h,.inr n⟩
  have ct' : MapsTo (fun t ↦ (D*t,g z)) (Icc (0:ℝ) r) (arcSet H a) :=
    fun _ ht ↦ ⟨(win ht).2.1,h',.inr n'⟩
  have valid (t) (ht : t ∈ Icc 0 r) := good t ht z hz (bt ht) (ct' ht)
  have eq : M r z = M r a := inj (hv hz) mem (Subtype.ext ((valid r hr).2.2.trans ea.symm))
  have co : ContinuousOn (fun t ↦ M t z) (Icc 0 r) := by
    have vb := b.cont.comp (continuousOn_id.prodMk continuousOn_const) bt
    have vc := c.cont.comp ((continuousOn_const.mul continuousOn_id).prodMk continuousOn_const) ct'
    intro t ht
    obtain ⟨u,v,_⟩ := valid t ht
    exact (v.comp_continuousWithinAt_of_eq ((vc t ht).prodMk continuousWithinAt_const) rfl).sub
      (u.comp_continuousWithinAt_of_eq ((vb t ht).prodMk continuousWithinAt_const) rfl)
  have h0 : (0:ℝ) ∈ Icc 0 r := left_mem_Icc.mpr rp.le
  have same : M 0 z = M r z := Complex.isCoveringMap_exp.constOn_of_comp
    isPreconnected_Icc co (fun t ht y hy ↦ Subtype.ext
      ((valid t ht).2.2.trans (valid y hy).2.2.symm)) h0 hr
  have eo : η 0 = a := by simpa only [o,ga,mul_zero] using (win h0).2.2.2.symm
  have t := same.trans eq
  unfold M at t
  rw [mul_zero,at_landing c eo h' n',at_landing b o h n] at t
  exact sub_eq_iff_eq_add'.mp t

end
end MandelbrotArea.Periods.Renorm.Coverage.Fan
