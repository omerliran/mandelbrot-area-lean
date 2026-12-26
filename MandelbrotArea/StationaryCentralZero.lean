module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Analytic

/-!
# Vanishing of a displacement with zero slope

The finite order of the analytic coefficient controls its logarithmic
derivative at the marked point. This forces the proportionality constant
to vanish. The square of the analytic slope times the coefficient then
has zero derivative and vanishes at the center.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

variable {H w : ℂ → ℂ}

private lemma residue_limit (ah : AnalyticAt ℂ H 0)
    (hn : ¬ H =ᶠ[𝓝 (0:ℂ)] fun _ ↦ 0) :
    ∃ k : ℂ, Tendsto (fun x ↦ x * logDeriv H x) (𝓝[≠] (0:ℂ)) (𝓝 k) := by
  obtain ⟨j,u,a,r,e⟩ := ah.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  simp only [sub_zero,smul_eq_mul] at e
  have same : H =ᶠ[𝓝 (0:ℂ)] fun x ↦ x^j * u x := e
  have uc : ContinuousAt (logDeriv u) 0 := a.deriv.continuousAt.div a.continuousAt r
  have t : Tendsto (fun x ↦ (j:ℂ) + x * logDeriv u x) (𝓝[≠] (0:ℂ)) (𝓝 (j:ℂ)) := by
    simpa only [zero_mul,add_zero,id_eq] using
      ((tendsto_const_nhds (x := (j:ℂ))).add (tendsto_id.mul uc.tendsto)).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  refine ⟨j,t.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,(logDeriv_congr_nhds same).filter_mono
    nhdsWithin_le_nhds,(a.continuousAt.eventually_ne r).filter_mono nhdsWithin_le_nhds,
    a.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hx l ne an
  have nz : x ≠ 0 := hx
  rw [l,logDeriv_fun_mul (f := fun y ↦ y^j) x (pow_ne_zero j nz) ne
    (hasDerivAt_pow j x).differentiableAt an.differentiableAt,logDeriv_pow,mul_add,
    mul_div_cancel₀ _ nz]

/-- A displacement vanishing to second order at zero cannot scale a
nonzero differential germ of pole order at most two. -/
public theorem central_zero {c : ℂ} (ah : AnalyticAt ℂ H 0) (aw : AnalyticAt ℂ w 0)
    (hn : ¬ H =ᶠ[𝓝 (0:ℂ)] fun _ ↦ 0) (z : w 0 = 0) (d : deriv w 0 = 0)
    (eq : ∀ᶠ x in 𝓝[≠] (0:ℂ),
      2*deriv w x*H x + w x * deriv H x - 2*(w x / x)*H x = c*H x) :
    c = 0 ∧ w =ᶠ[𝓝 (0:ℂ)] fun _ ↦ 0 := by
  let D := dslope w 0
  have ad : AnalyticAt ℂ D 0 := aw.dslope
  have dz : D 0 = 0 := (dslope_same w 0).trans d
  have dx (x : ℂ) : x * D x = w x := by
    simpa only [sub_zero,z,smul_eq_mul] using sub_smul_dslope w 0 x
  have nz := ah.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
  have zero : c = 0 := by
    obtain ⟨k,res⟩ := residue_limit ah hn
    have near : ∀ᶠ x in 𝓝[≠] (0:ℂ),
        2*deriv w x + D x * (x * logDeriv H x) - 2*D x = c := by
      filter_upwards [eq,nz,self_mem_nhdsWithin] with x e h hx
      have ne : x ≠ 0 := hx
      rw [← dx x,mul_div_cancel_left₀ _ ne] at e
      apply mul_right_cancel₀ h
      rw [← e,logDeriv_apply]
      field_simp
    have td := ad.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    have tw := aw.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    have lim := (((tw.const_mul 2).add (td.mul res)).sub (td.const_mul 2)).congr' near
    simpa only [dz,d,mul_zero,zero_mul,add_zero,sub_zero] using
      (tendsto_nhds_unique lim tendsto_const_nhds).symm
  let G := fun x ↦ D x ^ 2 * H x
  have gd : ∀ᶠ x in 𝓝 (0:ℂ), HasDerivAt G 0 x := by
    filter_upwards [ad.eventually_analyticAt,ah.eventually_analyticAt,
      eventually_nhdsWithin_iff.mp eq] with x u v he
    have DD := u.differentiableAt.hasDerivAt
    refine ((DD.pow 2).fun_mul v.differentiableAt.hasDerivAt).congr_deriv ?_
    rcases eq_or_ne x 0 with rfl|ne
    · simp [dz]
    have dw : deriv w x = D x + x * deriv D x := by
      have form : w = fun y ↦ y * D y := (funext dx).symm
      rw [form,((hasDerivAt_id' x).fun_mul DD).deriv,one_mul]
    have e := he ne
    rw [dw,← dx x,mul_div_cancel_left₀ _ ne,zero,zero_mul] at e
    apply mul_left_cancel₀ ne
    norm_num only [Pi.pow_apply]
    linear_combination D x * e
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp gd
  have local_zero (x) (hx : x ∈ ball (0:ℂ) r) : G x = 0 := by
    have l := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) r).isPreconnected
      (fun y hy ↦ (sub hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (sub hy).deriv) hx (mem_ball_self rp)
    exact l.trans (by simp [G,dz])
  refine ⟨zero,aw.frequently_zero_iff_eventually_zero.mp (Eventually.frequently ?_)⟩
  filter_upwards [nz,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 rp)] with x h hx
  have t : D x ^ 2 = 0 := (mul_eq_zero.mp (local_zero x hx)).resolve_right h
  rw [← dx x,sq_eq_zero_iff.mp t,mul_zero]

end MandelbrotArea.Periods.Stationary
