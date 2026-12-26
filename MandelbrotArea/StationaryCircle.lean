module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import MandelbrotArea.DiskPropagation
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Filling a disk from a closed inverse along its circle

For an entire map, the moments of a continuous lift through regular points
vanish by taking a primitive before lifting. The Cauchy transform therefore
vanishes on the exterior. The reciprocal of the divided difference gives a
regular kernel across one boundary point. Analytic continuation there
identifies the interior Cauchy transform with the prescribed inverse germ.
-/

open Set Filter Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {R : ℝ} {ζ : ℂ} {J α h : ℂ → ℂ}

/-- An entire test function times the chosen inverse has zero circle integral.
A primitive upstairs restricts along the lift to a primitive on the circle. -/
public theorem lift_moment (p : 0 < R) (d : Differentiable ℂ J)
    (a : ContinuousOn α (sphere 0 R)) (b : ∀ w ∈ sphere 0 R, J (α w) = w)
    (c : ∀ w ∈ sphere 0 R, deriv J (α w) ≠ 0)
    {f : ℂ → ℂ} (e : Differentiable ℂ f) :
    (∮ w in C(0, R), f w * α w) = 0 := by
  have j : Differentiable ℂ (fun v ↦ f (J v) * v * deriv J v) :=
    ((e.comp d).mul differentiable_id).mul d.deriv
  obtain ⟨P,u⟩ := j.isExactOn_univ
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := P ∘ α) p.le ?_
  intro w m
  have t := (d.analyticAt (α w)).hasStrictDerivAt
  have i := t.to_localInverse (c w m)
  have g := t.eventually_left_inverse (c w m)
  rw [b w m] at i
  have q : HasDerivWithinAt α (deriv J (α w))⁻¹ (sphere 0 R) w := by
    refine i.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [(a w m).eventually g, self_mem_nhdsWithin] with z v hz
      rw [b z hz] at v
      exact v.symm
    · have v := g.self_of_nhds
      rw [b w m] at v
      exact v.symm
  have k := (u (α w) (mem_univ _)).comp_hasDerivWithinAt w q
  simpa only [b w m,mul_inv_cancel_right₀ (c w m)] using k

private lemma kernel_cont (a : ContinuousOn α (sphere 0 R)) (n : ζ ∉ sphere 0 R) :
    ContinuousOn (fun w ↦ (w-ζ)⁻¹ * α w) (sphere (0:ℂ) R) :=
  ((continuousOn_id.sub continuousOn_const).inv₀
    (fun _ m ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem m n))).fun_mul a

/-- All exterior Cauchy integrals vanish. Add the divided difference
of the entire power (w/ζ)^n at ζ to leave an exponentially small remainder. -/
public theorem lift_exterior (p : 0 < R) (d : Differentiable ℂ J)
    (a : ContinuousOn α (sphere 0 R)) (b : ∀ w ∈ sphere 0 R, J (α w) = w)
    (c : ∀ w ∈ sphere 0 R, deriv J (α w) ≠ 0) (v : R < ‖ζ‖) :
    (∮ w in C(0, R), (w-ζ)⁻¹ * α w) = 0 := by
  have t := p.trans v
  have z := norm_pos_iff.mp t
  have k := kernel_cont a (ζ:=ζ) (by simpa using v.ne')
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:ℂ) R).exists_bound_of_continuousOn k
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p.le t.le)
    ((div_lt_one t).mpr v)
  have y := (l.mul_const B).const_mul (2 * Real.pi * R)
  rw [zero_mul,mul_zero] at y
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto y (Eventually.of_forall fun n ↦ ?_)
  let f := fun w : ℂ ↦ (w/ζ)^n
  have e : Differentiable ℂ (dslope f ζ) := fun x ↦
    ((show AnalyticAt ℂ f x from (analyticAt_id.div analyticAt_const z).pow n).dslope).differentiableAt
  have h := lift_moment p d a b c e
  have add := circleIntegral.integral_add
    ((e.continuous.continuousOn.fun_mul a).circleIntegrable p.le) (k.circleIntegrable p.le)
  rw [h,zero_add] at add
  rw [← add]
  refine circleIntegral.norm_integral_le_of_norm_le_const p.le ?_
  intro w m
  have hne : w ≠ ζ := ne_of_mem_of_not_mem m (by simpa using v.ne')
  have r : dslope f ζ w * α w + (w-ζ)⁻¹ * α w = f w * ((w-ζ)⁻¹ * α w) := by
    rw [dslope_of_ne _ hne,slope_def_field,show f ζ = 1 by simp [f,z], div_eq_mul_inv]
    ring
  rw [r,norm_mul]
  have s : ‖f w‖ = (R / ‖ζ‖)^n := by
    simp only [f,norm_pow,norm_div,(mem_sphere_zero_iff_norm.mp m)]
  rw [s]
  exact mul_le_mul_of_nonneg_left (hB _ m) (by positivity)

/-- Uniform control of a bounded family in the interior, including families
of divided differences. -/
private lemma family_limit {K : ℂ → ℂ → ℂ} {x : ℂ} {r B : ℝ} (p : 0 < r)
    (d : ∀ w ∈ sphere 0 R, AnalyticOnNhd ℂ (K w) (ball x r))
    (b : ∀ w ∈ sphere 0 R, ∀ y ∈ ball x r, ‖K w y‖ ≤ B) :
    TendstoUniformlyOn (fun y w ↦ K w y) (fun w ↦ K w x) (𝓝 x) (sphere 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  have u : Tendsto (fun y ↦ dist y x * (2*B/r)) (𝓝 x) (𝓝 0) := by
    simpa using ((continuous_id.dist (continuous_const (y:=x))).tendsto x).mul_const (2*B/r)
  filter_upwards [ball_mem_nhds x p,u.eventually (gt_mem_nhds e)] with y hy l w m
  rw [dist_comm,dist_eq_norm,← sub_smul_dslope,norm_smul,← dist_eq_norm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (CenterCount.slope_bound (d w m) p (b w m) hy) dist_nonneg) l

/-- Holomorphy under a fixed contour integral. Uniform control of the
difference quotients avoids any regularity hypothesis on their derivatives. -/
private lemma analytic_family {K : ℂ → ℂ → ℂ} {x : ℂ} {r B : ℝ} (p : 0 < R) (s : 0 < r)
    (a : ∀ z ∈ ball x r, ContinuousOn (fun w ↦ K w z) (sphere 0 R))
    (d : ∀ w ∈ sphere 0 R, AnalyticOnNhd ℂ (K w) (ball x r))
    (b : ∀ w ∈ sphere 0 R, ∀ y ∈ ball x r, ‖K w y‖ ≤ B) :
    AnalyticAt ℂ (fun z ↦ ∮ w in C(0, R), K w z) x := by
  suffices u : DifferentiableOn ℂ (fun z ↦ ∮ w in C(0, R), K w z) (ball x r) from
    u.analyticOnNhd isOpen_ball _ (mem_ball_self s)
  intro z hz
  obtain ⟨ρ,v,i⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  have m := family_limit (R:=R) (K:=fun w ↦ dslope (K w) z) (B:=2*B/ρ) v
    (fun w hw y hy ↦ (d w hw y (i hy)).dslope)
    (fun w hw _ hy ↦ CenterCount.slope_bound ((d w hw).mono i)
      v (fun t ht ↦ b w hw _ (i ht)) hy)
  have t : ∀ᶠ y in 𝓝[≠] z, ContinuousOn (fun w ↦ dslope (K w) z y) (sphere 0 R) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z v)] with y e hy
    simp only [dslope_of_ne _ (show y ≠ z from e),slope_def_field]
    exact ((a y (i hy)).sub (a z hz)).div_const _
  have m' : TendstoUniformlyOn (fun y w ↦ dslope (K w) z y)
      (fun w ↦ dslope (K w) z z) (𝓝[≠] z) (sphere 0 R) :=
    fun u hu ↦ (m u hu).filter_mono nhdsWithin_le_nhds
  have l := m'.tendsto_circleIntegral_of_continuousOn p.le t
  have q : HasDerivAt (fun y ↦ ∮ w in C(0, R), K w y)
      (∮ w in C(0, R), dslope (K w) z z) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z v)] with y e hy
    simp only [dslope_of_ne _ (show y ≠ z from e), slope_def_field,
      div_eq_inv_mul,circleIntegral.integral_const_mul,
      circleIntegral.integral_sub ((a y (i hy)).circleIntegrable p.le)
        ((a z hz).circleIntegrable p.le)]
  exact q.differentiableAt.differentiableWithinAt

private lemma swap_slope (J : ℂ → ℂ) (u v : ℂ) : dslope J u v = dslope J v u := by
  rcases eq_or_ne v u with rfl | e
  · rfl
  rw [dslope_of_ne _ e,dslope_of_ne _ e.symm,slope_comm]

/-- The singular kernel has an analytic replacement near the chosen lift.
At the base value every secant is nonzero. Use compactness there, then
uniform variation of the family of secants on a disk. -/
private lemma analytic_secant (p : 0 < R) (d : Differentiable ℂ J)
    (a : ContinuousOn α (sphere 0 R)) (b : ∀ w ∈ sphere 0 R, J (α w) = w)
    (m : ζ ∈ sphere 0 R) (n : deriv J (α ζ) ≠ 0) :
    AnalyticAt ℂ (fun v ↦ ∮ w in C(0, R), (dslope J (α w) v)⁻¹) (α ζ) := by
  let K := fun w ↦ dslope J (α w)
  have ct (v : ℂ) : ContinuousOn (fun w ↦ K w v) (sphere 0 R) := by
    have u : Continuous (dslope J v) := continuous_iff_continuousAt.mpr
      fun x ↦ (d.analyticAt x).dslope.continuousAt
    exact (u.comp_continuousOn a).congr fun w _ ↦ swap_slope J _ _
  have pos (w) (hw : w ∈ sphere 0 R) : 0 < ‖K w (α ζ)‖ := by
    rw [norm_pos_iff]
    rcases eq_or_ne w ζ with rfl | ne
    · simpa [K] using n
    intro e
    have l := sub_smul_dslope J (α w) (α ζ)
    change dslope J (α w) (α ζ) = 0 at e
    rw [e,smul_zero,b w hw,b ζ m] at l
    exact ne (sub_eq_zero.mp l.symm).symm
  obtain ⟨u,hu,q⟩ := (isCompact_sphere _ _).exists_isMinOn ⟨ζ,m⟩ (ct (α ζ)).norm
  have e := half_pos (pos u hu)
  obtain ⟨A,t⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn a
  have A0 := (norm_nonneg _).trans (t ζ m)
  obtain ⟨B,s⟩ := (isCompact_closedBall (0:ℂ) (3*A+1)).exists_bound_of_continuousOn
    d.continuous.continuousOn
  have h (w) (hw : w ∈ sphere 0 R) (v) (hv : v ∈ ball (α ζ) 1) :
      ‖K w v‖ ≤ 2*B/(2*A+1) := by
    refine CenterCount.slope_bound (fun x _ ↦ d.analyticAt x) (by positivity) ?_ ?_
    · intro y hy
      apply s
      rw [mem_closedBall_zero_iff]
      have l := norm_sub_norm_le y (α w)
      rw [mem_ball,dist_eq_norm] at hy
      linarith only [l,hy,t w hw]
    · rw [mem_ball,dist_eq_norm]
      rw [mem_ball,dist_eq_norm] at hv
      linarith only [norm_sub_le v (α w),norm_sub_norm_le v (α ζ), t w hw,t ζ m,hv]
  have l := family_limit (K:=K) zero_lt_one (fun w _ x _ ↦ (d.analyticAt x).dslope) h
  obtain ⟨r,rp,g⟩ := eventually_nhds_iff_ball.mp ((Metric.tendstoUniformlyOn_iff.mp l) _ e)
  have lo (w) (hw : w ∈ sphere 0 R) (x) (hx : x ∈ ball (α ζ) r) :
      ‖K u (α ζ)‖/2 ≤ ‖K w x‖ := by
    have i := g x hx w hw
    rw [dist_eq_norm] at i
    have j : ‖K u (α ζ)‖ ≤ ‖K w (α ζ)‖ := q hw
    linarith only [i,j,norm_sub_norm_le (K w (α ζ)) (K w x)]
  have ne (w) (hw : w ∈ sphere 0 R) (x) (hx : x ∈ ball (α ζ) r) :
      K w x ≠ 0 := norm_pos_iff.mp (e.trans_le (lo w hw x hx))
  refine analytic_family (K:=fun w x ↦ (K w x)⁻¹) (B:=(‖K u (α ζ)‖/2)⁻¹) p rp
    (fun v hv ↦ (ct v).inv₀ (fun w hw ↦ ne w hw v hv))
    (fun w hw x hx ↦ (d.analyticAt x).dslope.fun_inv (ne w hw x hx)) ?_
  intro w hw x hx
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le e (lo w hw x hx)

private lemma secant_integral (p : 0 < R)
    (a : ContinuousOn α (sphere 0 R)) (b : ∀ w ∈ sphere 0 R, J (α w) = w)
    {x z : ℂ} (v : J x = z) (u : z ∉ sphere 0 R) :
    (∮ w in C(0, R), (dslope J (α w) x)⁻¹) =
      (∮ w in C(0, R), (w-z)⁻¹ * α w) - (∮ w in C(0, R), (w-z)⁻¹) * x := by
  have i := (kernel_cont a u).circleIntegrable p.le
  have j : CircleIntegrable (fun w ↦ (w-z)⁻¹ • x) 0 R :=
    (kernel_cont (α:=fun _ ↦ x) continuousOn_const u).circleIntegrable p.le
  rw [← smul_eq_mul,← circleIntegral.integral_smul_const,
    ← circleIntegral.integral_sub i j]
  refine circleIntegral.integral_congr p.le ?_
  intro w m
  have ne : α w ≠ x := by
    intro e
    have r := b w m
    rw [e,v] at r
    exact u (r.symm ▸ m)
  dsimp only
  rw [swap_slope,dslope_of_ne _ ne,slope_def_field,b w m,v,inv_div,smul_eq_mul,
    div_eq_inv_mul,mul_sub]

private lemma exterior_unit (p : 0 < R) (v : R < ‖ζ‖) :
    (∮ w in C(0, R), (w-ζ)⁻¹) = 0 := by
  refine DiffContOnCl.circleIntegral_eq_zero p.le (DifferentiableOn.diffContOnCl ?_)
  rw [closure_ball _ p.ne']
  exact (differentiableOn_id.sub (differentiableOn_const ζ)).inv fun w hw ↦
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hw (by simpa using v.not_ge))

/-- The Cauchy integral of the closed lift agrees on the inner side of
the boundary with any local inverse taking the prescribed value. -/
private lemma lift_agree (p : 0 < R) (d : Differentiable ℂ J)
    (a : ContinuousOn α (sphere 0 R)) (b : ∀ w ∈ sphere 0 R, J (α w) = w)
    (c : ∀ w ∈ sphere 0 R, deriv J (α w) ≠ 0)
    (m : ζ ∈ sphere 0 R) (g : AnalyticAt ℂ h ζ) (e : h ζ = α ζ)
    (v : ∀ᶠ z in 𝓝 ζ, J (h z) = z) :
    (fun z ↦ (2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0, R), (w-z)⁻¹ • α w)
      =ᶠ[𝓝[ball 0 R] ζ] h := by
  have t := analytic_secant p d a b m (c _ m)
  rw [← e] at t
  have o : ∃ᶠ z in 𝓝[≠] ζ, z ∈ (closedBall 0 R)ᶜ := by
    rw [← mem_closure_ne_iff_frequently_within,
      sdiff_singleton_eq_self (show ζ ∉ (closedBall (0:ℂ) R)ᶜ from not_not.mpr
        (sphere_subset_closedBall m))]
    have u : ζ ∈ frontier (closedBall 0 R) := by rwa [frontier_closedBall _ p.ne']
    rw [frontier_eq_closure_inter_closure] at u
    exact u.2
  have l := (t.fun_comp g).frequently_zero_iff_eventually_zero.mp
    (by
      refine (o.and_eventually (v.filter_mono nhdsWithin_le_nhds)).mono ?_
      intro z hz
      have q : R < ‖z‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hz.1)
      rw [secant_integral p a b hz.2 (by simpa using q.ne'),
        lift_exterior p d a b c q,exterior_unit p q,zero_mul,sub_zero])
  rw [EventuallyEq,eventually_nhdsWithin_iff]
  filter_upwards [l,v] with z y hz j
  have q := mem_ball_zero_iff.mp j
  rw [secant_integral p a b hz (by simpa using q.ne),
    circleIntegral.integral_sub_inv_of_mem_ball j] at y
  simp only [smul_eq_mul,sub_eq_zero.mp y,inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

/-- A continuous lift of one circle through regular points of an entire map
extends to an inverse on the disk. The inverse agrees with a specified local
branch from the inner side of the circle. -/
public theorem circle_inverse (p : 0 < R) (d : Differentiable ℂ J)
    (a : ContinuousOn α (sphere 0 R)) (b : ∀ w ∈ sphere 0 R, J (α w) = w)
    (c : ∀ w ∈ sphere 0 R, deriv J (α w) ≠ 0)
    (m : ζ ∈ sphere 0 R) (g : AnalyticAt ℂ h ζ) (e : h ζ = α ζ)
    (v : ∀ᶠ z in 𝓝 ζ, J (h z) = z) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 R) ∧ LeftInvOn J G (ball 0 R) ∧
      G =ᶠ[𝓝[ball 0 R] ζ] h := by
  let G := fun z ↦ (2 * π * Complex.I : ℂ)⁻¹ • ∮ w in C(0, R), (w-z)⁻¹ • α w
  have k : AnalyticOnNhd ℂ G (ball 0 R) := by
    let r : NNReal := ⟨R,p.le⟩
    have l := hasFPowerSeriesOn_cauchy_integral (R:=r) (a.circleIntegrable p.le) p
    intro z hz
    exact l.analyticAt_of_mem (by rwa [Metric.eball_coe])
  have u : G =ᶠ[𝓝[ball 0 R] ζ] h := lift_agree p d a b c m g e v
  refine ⟨G,k,?_,u⟩
  have i : ∀ᶠ z in 𝓝 ζ, z ∈ ball 0 R → J (G z) = z := by
    filter_upwards [eventually_nhdsWithin_iff.mp u,v] with z l hz j
    rw [l j,hz]
  have y : ζ ∈ closure (ball 0 R) := by
    rw [closure_ball _ p.ne']
    exact sphere_subset_closedBall m
  obtain ⟨z,hz,l⟩ := ((mem_closure_iff_frequently.mp y).and_eventually i.eventually_nhds).exists
  have r : J ∘ G =ᶠ[𝓝 z] id := by
    filter_upwards [l,isOpen_ball.mem_nhds hz] with w t s
    exact t s
  have f : AnalyticOnNhd ℂ (J ∘ G) (ball 0 R) := fun w hw ↦
    (d.analyticAt _).comp (k w hw)
  exact fun _ hw ↦ f.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_id)
    (convex_ball _ _).isPreconnected hz r hw

end
end MandelbrotArea.Periods.Stationary
