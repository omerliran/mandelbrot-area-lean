module

public import MandelbrotArea.StationaryBranch
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.LinearCombination

/-!
# First variation of a quadratic differential

Each divided difference is taken within a single member of the family.
Local convergence therefore needs no rate relative to the displacement.
The diagonal value of the divided difference handles fixed points.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

variable {ι : Type*} {l : Filter ι} {D : Set ℂ} {Q V F : ι → ℂ → ℂ}
  {q v : ℂ → ℂ} {τ : ι → ℂ} {x : ℂ}

/-- Local convergence of derivatives at a moving point, with both the
index and the argument allowed to vary independently. -/
private lemma local_deriv [l.NeBot] (op : IsOpen D)
    (conv : TendstoLocallyUniformlyOn Q q l D)
    (ana : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ i in l, AnalyticOnNhd ℂ (Q i) K)
    (hx : x ∈ D) :
    AnalyticAt ℂ q x ∧
      (∀ᶠ y in l ×ˢ 𝓝 x, DifferentiableAt ℂ (Q y.1) y.2) ∧
      Tendsto (fun y ↦ deriv (Q y.1) y.2) (l ×ˢ 𝓝 x) (𝓝 (deriv q x)) := by
  obtain ⟨r,p,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  have a := ana _ (isCompact_closedBall x r) sub
  have d := a.mono fun _ h ↦ h.differentiableOn.mono ball_subset_closedBall
  have c := conv.mono (ball_subset_closedBall.trans sub)
  have atx := (c.differentiableOn d isOpen_ball).analyticOnNhd isOpen_ball x (mem_ball_self p)
  refine ⟨atx,?_,?_⟩
  · filter_upwards [a.prod_mk (show ∀ᶠ z in 𝓝 x, z ∈ closedBall x r from
      closedBall_mem_nhds _ p)] with y h
    exact (h.1 _ h.2).differentiableAt
  apply (atx.deriv.continuousAt.tendsto.comp tendsto_snd).congr_uniformity
  exact isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
    (c.deriv d isOpen_ball) x (mem_ball_self p)

/-- A bound for the derivative relative to a fixed complex number also
bounds every secant relative to that number. -/
private lemma secant_bound {a y : ℂ} {ε : ℝ} (conv : Convex ℝ D)
    (data : ∀ z ∈ D, DifferentiableAt ℂ q z ∧ dist (deriv q z) a < ε)
    (hx : x ∈ D) (hy : y ∈ D) : dist (dslope q x y) a ≤ ε := by
  by_cases same : y = x
  · rw [same, dslope_same]
    exact (data x hx).2.le
  let f := fun z ↦ q z - z*a
  have df (z) (hz : z ∈ D) : HasDerivAt f (deriv q z - a) z := by
    simpa only [one_mul] using
      (data z hz).1.hasDerivAt.fun_sub ((hasDerivAt_id' z).mul_const a)
  have bound (z) (hz : z ∈ D) : ‖deriv f z‖ ≤ ε := by
    rw [(df z hz).deriv, ← dist_eq_norm]
    exact (data z hz).2.le
  rw [dist_eq_norm, dslope_of_ne _ same, slope_def_field, div_sub' (sub_ne_zero.mpr same),
    norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr same)), sub_mul, sub_sub_sub_comm]
  exact conv.norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (df z hz).differentiableAt) bound hx hy

private lemma secant_limit {a : ℂ} {Y : ι × ℂ → ℂ}
    (diff : ∀ᶠ y in l ×ˢ 𝓝 x, DifferentiableAt ℂ (Q y.1) y.2)
    (lim : Tendsto (fun y ↦ deriv (Q y.1) y.2) (l ×ˢ 𝓝 x) (𝓝 a))
    (move : Tendsto Y (l ×ˢ 𝓝 x) (𝓝 x)) :
    Tendsto (fun y ↦ dslope (Q y.1) y.2 (Y y)) (l ×ˢ 𝓝 x) (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε ep ↦ ?_
  obtain ⟨_,hi,_,hu,near⟩ := eventually_prod_iff.mp
    (diff.and (Metric.tendsto_nhds.mp lim _ (half_pos ep)))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp hu
  have inside : ∀ᶠ z in 𝓝 x, z ∈ ball x r := ball_mem_nhds _ rp
  filter_upwards [hi.prod_mk inside, move.eventually inside] with y hy h
  refine (secant_bound (q := Q y.1) (convex_ball x r) ?_ hy.2 h).trans_lt (half_lt_self ep)
  exact fun _ hz ↦ near hy.1 (sub hz)

/-- Exact expansion before passing to the limit. -/
private lemma pull_difference {f : ℂ → ℂ} {s : ℂ} (ne : s ≠ 0)
    (dv : DifferentiableAt ℂ v x) (form : f =ᶠ[𝓝 x] fun z ↦ z + s*v z) :
    (pull q f x - q x) / s =
      (2*deriv v x + s*deriv v x^2) * q (f x) + v x * dslope q x (f x) := by
  have d := ((hasDerivAt_id' x).fun_add (dv.hasDerivAt.const_mul s)).congr_of_eventuallyEq form
  have shift : f x - x = s*v x := by rw [form.eq_of_nhds, add_sub_cancel_left]
  have change := sub_smul_dslope q x (f x)
  rw [smul_eq_mul, shift] at change
  rw [pull, d.deriv, div_eq_iff ne]
  linear_combination -change

/-- The first variation of the pullback under a small displacement.
Both approximating families need only be eventually analytic on each
compact subset of the open domain. -/
public theorem variation (op : IsOpen D)
    (qc : TendstoLocallyUniformlyOn Q q l D) (vc : TendstoLocallyUniformlyOn V v l D)
    (qa : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ i in l, AnalyticOnNhd ℂ (Q i) K)
    (va : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ i in l, AnalyticOnNhd ℂ (V i) K)
    (small : Tendsto τ l (𝓝 0)) (nz : ∀ᶠ i in l, τ i ≠ 0)
    (form : ∀ᶠ i in l, EqOn (F i) (fun z ↦ z + τ i * V i z) D) :
    TendstoLocallyUniformlyOn (fun i z ↦ (pull (Q i) (F i) z - Q i z) / τ i)
      (fun z ↦ 2 * deriv v z * q z + v z * deriv q z) l D := by
  rcases l.eq_or_neBot with rfl | nonempty
  · exact fun _ _ _ _ ↦ ⟨D, self_mem_nhdsWithin, eventually_bot⟩
  refine op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_
  intro x hx
  let L := l ×ˢ 𝓝 x
  have snd : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
  have fst : Tendsto Prod.fst L l := tendsto_fst
  obtain ⟨aq,dq,tq⟩ := local_deriv op qc qa hx
  obtain ⟨av,dv,tv⟩ := local_deriv op vc va hx
  have values : Tendsto (fun y ↦ V y.1 y.2) L (𝓝 (v x)) := by
    apply (av.continuousAt.tendsto.comp snd).congr_uniformity
    exact op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp vc x hx
  have time : Tendsto (fun y ↦ τ y.1) L (𝓝 0) := small.comp fst
  have same := (form.and nz).prod_mk (op.eventually_mem hx)
  have move : Tendsto (fun y ↦ F y.1 y.2) L (𝓝 x) := by
    have t := snd.add (time.mul values)
    rw [zero_mul, add_zero] at t
    exact t.congr' (same.mono fun _ h ↦ (h.1.1 h.2).symm)
  have next : Tendsto (fun y ↦ Q y.1 (F y.1 y.2)) L (𝓝 (q x)) := by
    apply (aq.continuousAt.tendsto.comp move).congr_uniformity
    exact (op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp qc x hx).comp
      (fst.prodMk move)
  have slope := secant_limit dq tq move
  have expansion := (((tv.const_mul 2).add (time.mul (tv.pow 2))).mul next).add
    (values.mul slope)
  rw [zero_mul, add_zero] at expansion
  have result : Tendsto (fun y ↦ (pull (Q y.1) (F y.1) y.2 - Q y.1 y.2) / τ y.1)
      L (𝓝 (2 * deriv v x * q x + v x * deriv q x)) := by
    refine expansion.congr' ?_
    filter_upwards [same, dv] with y h diff
    exact (pull_difference h.1.2 diff (h.1.1.eventuallyEq_of_mem (op.mem_nhds h.2))).symm
  have cont : ContinuousAt (fun z ↦ 2 * deriv v z * q z + v z * deriv q z) x :=
    ((continuousAt_const.mul av.deriv.continuousAt).mul aq.continuousAt).add
      (av.continuousAt.mul aq.deriv.continuousAt)
  exact ((cont.tendsto.comp snd).prodMk_nhds result).mono_right (nhds_le_uniformity _)

end MandelbrotArea.Periods.Stationary
