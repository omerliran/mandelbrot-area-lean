module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A moving pole in a fixed disk

Subtract the moving principal part on a fixed interior circle. Uniform
convergence there makes the regular terms uniformly Cauchy throughout
the smaller disk by the maximum modulus principle. Their limit is the
regular part at the limiting pole.
-/

open Set Filter Function Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

variable {ι : Type*} {l : Filter ι} {R : ℝ} {a b d : ℂ}
  {A B D : ι → ℂ} {Q : ι → ℂ → ℂ} {q : ℂ → ℂ}

private lemma regular_convergence (ta : Tendsto A l (𝓝 a)) (tb : Tendsto B l (𝓝 b))
    (td : Tendsto D l (𝓝 d))
    (t : TendstoLocallyUniformlyOn Q q l (ball a R \ {a})) :
    TendstoLocallyUniformlyOn
      (fun i z ↦ Q i z - B i / (z-A i) - D i / (z-A i)^2)
      (fun z ↦ q z - b / (z-a) - d / (z-a)^2) l (ball a R \ {a}) := by
  let V := ball a R \ {a}
  have u : TendstoUniformlyOn (fun _ : ι ↦ id) id l V :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ ep ↦
      Eventually.of_forall fun _ x _ ↦ by simpa only [dist_self] using ep
  have s : TendstoLocallyUniformlyOn (fun i z ↦ z-A i) (fun z ↦ z-a) l V :=
    u.tendstoLocallyUniformlyOn.fun_sub (ta.tendstoUniformlyOn_const V).tendstoLocallyUniformlyOn
  have c : ContinuousOn (fun z ↦ z-a) V := continuousOn_id.fun_sub continuousOn_const
  have ne (z) (m : z ∈ V) : z-a ≠ 0 := sub_ne_zero.mpr m.2
  have sq : TendstoLocallyUniformlyOn (fun i z ↦ (z-A i)^2) (fun z ↦ (z-a)^2) l V := by
    simpa only [pow_two] using s.fun_mul₀ s c c
  have j := (tb.tendstoUniformlyOn_const V).tendstoLocallyUniformlyOn.fun_div₀
    s continuousOn_const c ne
  have k := (td.tendstoUniformlyOn_const V).tendstoLocallyUniformlyOn.fun_div₀
    sq continuousOn_const (c.fun_pow 2) (fun z m ↦ pow_ne_zero _ (ne z m))
  exact (t.fun_sub j).fun_sub k

/-- Uniform convergence on one interior circle gives an analytic limit
throughout its disk, without a countability assumption on the filter. -/
private lemma circle_limit [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (rp : 0 < R) (an : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) (ball a R))
    (u : TendstoUniformlyOn F f l (sphere a (R/2))) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball a (R/2)) ∧
      TendstoUniformlyOn F g l (ball a (R/2)) := by
  have inside : closure (ball a (R/2)) ⊆ ball a R := by
    rw [closure_ball _ (half_pos rp).ne']
    exact closedBall_subset_ball (half_lt_self rp)
  have c : UniformCauchySeqOn F l (ball a (R/2)) := by
    intro v hv
    obtain ⟨ε,ep,sub⟩ := Metric.mem_uniformity_dist.mp hv
    filter_upwards [an.prod_mk an,
      u.uniformCauchySeqOn _ (Metric.dist_mem_uniformity (half_pos ep))] with ij pair near z hz
    have d := (((pair.1.mono inside).differentiableOn).diffContOnCl).sub
      (((pair.2.mono inside).differentiableOn).diffContOnCl)
    apply sub
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_of_forall_mem_frontier_norm_le
      isBounded_ball d ?_ (subset_closure hz)) (half_lt_self ep)
    intro w hw
    rw [frontier_ball _ (half_pos rp).ne'] at hw
    exact (dist_eq_norm _ _).symm.trans_le (le_of_lt (near w hw))
  let g := fun z ↦ l.limUnder fun i ↦ F i z
  have v : TendstoUniformlyOn F g l (ball a (R/2)) :=
    c.tendstoUniformlyOn_of_tendsto fun z hz ↦
      tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (c.cauchy_map hz))
  refine ⟨g,?_,v⟩
  have d := v.tendstoLocallyUniformlyOn.differentiableOn
    (an.mono fun i h ↦ (h.mono (subset_closure.trans inside)).differentiableOn) isOpen_ball
  exact d.analyticOnNhd isOpen_ball


/-- The two principal coefficients of a moving pole pass to the locally
uniform limit on the punctured disk. -/
public theorem moving_pole [l.NeBot] (rp : 0 < R) (ta : Tendsto A l (𝓝 a))
    (tb : Tendsto B l (𝓝 b)) (td : Tendsto D l (𝓝 d))
    (t : TendstoLocallyUniformlyOn Q q l (ball a R \ {a}))
    (h : ∀ᶠ i in l, ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball a R) ∧
      ∀ z ∈ ball a R, z ≠ A i → Q i z = f z + D i / (z-A i)^2 + B i / (z-A i)) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball a (R/2)) ∧
      ∀ z ∈ ball a (R/2), z ≠ a → q z = f z + d / (z-a)^2 + b / (z-a) := by
  let P := fun i (f : ℂ → ℂ) ↦ AnalyticOnNhd ℂ f (ball a R) ∧
      ∀ z ∈ ball a R, z ≠ A i → Q i z = f z + D i / (z-A i)^2 + B i / (z-A i)
  let F := fun i ↦ Classical.epsilon (P i)
  have ok : ∀ᶠ i in l, P i (F i) := h.mono fun _ u ↦ Classical.epsilon_spec u
  have reg (i) (hi : P i (F i)) (z) (m : z ∈ ball a R) (ne : z ≠ A i) :
      Q i z - B i / (z-A i) - D i / (z-A i)^2 = F i z := by
    rw [hi.2 z m ne, add_sub_cancel_right, add_sub_cancel_right]
  have tr := regular_convergence ta tb td t
  have sub : sphere a (R/2) ⊆ ball a R \ {a} := by
    intro z hz
    refine ⟨closedBall_subset_ball (half_lt_self rp) (sphere_subset_closedBall hz), ?_⟩
    exact dist_pos.mp ((half_pos rp).trans_eq (mem_sphere.mp hz).symm)
  have cv : TendstoUniformlyOn F (fun z ↦ q z - b / (z-a) - d / (z-a)^2)
      l (sphere a (R/2)) := by
    refine ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere _ _)).mp (tr.mono sub)).congr ?_
    filter_upwards [ok, ta.eventually (ball_mem_nhds a (half_pos rp))] with i hi m z hz
    exact reg i hi z (sub hz).1 fun eq ↦ (mem_ball.mp m).ne (eq ▸ mem_sphere.mp hz)
  obtain ⟨f,an,u⟩ := circle_limit rp (ok.mono fun _ p ↦ p.1) cv
  refine ⟨f,an,?_⟩
  intro z hz ne
  have hr := ball_subset_ball (half_lt_self rp).le hz
  have j := tr.tendsto_at (show z ∈ ball a R \ {a} from ⟨hr,ne⟩)
  have eq : q z - b / (z-a) - d / (z-a)^2 = f z := by
    refine tendsto_nhds_unique (j.congr' ?_) (u.tendsto_at hz)
    filter_upwards [ok, ta.eventually_ne ne.symm] with i hi n
    exact reg i hi z hr n.symm
  exact sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp eq)

end MandelbrotArea.Periods.Stationary
