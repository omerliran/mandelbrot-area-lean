module

public import MandelbrotArea.ReturnFrameBasic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith

/-!
# Persistence of images in converging holomorphic families

An isolated preimage gives a strictly positive boundary margin on a
small disk. Uniform approximation preserves a smaller margin and thus
a fixed neighborhood of the value in the approximating images.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {U : Set ℂ} {x y z : ℂ} {f : ℂ → ℂ}
  {ι : Type*} {F : Filter ι} {P : ι → ℂ → ℂ}

private lemma covers_of_boundary_gap {r : ℝ} (rp : 0 < r)
    (a : AnalyticOnNhd ℂ f (closedBall z r))
    (gap : ∀ y ∈ sphere z r, dist (f z) x < dist (f y) x) :
    x ∈ f '' closedBall z r := by
  by_contra h
  have n (y : ℂ) (hy : y ∈ closedBall z r) : f y - x ≠ 0 :=
    sub_ne_zero.mpr (fun e ↦ h ⟨y,hy,e⟩)
  have c : AnalyticOnNhd ℂ (fun y ↦ f y - x) (closedBall z r) :=
    fun y hy ↦ (a y hy).sub analyticAt_const
  have d : DiffContOnCl ℂ (fun y ↦ (f y - x)⁻¹) (ball z r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z rp.ne']
    exact (c.inv n).differentiableOn
  obtain ⟨y,hy,b⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨z,mem_ball_self rp⟩ d
  rw [frontier_ball z rp.ne'] at hy
  have j : ‖(f z - x)⁻¹‖ ≤ ‖(f y - x)⁻¹‖ := b (subset_closure (mem_ball_self rp))
  rw [norm_inv,norm_inv,inv_le_inv₀ (norm_pos_iff.mpr (n z (mem_closedBall_self rp.le)))
    (norm_pos_iff.mpr (n y (sphere_subset_closedBall hy)))] at j
  exact (gap y hy).not_ge (by simpa only [dist_eq_norm] using j)

/-- A neighborhood of an isolated image value eventually belongs to
all the approximating images, even for a multiple preimage. -/
public theorem persistent_image (o : IsOpen U) (a : AnalyticOnNhd ℂ f U)
    (l : TendstoLocallyUniformlyOn P f F U)
    (p : ∀ᶠ i in F, AnalyticOnNhd ℂ (P i) U)
    (h : z ∈ U) (nu : ¬ f =ᶠ[𝓝 z] fun _ => f z) :
    ∃ V ∈ 𝓝 (f z), ∀ᶠ i in F, V ⊆ P i '' U := by
  have iso := ((a z h).eventually_eq_or_eventually_ne analyticAt_const).resolve_left nu
  obtain ⟨r,rp,s⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (o.mem_nhds h) (eventually_nhdsWithin_iff.mp iso))
  have sub : closedBall z r ⊆ U := fun _ hy ↦ (s hy).1
  have ne : (sphere z r).Nonempty := NormedSpace.sphere_nonempty.mpr rp.le
  have c : ContinuousOn (fun y ↦ dist (f y) (f z)) (sphere z r) := by
    simp only [dist_eq_norm]
    exact ((a.continuousOn.mono (sphere_subset_closedBall.trans sub)).sub continuousOn_const).norm
  obtain ⟨x,hx,m⟩ := (isCompact_sphere z r).exists_isMinOn ne c
  have pos : 0 < dist (f x) (f z) := dist_pos.mpr
    ((s (sphere_subset_closedBall hx)).2 (ne_of_mem_sphere hx rp.ne'))
  let ε := dist (f x) (f z) / 4
  have ep : 0 < ε := div_pos pos (by norm_num)
  have q := (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp l _
    sub (isCompact_closedBall z r)
  refine ⟨ball (f z) ε,ball_mem_nhds _ ep,?_⟩
  filter_upwards [p,Metric.tendstoUniformlyOn_iff.mp q ε ep] with i ai ci
  intro w hw
  refine image_mono sub (covers_of_boundary_gap rp (ai.mono sub) ?_)
  intro y hy
  have cy := ci y (sphere_subset_closedBall hy)
  have cz := ci z (mem_closedBall_self rp.le)
  have lo : 4 * ε ≤ dist (f y) (f z) := by
    have j : dist (f x) (f z) ≤ dist (f y) (f z) := m hy
    unfold ε
    linarith
  have wc := mem_ball.mp hw
  rw [dist_comm] at cz
  have up := dist_triangle (P i z) (f z) w
  rw [dist_comm (f z) w] at up
  linarith only [up,lo,cy,cz,wc,dist_triangle4 (f y) (P i y) w (f z)]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
