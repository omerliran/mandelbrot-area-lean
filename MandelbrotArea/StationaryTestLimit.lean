module

public import MandelbrotArea.StationaryTestChart
public import MandelbrotArea.StationaryZoomLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.Algebra

/-!
# Transport of the limiting displacement

The secant slope of each normalized prefix between a point and its
return tends uniformly to one on compact sets. This includes fixed
points by the analytic definition of the slope. The transported displacements
therefore converge together with their derivatives.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus

private lemma secant {W : ℂ → ℂ} {R ε : ℝ} {x y : ℂ}
    (an : Differentiable ℂ W)
    (d : ∀ z ∈ closedBall (0:ℂ) R, ‖deriv W z - 1‖ ≤ ε)
    (hx : x ∈ closedBall (0:ℂ) R) (hy : y ∈ closedBall (0:ℂ) R) :
    ‖dslope W x y - 1‖ ≤ ε := by
  by_cases eq : y = x
  · rw [eq,dslope_same]
    exact d x hx
  let f := fun z ↦ W z - z
  have df (z) : HasDerivAt f (deriv W z - 1) z :=
    (an z).hasDerivAt.sub (hasDerivAt_id' z)
  have b (z) (hz : z ∈ closedBall (0:ℂ) R) : ‖deriv f z‖ ≤ ε := by
    rw [(df z).deriv]
    exact d z hz
  rw [dslope_of_ne _ eq,slope_def_field,div_sub_one (sub_ne_zero.mpr eq),
    norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr eq)),sub_sub_sub_comm]
  exact (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (df z).differentiableAt) b hx hy

variable {ι : Type} {A : ι → Focus} {l : Filter ι} {k : ι → ℕ}

private lemma secant_limit (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1))
    (hk : ∀ᶠ i in l, k i < (A i).p) :
    TendstoLocallyUniformlyOn
      (fun i x ↦ dslope ((A i).W (k i)) x ((A i).Hret x)) (fun _ ↦ 1) l univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R,sub⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε ep ↦ ?_
  filter_upwards [hk,return_close mu R zero_lt_one,zoom_close mu (1+R) (half_pos ep)]
    with i hi ret zoom x hx
  have inside : (A i).Hret x ∈ closedBall (0:ℂ) (1+R) :=
    mem_closedBall_zero_iff.mpr ((norm_le_norm_sub_add _ x).trans
      (add_le_add (ret x (sub hx)).1 (mem_closedBall_zero_iff.mp (sub hx))))
  rw [dist_comm,dist_eq_norm]
  refine (secant ((A i).W_entire (k i)) ?_
    (closedBall_subset_closedBall (le_add_of_nonneg_left zero_le_one) (sub hx))
    inside).trans_lt (half_lt_self ep)
  intro z hz
  rw [(A i).W_deriv hi.le]
  exact (zoom _ hi.le z hz).2

/-- Any choice of depths before the first return has the same limiting
displacement as the initial chart, in values and first derivatives. -/
public theorem U_limit {v : ℂ → ℂ} (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1))
    (conv : TendstoLocallyUniformlyOn (fun i ↦ (A i).v) v l univ)
    (an : Differentiable ℂ v) (hk : ∀ᶠ i in l, k i < (A i).p) :
    TendstoLocallyUniformlyOn (fun i ↦ (A i).U (k i)) v l univ ∧
    TendstoLocallyUniformlyOn (fun i ↦ deriv ((A i).U (k i))) (deriv v) l univ := by
  have prod := (secant_limit mu hk).fun_mul₀ conv continuousOn_const an.continuous.continuousOn
  simp only [one_mul] at prod
  have t : TendstoLocallyUniformlyOn (fun i ↦ (A i).U (k i)) v l univ := by
    apply prod.congr_inseparable
    filter_upwards [hk] with i h x _
    exact Inseparable.of_eq ((A i).U_eq h.le x).symm
  exact ⟨t,t.deriv (Eventually.of_forall fun i ↦
    ((A i).U_entire (k i)).differentiableOn) isOpen_univ⟩

end MandelbrotArea.Periods.Stationary.Focus
