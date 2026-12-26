module

public import MandelbrotArea.StationaryPrincipal
import MandelbrotArea.PhysicalGrowth
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Access to a prescribed point in a second chart

Normalize a partial inverse at its destination mark. Koebe quarter
locates the preimage of the start of the access path. Local distortion
estimates at both ends give uniform control of the derivative there.
-/

open Set Function Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z y : ℂ} {p h k j : ℕ} {r : ℕ → ℝ} {f g : ℂ → ℂ} {η δ : ℝ}

/-- The depth-j node of a principal inverse in the chart of mark k. -/
@[expose] public def access (c z : ℂ) (p k j : ℕ) (r : ℕ → ℝ) (g : ℂ → ℂ) :=
  coord (point c z k) (r k) ∘ node c (2*p) g j

public theorem access_properties (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (hi : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hh : h < p)
    (u : Inverse c (2*p) (chart (point c z h) (r h)) g (ball 0 (1/16)))
    (base : g 0 = point c z h) (hk : k < p) (hj : j ≤ p) (lab : label p h j = k) :
    AnalyticOnNhd ℂ (access c z p k j r g) (ball 0 (1/16)) ∧
      InjOn (access c z p k j r g) (ball 0 (1/16)) ∧ access c z p k j r g 0 = 0 ∧
      1/4 ≤ ‖deriv (access c z p k j r g) 0‖ ∧ ‖deriv (access c z p k j r g) 0‖ ≤ 1 := by
  have mem : (0:ℂ) ∈ ball 0 (1/16) := mem_ball_self (by norm_num)
  have rp := (fr k hk).1
  have depth : j ≤ 2*p := by omega
  obtain ⟨mark,lower,upper⟩ := principal_bounds e lo hi s fr hh u mem base j depth
  rw [lab] at mark lower upper
  refine ⟨fun w hw ↦ (coord_analytic _ _ _).comp (u.analytic j w hw),
    (coord_injective _ rp).comp_injOn (u.injective depth),?_,?_⟩
  · rw [access,comp_apply,mark,coord_self]
  have d := (coord_deriv (point c z k) (r k) _).comp 0
    (u.analytic j 0 mem).differentiableAt.hasDerivAt
  rw [access,d.deriv,norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg rp.le,
    div_mul_eq_mul_div,one_mul,le_div_iff₀ rp,div_le_one rp]
  exact ⟨by linarith only [lower],upper⟩

/-- The quarter theorem on the full disk gives a preimage. Applying
it again on the open disk ending at that preimage bounds its norm
even when the target has norm exactly twice the reference scale. -/
public theorem access_lift (a : AnalyticOnNhd ℂ f (ball 0 (1/16)))
    (i : InjOn f (ball 0 (1/16))) (fix : f 0 = 0)
    (d : 1/4 ≤ ‖deriv f 0‖) (b : ‖deriv f 0‖ ≤ 1)
    (pos : 0 < η) (small : η ≤ 1/65536) (low : η ≤ ‖y‖) (high : ‖y‖ ≤ 2*η)
    (dp : 0 < δ) (ds : δ ≤ 1) :
    ∃ w : ℂ, f w = y ∧ η/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 32*η ∧
      MapsTo f (ball w (η*δ/256)) (ball y δ) ∧
      1/8 ≤ ‖deriv f w‖ ∧ ‖deriv f w‖ ≤ 2 := by
  obtain ⟨w,hw,eq⟩ := koebe_quarter' a i (show y ∈ _ from by
    rw [fix,mem_ball_zero_iff]
    linarith only [small,high,d])
  have bound : ‖w‖ ≤ 32*η := by
    by_contra! big
    have sub : ball (0:ℂ) ‖w‖ ⊆ ball 0 (1/16) :=
      ball_subset_ball (mem_ball_zero_iff.mp hw).le
    obtain ⟨v,hv,ve⟩ := koebe_quarter' (a.mono sub) (i.mono sub) (show y ∈ _ from by
      rw [fix,mem_ball_zero_iff]
      linarith only [high,big,mul_le_mul_of_nonneg_left d (norm_nonneg w)])
    have same := i (sub hv) hw (ve.trans eq.symm)
    rw [same,mem_ball_zero_iff] at hv
    exact (lt_irrefl _ hv)
  have sub : ball w (1/32) ⊆ ball (0:ℂ) (1/16) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith only [bound,small])
  obtain ⟨grow,upper⟩ := Renorm.Visits.physical_growth a i
    (show 8 * dist w 0 < 1/16 by rw [dist_zero_right]; linarith only [bound,small])
  rw [eq,fix,dist_zero_right,dist_zero_right] at grow
  have lower := (Renorm.Visits.physical_growth (a.mono sub) (i.mono sub)
    (show 8 * dist 0 w < 1/32 by rw [dist_zero_left]; linarith only [bound,small])).2
  have dw : ‖deriv f w‖ ≤ 2 := by linarith only [upper,b]
  refine ⟨w,eq,?_,bound,?_,by linarith only [d,lower],dw⟩
  · linarith only [grow,low,pos,mul_le_mul_of_nonneg_left b (norm_nonneg w)]
  intro v hv
  have near := mem_ball.mp hv
  have t : 8 * dist v w < 1/32 := by
    linarith only [near,small,mul_le_of_le_one_right pos.le ds]
  have move := (Renorm.Visits.physical_growth (a.mono sub) (i.mono sub) t).1
  rw [mem_ball,← eq]
  apply move.trans_lt
  have trim := mul_le_of_le_one_left dp.le (show η ≤ 1 by linarith only [small])
  linarith only [near,dp,trim,mul_le_mul_of_nonneg_left dw (dist_nonneg (x := v) (y := w))]

/-- Reach y through a prescribed partial inverse, on a disk that
stays over the chosen neighborhood of the access path's initial point. -/
public theorem access_point (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (hi : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (hh : h < p)
    (u : Inverse c (2*p) (chart (point c z h) (r h)) g (ball 0 (1/16)))
    (base : g 0 = point c z h) (hk : k < p) (hj : j ≤ p) (lab : label p h j = k)
    (pos : 0 < η) (small : η ≤ 1/65536) (low : η ≤ ‖y‖) (high : ‖y‖ ≤ 2*η)
    (dp : 0 < δ) (ds : δ ≤ 1) :
    ∃ w : ℂ, access c z p k j r g w = y ∧ η/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 32*η ∧
      MapsTo (access c z p k j r g) (ball w (η*δ/256)) (ball y δ) ∧
      1/8 ≤ ‖deriv (access c z p k j r g) w‖ ∧ ‖deriv (access c z p k j r g) w‖ ≤ 2 := by
  obtain ⟨a,i,fix,d,b⟩ := access_properties e lo hi s fr hh u base hk hj lab
  exact access_lift a i fix d b pos small low high dp ds

end
end MandelbrotArea.Periods.Stationary
