module

public import MandelbrotArea.SurgeryMomentsBall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control by the defect on periodic ends

On each end the increment of a local primitive over a horizontal period
is constant. The real mean value theorem gives a point on every period
with this real part. Disk quadrature then propagates the bound.
-/

open Set Metric Filter MeasureTheory
open scoped Real Topology

namespace MandelbrotArea.Periods.Stationary
noncomputable section

private lemma im_loss (x y : ℂ) : |x.im| - |y.im| ≤ dist y x := by
  rw [dist_comm,dist_eq_norm]
  exact (abs_sub_abs_le_abs_sub x.im y.im).trans (Complex.abs_im_le_norm (x-y))

private lemma zero_deriv_eq {s : Set ℂ} {g : ℂ → ℂ} {x y : ℂ}
    (cv : Convex ℝ s) (d : ∀ z ∈ s, HasDerivAt g 0 z)
    (hx : x ∈ s) (hy : y ∈ s) : g x = g y := by
  have h := cv.norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (d z hz).differentiableAt)
    (C:=0) (fun z hz ↦ by rw [(d z hz).deriv,norm_zero]) hy hx
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (h.antisymm (norm_nonneg _)))

private lemma increment_deriv {F : ℂ → ℂ} {R : ℝ} {P : ℂ → ℂ → ℂ}
    (per : ∀ z : ℂ, R < |z.im| → F (z+1) = F z)
    (d : ∀ x : ℂ, R+2 < |x.im| → ∀ z ∈ ball x 2, HasDerivAt (P x) (F z) z)
    (x : ℂ) (hx : R+2 < |x.im|) :
    HasDerivAt (fun z ↦ P z (z+1) - P z z) 0 x := by
  have shift (y : ℂ) : dist (y+1) y = 1 := by simp [dist_eq_norm]
  have dx := d x hx
  have step : HasDerivAt (fun z ↦ P x (z+1) - P x z) 0 x := by
    have h := ((dx (x+1) (by rw [mem_ball,shift]; norm_num)).comp x
      ((hasDerivAt_id' x).add_const 1)).sub (dx x (mem_ball_self (by norm_num)))
    exact h.congr_deriv (by rw [mul_one,per x (by linarith only [hx]),sub_self])
  apply step.congr_of_eventuallyEq
  have op : IsOpen {z : ℂ | R+2 < |z.im|} := isOpen_lt continuous_const Complex.continuous_im.abs
  filter_upwards [op.mem_nhds hx,ball_mem_nhds x zero_lt_one] with y hy hyx
  have c : Convex ℝ (ball x 2 ∩ ball y 2) := (convex_ball x _).inter (convex_ball y _)
  have h : ∀ z ∈ ball x 2 ∩ ball y 2, HasDerivAt (fun t ↦ P y t - P x t) 0 z :=
    fun z hz ↦ ((d y hy z hz.2).sub (dx z hz.1)).congr_deriv (sub_self _)
  have h₁ : y+1 ∈ ball x 2 ∩ ball y 2 := by
    refine ⟨mem_ball.mpr ?_,by rw [mem_ball,shift]; norm_num⟩
    linarith only [dist_triangle (y+1) y x,shift y,mem_ball.mp hyx]
  have h₀ : y ∈ ball x 2 ∩ ball y 2 :=
    ⟨mem_ball.mpr (by linarith only [mem_ball.mp hyx]),mem_ball_self (by norm_num)⟩
  change P y (y+1) - P y y = P x (y+1) - P x y
  rw [← sub_eq_zero,sub_sub_sub_comm,sub_eq_zero]
  exact zero_deriv_eq c h h₁ h₀

private lemma end_bound {M : ℂ → ℂ} {s : Set ℂ}
    (cv : Convex ℝ s) (d : ∀ z ∈ s, HasDerivAt M 0 z) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x ∈ s, (M x).re ≤ G := by
  rcases s.eq_empty_or_nonempty with e | ⟨a,ha⟩
  · exact ⟨0,le_rfl,by simp [e]⟩
  refine ⟨‖M a‖,norm_nonneg _,fun x hx ↦ ?_⟩
  rw [zero_deriv_eq cv d hx ha]
  exact Complex.re_le_norm _

private lemma period_witness {F : ℂ → ℂ} {R : ℝ}
    (an : AnalyticOnNhd ℂ F {z : ℂ | R < |z.im|})
    (per : ∀ z : ℂ, R < |z.im| → F (z+1) = F z) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x : ℂ, R+2 < |x.im| →
      ∃ y : ℂ, dist x y ≤ 1 ∧ y.im = x.im ∧ (F y).re ≤ G := by
  have data (x : ℂ) : ∃ P : ℂ → ℂ, R+2 < |x.im| → ∀ z ∈ ball x 2, HasDerivAt P (F z) z := by
    by_cases h : R+2 < |x.im|
    · have b : ball x 2 ⊆ {z : ℂ | R < |z.im|} := by
        intro z hz
        change R < |z.im|
        linarith only [h,im_loss x z,mem_ball.mp hz]
      obtain ⟨P,d⟩ := (an.mono b).differentiableOn.isExactOn_ball
      exact ⟨P,fun _ ↦ d⟩
    · exact ⟨0,fun hx ↦ (h hx).elim⟩
  choose P d using data
  let M := fun z ↦ P z (z+1) - P z z
  have g (x : ℂ) (hx : R+2 < |x.im|) : HasDerivAt M 0 x := increment_deriv per d x hx
  obtain ⟨A,ap,ua⟩ := end_bound (convex_halfSpace_im_gt (R+2))
    (M:=M) (fun z hz ↦ g z (lt_abs.mpr (.inl hz)))
  obtain ⟨C,_,lc⟩ := end_bound (convex_halfSpace_im_lt (-(R+2)))
    (M:=M) (fun z hz ↦ g z (lt_abs.mpr (.inr (lt_neg.mp hz))))
  refine ⟨max A C,ap.trans (le_max_left _ _),fun x hx ↦ ?_⟩
  have bound : (M x).re ≤ max A C := by
    rcases lt_abs.mp hx with p | q
    · exact (ua x p).trans (le_max_left _ _)
    · exact (lc x (lt_neg.mp q)).trans (le_max_right _ _)
  let f (t : ℝ) := (P x (x+t)).re
  let f' (t : ℝ) := (F (x+t)).re
  have dist_t (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (x+t) x ≤ 1 := by
    simpa [dist_eq_norm,abs_of_nonneg ht.1] using ht.2
  have dh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (f' t) t := by
    have b : x+t ∈ ball x 2 := mem_ball.mpr (by linarith only [dist_t t ht])
    apply HasDerivAt.real_of_complex (e:=fun z ↦ P x (x+z))
    exact ((d x hx _ b).comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).const_add x)).congr_deriv
      (mul_one _)
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one
    (fun z hz ↦ (dh z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ dh z ⟨hz.1.le,hz.2.le⟩)
  refine ⟨x+t,by rw [dist_comm]; exact dist_t t ⟨ht.1.le,ht.2.le⟩,by simp,?_⟩
  exact (show f' t = (M x).re by simpa [M,f] using eq).le.trans bound

private lemma two_disk_bound {F : ℂ → ℂ} {x y : ℂ} {B : ℝ}
    (an : AnalyticOnNhd ℂ F (closedBall y 2)) (hx : dist x y ≤ 1)
    (gap : ∀ z ∈ closedBall y 2, ‖F z‖ - (F z).re ≤ B) :
    ‖F x‖ ≤ 4 * ((F y).re+B) := by
  have big := (an.continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have inc : ball x 1 ⊆ ball y 2 := ball_subset_ball' (by linarith only [hx])
  have sub := setIntegral_mono_set big.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ hz ↦ inc hz)
  have bound := norm_integral_le_integral_norm (μ:=volume.restrict (ball x 1)) F
  rw [Surgery.AreaMoments.ball_quadrature zero_lt_one (an.mono (inc.trans ball_subset_closedBall))
    (big.mono_set inc),norm_smul,Real.norm_of_nonneg (by positivity),one_pow,mul_one] at bound
  let J := fun z ↦ F z + (B:ℂ)
  have aj : AnalyticOnNhd ℂ J (closedBall y 2) := fun z hz ↦ (an z hz).add analyticAt_const
  have ij := (aj.continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have b : (∫ z in ball y 2, ‖F z‖) ≤ ∫ z in ball y 2, (J z).re := by
    apply setIntegral_mono_on big.norm ij.re measurableSet_ball
    intro z hz
    change ‖F z‖ ≤ (F z + (B:ℂ)).re
    rw [Complex.add_re,Complex.ofReal_re]
    linarith only [gap z (ball_subset_closedBall hz)]
  have m : (∫ z in ball y 2, (J z).re) = (∫ z in ball y 2, J z).re := integral_re ij
  rw [m,Surgery.AreaMoments.ball_quadrature (by norm_num) (aj.mono ball_subset_closedBall) ij,
    Complex.smul_re,smul_eq_mul] at b
  apply le_of_mul_le_mul_left _ Real.pi_pos
  refine ((bound.trans sub).trans b).trans_eq ?_
  simp only [J,Complex.add_re,Complex.ofReal_re]
  ring

/-- For a holomorphic function with period one on each end, a bound on
the defect on a radius-three disk controls its value at the center. -/
public theorem period_mean {F : ℂ → ℂ} {R : ℝ}
    (an : AnalyticOnNhd ℂ F {z : ℂ | R < |z.im|})
    (per : ∀ z : ℂ, R < |z.im| → F (z+1) = F z) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x : ℂ, R+3 ≤ |x.im| → ∀ B : ℝ,
      (∀ y ∈ closedBall x 3, ‖F y‖ - (F y).re ≤ B) → ‖F x‖ ≤ 4 * (G+B) := by
  obtain ⟨G,gp,w⟩ := period_witness an per
  refine ⟨G,gp,fun x hx B gap ↦ ?_⟩
  obtain ⟨y,d,e,b⟩ := w x (by linarith only [hx])
  have a : AnalyticOnNhd ℂ F (closedBall y 2) := by
    refine an.mono (fun z hz ↦ ?_)
    change R < |z.im|
    have h := im_loss y z
    rw [e] at h
    linarith only [hx,h,mem_closedBall.mp hz]
  have i : closedBall y 2 ⊆ closedBall x 3 := by
    intro z hz
    rw [dist_comm] at d
    exact mem_closedBall.mpr (by linarith only [dist_triangle z y x,d,mem_closedBall.mp hz])
  exact (two_disk_bound a d (fun z hz ↦ gap z (i hz))).trans
    (mul_le_mul_of_nonneg_left (add_le_add b le_rfl) (by norm_num))

end
end MandelbrotArea.Periods.Stationary
