module

public import MandelbrotArea.ReturnFrameBasic
public import MandelbrotArea.ReturnFrameLiftDefs
public import MandelbrotArea.ReturnFrameOrbit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

/-!
# Lifting the translated target at nearby parameters

Restrict the target to a compact subdisk before translating. In this
coordinate the earlier critical values stay outside by continuity. The
pointed quadratic lift in physical coordinates therefore exists throughout
a parameter neighborhood. Escape bounds the normalized source uniformly.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

private lemma restricted_mem (p : 0 < r) (i : z ∈ disk) :
    (r:ℂ)*z ∈ closedBall (0:ℂ) r := by
  rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  exact mul_le_of_le_one_right p.le (mem_ball_zero_iff.mp i).le

/-- A translated restriction remains a univalent target chart. -/
public lemma moving_disk (h : DiskMap φ (φ '' disk)) (p : 0 < r) (q : r < 1)
    (m : ℕ) (x y : ℂ) :
    DiskMap (moving m φ r x y) (moving m φ r x y '' disk) := by
  have sub : MapsTo (fun z : ℂ ↦ (r:ℂ)*z) disk disk :=
    fun _ i ↦ closedBall_subset_ball q (restricted_mem p i)
  refine DiskMap.of_bij ?_ (InjOn.bijOn_image ?_)
  · intro z i
    exact ((h.analytic _ (sub i)).comp (analyticAt_const.mul analyticAt_id)).add
      analyticAt_const
  intro z i w j eq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')
    (h.bij.injOn (sub i) (sub j) (add_right_cancel eq))

private lemma scaled_chart (h : DiskMap φ V) (v : a ≠ 0) :
    DiskMap (fun w ↦ a * φ w) ((fun w ↦ a * φ w) '' disk) :=
  DiskMap.of_bij (fun w i ↦ analyticAt_const.mul (h.analytic w i))
    (InjOn.bijOn_image fun _ i _ j eq ↦ h.bij.injOn i j (mul_left_cancel₀ v eq))

private lemma physical_chart (h : DiskMap φ V) (v : dyn y m ≠ 0) :
    DiskMap (physical m y ∘ φ) ((physical m y ∘ φ) '' disk) :=
  DiskMap.of_bij (fun w i ↦ (h.analytic w i).div_const)
    (InjOn.bijOn_image fun _ i _ j eq ↦ h.bij.injOn i j ((div_left_inj' v).mp eq))

/-- Test the earlier critical values against the fixed closed target
after undoing the translation and scaling the marks. -/
private lemma moving_avoids (h : Frame m x ψ φ) (p : 0 < r) (q : r < 1) :
    ∀ᶠ y in 𝓝 x, ∀ i < m, critical i y ∉ (physical m y ∘ moving m φ r x y) '' disk := by
  let K := φ '' closedBall (0:ℂ) r
  have sub : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball q
  have cp : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (h.target.analytic.continuousOn.mono sub)
  have z : (0:ℂ) ∈ physical m x '' (ψ '' disk) :=
    ⟨ψ 0,mem_image_of_mem _ Charts.center_mem,by simp [physical,h.zero]⟩
  have d : Tendsto (fun y ↦ dyn y m) (𝓝 x) (𝓝 (dyn x m)) := dyn_tendsto m tendsto_id
  refine (eventually_all_finite (finite_Iio m)).mpr ?_
  intro i hi
  have u : dyn x m * critical i x ∉ K := by
    intro t
    refine disjoint_left.mp (h.outside (i+1) (Nat.succ_pos _) hi)
      (mem_image_of_mem _ z) ⟨_,image_mono sub t,?_⟩
    rw [zero_start,physical,mul_div_cancel_left₀ _ h.ne]
  have ct : Continuous (fun y : ℂ ↦ dyn y m * critical i y -
      ((mark m 1).eval y - (mark m 1).eval x)) := by
    simpa only [eval_scale,eval_succ] using!
      (((scale m).continuous.mul (criticalPoly (i+1)).continuous).sub
        ((mark m 1).continuous.sub (continuous_const (y := (mark m 1).eval x))))
  have out := ct.continuousAt (x := x) (cp.isClosed.isOpen_compl.mem_nhds
    (show _ ∈ Kᶜ from by simpa using u))
  filter_upwards [d.eventually_ne h.ne,out] with y ne e
  rintro ⟨w,j,eq⟩
  apply (show dyn y m * critical i y - ((mark m 1).eval y - (mark m 1).eval x) ∉ K from e)
  refine ⟨_,restricted_mem p j,?_⟩
  rw [← eq,comp_apply,physical,mul_div_cancel₀ _ ne,moving,add_sub_cancel_right]

private lemma grows (k : ℕ) (p : ‖y‖ < 4) (t : 4 ≤ ‖z‖) :
    ‖z‖ ≤ ‖(quad y)^[k] z‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have l := t.trans ih
    have b := norm_sub_le (quad y ((quad y)^[k] z)) y
    rw [quad,add_sub_cancel_right,norm_pow] at b
    rw [iterate_succ_apply',quad]
    exact ih.trans (by nlinarith)

/-- The translated chart has a pointed quadratic lift near the original
parameter. The bound on its source is independent of the lift chosen. -/
public theorem moving_lift (h : Strict b m n x ψ φ) (p : 0 < r) (q : r < 1) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∃ χ : ℂ → ℂ, DiskMap χ (χ '' disk) ∧ χ 0 = 0 ∧
      (∀ w ∈ disk, normalized m y (χ w) = moving m φ r x y (w^2)) ∧
      (∀ w ∈ disk, ‖χ w‖ ≤ C) := by
  have d : Tendsto (fun y ↦ dyn y m) (𝓝 x) (𝓝 (dyn x m)) := dyn_tendsto m tendsto_id
  have e : Tendsto (fun y ↦ (mark m 1).eval y - (mark m 1).eval x) (𝓝 x) (𝓝 0) := by
    simpa using (((mark m 1).continuous.continuousAt (x := x)).tendsto.sub
      (tendsto_const_nhds (x := (mark m 1).eval x)))
  refine ⟨max ((‖dyn x m‖+1)*4) (b.L+1),?_⟩
  filter_upwards [moving_avoids h.base p q,d.eventually_ne h.base.ne,
    d.norm.eventually_lt_const (lt_add_one _),
    e.norm.eventually_lt_const (by simp : ‖(0:ℂ)‖ < 1),
    continuous_norm.continuousAt.tendsto.eventually_lt_const h.param] with y avoid v a j bnd
  let f := physical m y ∘ moving m φ r x y
  have t : DiskMap f (f '' disk) := physical_chart (moving_disk h.base.target p q m x y) v
  have c : f 0 = (quad y)^[m+1] 0 := by
    simp only [f,comp_apply,moving,mul_zero,h.base.first,add_sub_cancel,physical,
      mark_one,zero_start,mul_div_cancel_left₀ _ v]
  obtain ⟨g,u,l,k⟩ := (Coverage.lift_critical (Nat.succ_pos m) t c avoid).chart
  refine ⟨_,scaled_chart u v,by simp [l],?_,?_⟩
  · intro w i
    rw [normalized,mul_div_cancel_left₀ _ v,k w i]
    exact mul_div_cancel₀ _ v
  intro w i
  rw [norm_mul]
  rcases le_total ‖g w‖ 4 with sm|lg
  · exact le_max_of_le_left (mul_le_mul a.le sm (norm_nonneg _) (by positivity))
  refine le_max_of_le_right ((mul_le_mul_of_nonneg_left (grows (m+1) bnd lg)
    (norm_nonneg (dyn y m))).trans ?_)
  rw [← norm_mul,k w i]
  dsimp only [f,comp_apply,physical]
  rw [mul_div_cancel₀ _ v,moving]
  exact (norm_add_le _ _).trans (add_le_add
    (h.bounded _ (subset_closure (mem_image_of_mem φ
      (closedBall_subset_ball q (restricted_mem p (disk_square i)))))).le j.le)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
