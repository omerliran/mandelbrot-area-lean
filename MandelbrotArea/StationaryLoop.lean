module

public import MandelbrotArea.StationaryGrid
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Access to a circle by a fixed horizontal segment

The first path goes from a small positive imaginary point to the right-hand
intersection with a circle. The second traverses that circle once. An entire
finite family of such paths can be chosen before the marked configuration.
-/

open Set Metric
open scoped Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {u v s : ℝ}

/-- The horizontal path from iu to the right-hand point of height u
on the circle of radius v. -/
@[expose] public def stem (u v s : ℝ) : ℂ :=
  ((s*√(v^2-u^2) : ℝ) : ℂ) + (u:ℂ)*Complex.I

/-- One positive turn, starting at the endpoint of the access segment. -/
@[expose] public def lap (u v s : ℝ) : ℂ :=
  circleMap 0 v ((stem u v 1).arg + 2*π*s)

public lemma continuous_stem (u v : ℝ) : Continuous (stem u v) := by
  unfold stem
  fun_prop

public lemma continuous_lap (u v : ℝ) : Continuous (lap u v) := by
  apply (continuous_circleMap 0 v).comp (f:=fun s ↦ (stem u v 1).arg + 2*π*s)
  fun_prop

public lemma stem_zero (u v : ℝ) : stem u v 0 = (u:ℂ)*Complex.I := by simp [stem]

public lemma stem_one (u v : ℝ) :
    stem u v 1 = ((√(v^2-u^2) : ℝ):ℂ) + (u:ℂ)*Complex.I := by simp [stem]

public lemma stem_im (u v s : ℝ) : (stem u v s).im = u := by simp [stem]

public lemma stem_re (u v s : ℝ) : (stem u v s).re = s*√(v^2-u^2) := by simp [stem]

private lemma width (a : 0 ≤ u) (b : u < v) : 0 < v^2-u^2 :=
  sub_pos.mpr ((sq_lt_sq₀ a (a.trans b.le)).mpr b)

public lemma stem_injective (a : 0 ≤ u) (b : u < v) : Function.Injective (stem u v) := by
  intro s t h
  have e := congrArg Complex.re h
  rw [stem_re,stem_re] at e
  exact mul_right_cancel₀ (Real.sqrt_pos.mpr (width a b)).ne' e

private lemma norm_stem_sq (a : 0 ≤ u) (b : u < v) (s : ℝ) :
    ‖stem u v s‖^2 = s^2*(v^2-u^2)+u^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,stem_re,stem_im,← sq,mul_pow,
    Real.sq_sqrt (width a b).le,← sq]

public lemma norm_stem_one (a : 0 ≤ u) (b : u < v) : ‖stem u v 1‖ = v := by
  apply (sq_eq_sq₀ (norm_nonneg _) (a.trans b.le)).mp
  rw [norm_stem_sq a b,one_pow,one_mul,sub_add_cancel]

public lemma stem_inside (a : 0 ≤ u) (b : u < v) (hs : s ∈ Ico (0:ℝ) 1) :
    stem u v s ∈ ball 0 v := by
  rw [mem_ball_zero_iff,← sq_lt_sq₀ (norm_nonneg _) (a.trans b.le),norm_stem_sq a b]
  have d : s^2 < 1 := by simpa only [one_pow] using (sq_lt_sq₀ hs.1 zero_le_one).mpr hs.2
  linarith only [mul_lt_mul_of_pos_right d (width a b)]

public lemma norm_stem_le (a : 0 ≤ u) (b : u < v) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖stem u v s‖ ≤ v := by
  rcases hs.2.eq_or_lt with rfl|lt
  · exact (norm_stem_one a b).le
  · exact (mem_ball_zero_iff.mp (stem_inside a b ⟨hs.1,lt⟩)).le

public lemma lap_periodic (u v : ℝ) : Function.Periodic (lap u v) 1 := by
  intro s
  unfold lap
  rw [mul_add,mul_one,← add_assoc,periodic_circleMap 0 v _]

public lemma lap_zero (a : 0 ≤ u) (b : u < v) : lap u v 0 = stem u v 1 := by
  unfold lap
  rw [mul_zero,add_zero,circleMap_zero]
  simpa only [norm_stem_one a b] using Complex.norm_mul_exp_arg_mul_I (stem u v 1)

public lemma lap_one (a : 0 ≤ u) (b : u < v) : lap u v 1 = stem u v 1 := by
  simpa only [zero_add] using (lap_periodic u v 0).trans (lap_zero a b)

public lemma norm_lap (u : ℝ) (p : 0 ≤ v) (s : ℝ) : ‖lap u v s‖ = v := by
  rw [lap,norm_circleMap_zero,abs_of_nonneg p]

/-- The half-open time interval parameterizes the entire circle exactly once. -/
public lemma lap_bijOn (u : ℝ) (p : 0 < v) :
    BijOn (lap u v) (Ico 0 1) (sphere 0 v) := by
  let A := (stem u v 1).arg
  have pp := Real.two_pi_pos
  have ang (t : ℝ) (h : t ∈ Ico (0:ℝ) 1) : A+2*π*t ∈ Ico A (A+2*π) := by
    exact ⟨le_add_of_nonneg_right (mul_nonneg pp.le h.1),
      add_lt_add_right (mul_lt_of_lt_one_right pp h.2) A⟩
  refine ⟨fun _ _ ↦ circleMap_mem_sphere _ p.le _,?_,?_⟩
  · intro s hs t ht h
    have e := injOn_circleMap_of_abs_sub_le' p.ne' (by linarith : A+2*π-A ≤ 2*π)
      (ang _ hs) (ang _ ht) h
    exact mul_left_cancel₀ pp.ne' (add_left_cancel e)
  intro z hz
  have surj : circleMap 0 v '' Icc A (A+2*π) = sphere 0 v := by
    rw [(periodic_circleMap 0 v).image_Icc pp,range_circleMap,abs_of_pos p]
  obtain ⟨θ,⟨lo,hi⟩,rfl⟩ := surj.symm ▸ hz
  rcases hi.eq_or_lt with e|lt
  · refine ⟨0,⟨le_rfl,zero_lt_one⟩,?_⟩
    rw [e,periodic_circleMap 0 v _,lap,mul_zero,add_zero]
  refine ⟨(θ-A)/(2*π),⟨div_nonneg (sub_nonneg.mpr lo) pp.le,
    (div_lt_one pp).mpr (by linarith)⟩,?_⟩
  change circleMap 0 v (A+2*π*((θ-A)/(2*π))) = _
  rw [mul_div_cancel₀ _ pp.ne',add_sub_cancel]

/-- A closed continuous lift on the parameter interval gives a continuous
lift on the sphere itself, including the point where the two ends meet. -/
public theorem lap_descend (u : ℝ) (p : 0 < v) {f : ℝ → ℂ}
    (c : ContinuousOn f (Icc (0:ℝ) 1)) (e : f 1 = f 0) :
    ∃ α : ℂ → ℂ, ContinuousOn α (sphere 0 v) ∧ ∀ t ∈ Icc (0:ℝ) 1, α (lap u v t) = f t := by
  have bij := lap_bijOn u p
  let α := f ∘ Function.invFunOn (lap u v) (Ico 0 1)
  have half (t) (h : t ∈ Ico (0:ℝ) 1) : α (lap u v t) = f t :=
    congrArg f (bij.injOn.leftInvOn_invFunOn h)
  have eq (t) (h : t ∈ Icc (0:ℝ) 1) : α (lap u v t) = f t := by
    rcases h.2.eq_or_lt with rfl|lt
    · rw [show lap u v 1 = lap u v 0 by simpa only [zero_add] using lap_periodic u v 0,e]
      exact half 0 ⟨le_rfl,zero_lt_one⟩
    exact half t ⟨h.1,lt⟩
  let g : Icc (0:ℝ) 1 → sphere (0:ℂ) v :=
    fun t ↦ ⟨lap u v t, circleMap_mem_sphere _ p.le _⟩
  have gc : Continuous g :=
    ((continuous_lap u v).comp continuous_subtype_val).subtype_mk _
  have gs : Function.Surjective g := by
    intro z
    obtain ⟨t,h,d⟩ := bij.surjOn z.property
    exact ⟨⟨t,Ico_subset_Icc_self h⟩,Subtype.ext d⟩
  refine ⟨α,continuousOn_iff_continuous_domRestrict.mpr ?_,eq⟩
  apply (gc.isClosedMap.isQuotientMap gc gs).continuous_iff.mpr
  exact (continuousOn_iff_continuous_domRestrict.mp c).congr (fun t ↦ (eq t t.property).symm)

/-- A radial gap protects the circle and the part outside its disk. The
height gap is needed only for marks in that disk. -/
public lemma track_clear {δ : ℝ} {w : ℂ} (a : 0 ≤ u) (b : u < v)
    (circle : δ ≤ |‖w‖ - v|) (access : ‖w‖ ≤ v → δ ≤ |w.im - u|)
    (hs : s ∈ Icc (0:ℝ) 1) :
    δ ≤ dist (stem u v s) w ∧ δ ≤ dist (lap u v s) w := by
  have far (z : ℂ) : |‖w‖ - ‖z‖| ≤ dist z w := by
    rw [dist_comm,dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  refine ⟨?_,?_⟩
  · rcases le_or_gt ‖w‖ v with d|d
    · rw [dist_comm,dist_eq_norm]
      apply (access d).trans
      simpa only [Complex.sub_im,stem_im] using Complex.abs_im_le_norm (w - stem u v s)
    · rw [abs_of_nonneg (sub_nonneg.mpr d.le)] at circle
      exact (circle.trans (sub_le_sub_left (norm_stem_le a b hs) _)).trans
        ((le_abs_self _).trans (far _))
  · apply le_trans _ (far _)
    rwa [norm_lap u (a.trans b.le)]

/-- For every allowed configuration, some chart admits a clear stem and
one full turn from a finite list fixed before the configuration. Every stem
ends on the circle and otherwise lies in its open disk. -/
public theorem tracks {η R : ℝ} (a : 0 < η) (b : η ≤ 1/2) (h : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U V : Finset ℝ,
      (∀ u ∈ U, ∀ v ∈ V, η ≤ u ∧ u ≤ 2*η ∧ R ≤ v ∧ v ≤ 2*R ∧ u < v) ∧
      ∀ p : ℕ, 0 < p → ∀ (x : ℕ → ℂ) (r : ℕ → ℝ) (T : Finset ℂ),
        T.card ≤ 2*p → (∀ i < p, 0 < r i) →
        (∀ i < p, ∀ j < p, i ≠ j → r i ≤ dist (x i) (x j)) →
        ∃ k < p, ∃ u ∈ U, ∃ v ∈ V, ∀ s ∈ Icc (0:ℝ) 1, ∀ z ∈ T,
          δ ≤ dist (stem u v s) ((z-x k)/(r k:ℂ)) ∧
          δ ≤ dist (lap u v s) ((z-x k)/(r k:ℂ)) := by
  obtain ⟨δ,dp,U,V,free⟩ := clearance a (by linarith) h
  refine ⟨δ,dp,U.filter (fun u ↦ η ≤ u ∧ u ≤ 2*η),
    V.filter (fun v ↦ R ≤ v ∧ v ≤ 2*R),?_,?_⟩
  · intro u hu v hv
    obtain ⟨_,lu,uu⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,lv,uv⟩ := Finset.mem_filter.mp hv
    exact ⟨lu,uu,lv,uv,by linarith only [b,h,uu,lv]⟩
  intro p hp x r T size pos sep
  obtain ⟨k,hk,u,hu,v,hv,lu,uu,lv,uv,d⟩ := free p hp x r T size pos sep
  refine ⟨k,hk,u,Finset.mem_filter.mpr ⟨hu,lu,uu⟩,v,
    Finset.mem_filter.mpr ⟨hv,lv,uv⟩,?_⟩
  intro s hs z hz
  exact track_clear (a.le.trans lu) (by linarith only [b,h,uu,lv]) (d z hz).1
    (fun w ↦ (d z hz).2 (w.trans (by linarith only [uv]))) hs

end
end MandelbrotArea.Periods.Stationary
