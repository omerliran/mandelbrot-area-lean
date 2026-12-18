module

public import MandelbrotArea.ReverseGrowth
public import MandelbrotArea.DiskShift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import all MandelbrotArea.DiskShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Integrating the sharp lower derivative estimate

Along a straight segment in the image of a univalent map, the
inverse has bounded speed in the coordinate |z|/(1+|z|)².
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section

open Periods.Renorm
variable {r s t : ℝ} {x u z : ℂ}
    {f : ℂ → ℂ} (a : AnalyticOnNhd ℂ f disk) (i : InjOn f disk)

private lemma radial_speed {g : ℝ → ℂ} (d : HasDerivAt g u t)
    (e : g t ≠ 0) (l : ‖g t‖ < 1) :
    ∃ b ≤ (1-‖g t‖)/(1+‖g t‖)^3 * ‖u‖,
      HasDerivAt (fun s ↦ ‖g s‖/(1+‖g s‖)^2) b t := by
  have p := norm_pos_iff.mpr e
  have c : 0 < 1+‖g t‖ := by positivity
  have h := d.norm_sq.sqrt (pow_ne_zero 2 p.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have y {v : ℝ} (a : HasDerivAt (fun s ↦ ‖g s‖) v t) :
      HasDerivAt (fun s ↦ ‖g s‖/(1+‖g s‖)^2) ((1-‖g t‖)/(1+‖g t‖)^3*v) t := by
    apply (a.fun_div ((a.const_add 1).fun_pow 2) (pow_ne_zero _ c.ne')).congr_deriv
    push_cast
    field_simp
    ring
  refine ⟨_,?_,y h⟩
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr l.le) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  linarith [(le_abs_self _).trans (abs_real_inner_le_norm (g t) u)]

include a i in
public lemma segment_length (h : x ∈ disk) (sub : closedBall (f 0) (dist (f x) (f 0)) ⊆ f '' disk) :
    ‖x‖/(1+‖x‖)^2 * ‖deriv f 0‖ ≤ dist (f x) (f 0) := by
  by_cases l : f x = f 0
  · simp [i h (mem_ball_self one_pos) l]
  let y := f x - f 0
  let g (t : ℝ) := invFunOn f disk (f 0 + y * t)
  have v (t : ℝ) (ht : t ∈ Icc 0 1) : g t ∈ disk ∧ f (g t) = f 0 + y*t := by
    apply invFunOn_pos
    apply sub
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg ht.1,dist_eq_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) ht.2
  have d (t : ℝ) (ht : t ∈ Icc 0 1) :
      ∃ w, HasDerivAt g w t ∧ ‖w‖ * ‖deriv f (g t)‖ = ‖y‖ := by
    obtain ⟨b,e⟩ := DiskShift.inverse_norm a i (v t ht).1
    rw [(v t ht).2] at b e
    have j := b.hasDerivAt.comp (t:ℂ) (((hasDerivAt_id' (t:ℂ)).const_mul y).const_add (f 0))
    rw [mul_one] at j
    exact ⟨_,j.comp_ofReal,by rw [norm_mul,mul_right_comm,e,one_mul]⟩
  let P (t : ℝ) := ‖g t‖/(1+‖g t‖)^2 * ‖deriv f 0‖
  have m (t : ℝ) (ht : t ∈ Ioo 0 1) : ∃ b ≤ ‖y‖, HasDerivAt P b t := by
    obtain ⟨w,lw,eq⟩ := d t (Ioo_subset_Icc_self ht)
    have k := mem_ball_zero_iff.mp (v _ (Ioo_subset_Icc_self ht)).1
    have ne : g t ≠ 0 := by
      intro b
      have u := (v t (Ioo_subset_Icc_self ht)).2
      rw [b,eq_comm,add_eq_left] at u
      exact mul_ne_zero (sub_ne_zero.mpr l) (Complex.ofReal_ne_zero.mpr ht.1.ne') u
    obtain ⟨b,s,r⟩ := radial_speed lw ne k
    refine ⟨_,?_,r.mul_const _⟩
    have q := (recentered a i k).2
    have e : (1-‖g t‖)/(1+‖g t‖)^3 * ‖deriv f 0‖ ≤ ‖deriv f (g t)‖ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact q
    refine (mul_le_mul_of_nonneg_right s (norm_nonneg _)).trans ?_
    rw [mul_right_comm,← eq,mul_comm ‖w‖]
    exact mul_le_mul_of_nonneg_right e (norm_nonneg _)
  have c : ContinuousOn P (Icc 0 1) := by
    have a : ContinuousOn g (Icc 0 1) :=
      fun t ht ↦ (d t ht).choose_spec.1.continuousAt.continuousWithinAt
    have b : ContinuousOn (fun t ↦ (1:ℝ)+‖g t‖) (Icc 0 1) := continuousOn_const.add a.norm
    exact (a.norm.div (b.pow 2) (fun t _ ↦ pow_ne_zero 2 (by positivity))).mul_const _
  have j : ∀ t ∈ Ioo 0 1, HasDerivAt P (deriv P t) t :=
    fun t ht ↦ (m t ht).choose_spec.2.differentiableAt.hasDerivAt
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope P _ zero_lt_one c j
  obtain ⟨_,le,der⟩ := m t ht
  rw [der.deriv] at eq
  have z0 : g 0 = 0 := by simpa [g] using i.leftInvOn_invFunOn (show (0:ℂ) ∈ disk from mem_ball_self one_pos)
  have z1 : g 1 = x := by simpa [g,y] using i.leftInvOn_invFunOn h
  rw [eq] at le
  simpa [P,z0,z1,y,dist_eq_norm] using le

end
end MandelbrotArea.Univalent
