module

public import MandelbrotArea.PeriodicBand
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A disk in one escaping band beside a fixed point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

public lemma tiny_shift (t : ‖x‖ ≤ 1/128) (p : 0 < δ) (l : δ ≤ 1/128)
    (d : y ∈ disk) : ‖x+(δ:ℂ)*y‖ ≤ 1/64 := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  linarith [mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp d)]

public lemma tiny_quarter (a : AnalyticOnNhd ℂ g disk) (e : InjOn g disk)
    (t : ‖x‖ ≤ 1/128) (p : 0 < δ) (l : δ ≤ 1/128) :
    ball (g x) (δ*‖deriv g 0‖/64) ⊆ (fun y ↦ g (x+(δ:ℂ)*y)) '' disk := by
  let f := fun y ↦ x+(δ:ℂ)*y
  have u : MapsTo f disk disk :=
    fun _ d ↦ mem_ball_zero_iff.mpr (lt_of_le_of_lt (tiny_shift t p l d) (by norm_num))
  have h : AnalyticOnNhd ℂ f disk := fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have b : InjOn f disk := fun _ _ _ _ v ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')
    (add_left_cancel v)
  have d : AnalyticOnNhd ℂ (g ∘ f) disk := fun z m ↦ (a _ (u m)).comp (h _ m)
  have v := koebe_quarter d (e.comp b u)
  have q := Charts.center_mem
  rw [deriv_comp _ (a _ (u q)).differentiableAt (h _ q).differentiableAt,
    norm_mul,comp_apply,show deriv f 0 = (δ:ℂ) by
      simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (δ:ℂ)).const_add x).deriv,
    show f 0 = x by simp [f],Complex.norm_real,Real.norm_of_nonneg p.le] at v
  apply Subset.trans (ball_subset_ball ?_) v
  have w := (Univalent.reverse_growth a e (show ‖x‖ < 1 by linarith)).2
  have k : ‖deriv g 0‖ ≤ 16*‖deriv g x‖ := by
    linarith [mul_le_mul_of_nonneg_right t (norm_nonneg (deriv g 0)),norm_nonneg (deriv g 0)]
  linarith only [mul_le_mul_of_nonneg_left k p.le]

public theorem band_window (d : misses c z R) (e : (quad c)^[m] z = z) (q : 0 < R)
    (v : dist u z ≤ R/128) (p : 0 < δ) (l : δ ≤ 1/128)
    (t : ∀ x ∈ ball u (R*δ), value c x ∈ Ioo a₀ b) :
    ∃ x, ball x (δ*raySize c m R z/64) ⊆
      ball z (raySize c m R z/16) ∩ layerAt c a₀ b m := by
  obtain ⟨g,h,k⟩ := pullback q d e
  let w := (u-z)/(R:ℂ)
  have y : ‖w‖ ≤ 1/128 := by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg q.le,div_le_iff₀ q,← dist_eq_norm]
    linarith
  refine ⟨g w,?_⟩
  rw [← center_slope h k]
  intro x a
  obtain ⟨v,j,rfl⟩ := tiny_quarter h.ana h.inj y p l a
  have r := tiny_shift y p l j
  refine ⟨by rw [center_slope h k]; exact using_small h k r,?_⟩
  apply t
  rw [point,h.solves _ (mem_ball_zero_iff.mpr (lt_of_le_of_lt r (by norm_num))),
    mul_add,show (R:ℂ)*w = u-z from mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr q.ne'),
    ← add_assoc,add_sub_cancel,mem_ball,dist_eq_norm,add_sub_cancel_left,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg p.le,
    Real.norm_of_nonneg q.le,← mul_assoc]
  exact mul_lt_of_lt_one_right (by positivity) (mem_ball_zero_iff.mp j)

end
end MandelbrotArea.Periods.Susceptibility
