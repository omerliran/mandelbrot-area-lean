module

public import MandelbrotArea.LittleBoundaryConstant
public import MandelbrotArea.KoebeGrowth
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Geometric bounds for a conformal disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Rim
namespace Bridge
open Motion Outside Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
private lemma rescale (p : 0 < R) (d : AnalyticOnNhd ℂ f (ball x R))
    (j : InjOn f (ball x R)) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) ∧ InjOn g (ball 0 1) ∧
      g 0 = f x ∧ (∀ z, g z = f (x + (R:ℂ)*z)) ∧
      ∀ y, ∃ z, ‖z‖ = dist y x/R ∧ g z = f y := by
  let h := fun z ↦ x + (R:ℂ)*z
  have e (z) : dist (h z) x = R*‖z‖ := by
    rw [dist_eq_norm,show h z - x = (R:ℂ)*z by unfold h; ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  have b : MapsTo h (ball 0 1) (ball x R) := fun z l ↦
    mem_ball.mpr (by rw [e];simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp l) p)
  have v : (R:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  refine ⟨f ∘ h,fun z m ↦ (d _ (b m)).comp (by unfold h; fun_prop),?_,by simp [h],
    fun _ ↦ rfl,fun y ↦ ?_⟩
  · exact fun _ i _ k r ↦ mul_left_cancel₀ v (add_left_cancel (j (b i) (b k) r))
  refine ⟨(y-x)/R,?_,?_⟩
  · rw [norm_div,dist_eq_norm,Complex.norm_real,Real.norm_of_nonneg p.le]
  change f (x+(R:ℂ)*((y-x)/R)) = f y
  rw [mul_div_cancel₀ _ v,add_sub_cancel]

private lemma grow (d : AnalyticOnNhd ℂ g (ball 0 1)) (j : InjOn g (ball 0 1))
    (h : ‖z‖ ≤ r) (l : r < 1) :
    dist (g z) (g 0) ≤ ‖deriv g 0‖*r/(1-r)^2 := by
  have v := h.trans_lt l
  rw [dist_eq_norm]
  exact (Univalent.growth d j v).trans (div_le_div₀
    (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans h))
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    (pow_pos (sub_pos.mpr l) _)
    (pow_le_pow_left₀ (sub_nonneg.mpr l.le) (sub_le_sub_left h _) 2))

public lemma omitted (p : 0 < R) (d : AnalyticOnNhd ℂ f (ball x R))
    (j : InjOn f (ball x R)) (a : ∀ z ∈ ball x R, f z ≠ w)
    (l : r < 1) (b : dist y x ≤ r*R) :
    dist (f y) (f x) ≤ 4/(1-r)^2 * dist (f x) w := by
  obtain ⟨g,h,i,k,u,v⟩ := rescale p d j
  have e : ‖deriv g 0‖/4 ≤ dist (g 0) w := by
    by_contra! o
    obtain ⟨z,m,t⟩ := koebe_quarter h i (mem_ball.mpr (by rwa [dist_comm]))
    rw [u] at t
    refine a _ (mem_ball.mpr ?_) t
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp m) p
  obtain ⟨z,s,t⟩ := v y
  rw [← t,← k]
  exact (grow h i (z:=z) (s.trans_le ((div_le_iff₀ p).mpr b)) l).trans
    (by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (mul_le_of_le_one_right (norm_nonneg _) l.le).trans (by linarith))

public lemma inner_ball (v : x ≠ y) (d : AnalyticOnNhd ℂ f (ball x (2*dist x y)))
    (j : InjOn f (ball x (2*dist x y))) :
    ball (f x) (dist (f x) (f y)/16) ⊆ f '' closedBall x (dist x y) := by
  let R := 2*dist x y
  have p : 0 < R := mul_pos zero_lt_two (dist_pos.mpr v)
  obtain ⟨g,h,i,k,u,l⟩ := rescale p d j
  obtain ⟨z,s,t⟩ := l y
  have a : ‖z‖ ≤ 1/2 := by
    rw [s,div_le_iff₀ p,dist_comm]; unfold R;linarith
  have e := grow h i a (by norm_num)
  have b : ball (0:ℂ) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  intro w m
  rw [mem_ball,← k,← t,dist_comm (g 0) (g z)] at m
  obtain ⟨o,q,r⟩ := koebe_quarter' (h.mono b) (i.mono b)
    (show w ∈ _ from mem_ball.mpr (by norm_num at e; linarith))
  refine ⟨x+(R:ℂ)*o,mem_closedBall.mpr ?_,(u _).symm.trans r⟩
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  have m₁ := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp q).le p.le
  unfold R at *
  linarith

end Bridge
end Rim
end
end MandelbrotArea.Periods.Parapuzzle
