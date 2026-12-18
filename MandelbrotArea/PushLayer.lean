module

public import MandelbrotArea.PushExitCoverage
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Measuring the retreat of disks on which the iterates stay bounded
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Layer

@[expose] public def BoundedAt (c a : ℂ) (m : ℕ) (R : ℝ) :=
  ∀ z ∈ ball a R, ‖(quad c)^[m] z‖ ≤ 5

public lemma retreat (R : ℝ) (F : ℂ → ℂ) :
    (∀ z ∈ ball c R, ‖F z‖ ≤ 5) ∨
      ∃ r, 0 ≤ r ∧ r < R ∧ (∀ z ∈ ball c r, ‖F z‖ ≤ 5) ∧
        ∃ y, 5 < ‖F y‖ ∧ y ∈ ball c (R-(R-r)/2) ∧
          ball y ((R-r)/512) ⊆ ball c R \ ball c r := by
  by_cases u : ∀ z ∈ ball c R, ‖F z‖ ≤ 5
  · exact Or.inl u
  right
  push Not at u
  obtain ⟨x,k,b⟩ := u
  let V := {t : ℝ | ∃ y, 5 < ‖F y‖ ∧ dist y c = t}
  have w : dist x c ∈ V := ⟨x,b,rfl⟩
  have h : ∀ t ∈ V, 0 ≤ t := by rintro _ ⟨y,_,rfl⟩;exact dist_nonneg
  have z : BddBelow V := ⟨0,h⟩
  let d := sInf V
  have d0 : 0 ≤ d := le_csInf ⟨_,w⟩ h
  have e : d < R := (csInf_le z w).trans_lt (mem_ball.mp k)
  obtain ⟨_,⟨y,l,rfl⟩,a⟩ := exists_lt_of_csInf_lt (show V.Nonempty from ⟨_,w⟩)
    (by linarith : d < d+(R-d)/4)
  have yb : d ≤ dist y c := csInf_le z ⟨y,l,rfl⟩
  let r := max 0 (d-(R-d)/128)
  have r0 : 0 ≤ r := le_max_left _ _
  have r1 : r ≤ d := max_le d0 (by linarith)
  have r2 : d-(R-d)/128 ≤ r := le_max_right _ _
  refine ⟨r,r0,r1.trans_lt e,?_,y,l,mem_ball.mpr (by linarith),?_⟩
  · intro w v
    by_contra! t
    exact (mem_ball.mp v).not_ge (r1.trans (csInf_le z ⟨w,t,rfl⟩))
  intro w v
  refine ⟨mem_ball.mpr (by linarith [mem_ball.mp v,dist_triangle w y c]),?_⟩
  intro q
  have s := mem_ball.mp q
  rcases max_choice 0 (d-(R-d)/128) with t|t
  · change r = _ at t
    linarith [dist_nonneg (x:=w) (y:=c)]
  change r = _ at t
  linarith [mem_ball.mp v,dist_triangle y w c,dist_comm w y]

public lemma BoundedAt.next (u : BoundedAt c b m R) (j : ‖c‖ ≤ 2)
    (a : 0 < δ) (h : y ∈ ball b (R-δ/2))
    (hb : 5 < ‖(quad c)^[m+1] y‖) (v : z ∈ ball y (δ/512)) :
    4 < ‖(quad c)^[m+1] z‖ := by
  let F := (quad c)^[m+1]
  have f : Differentiable ℂ F := fun t ↦ (state c t (m+1)).2.differentiableAt
  have g (x : ℂ) (w : x ∈ ball y (δ/2)) : ‖F x‖ ≤ 27 := by
    have k : x ∈ ball b R :=
      mem_ball.mpr (by linarith [dist_triangle x y b,mem_ball.mp h,mem_ball.mp w])
    unfold F
    rw [iterate_succ_apply',quad]
    exact (norm_add_le _ _).trans (by
      rw [norm_pow]
      linarith only [j,pow_le_pow_left₀ (norm_nonneg _) (u _ k) 2])
  have t : MapsTo F (ball y (δ/2)) (closedBall (F y) 54) := fun x v ↦
    mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans
      (by linarith only [g _ v,g y (mem_ball_self (half_pos a))]))
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball f.differentiableOn t
    (show z ∈ ball y (δ/2) from ball_subset_ball (by linarith) v)
  have e : 54/(δ/2)*dist z y < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (half_pos a)]
    linarith [mem_ball.mp v]
  change 5 < ‖F y‖ at hb
  change 4 < ‖F z‖
  linarith only [hb,d,e,norm_sub_norm_le (F y) (F z),dist_eq_norm (F y) (F z),dist_comm (F z) (F y)]

end Layer

end
end MandelbrotArea.Periods.Pushforward
