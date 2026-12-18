module

public import MandelbrotArea.LogSlice
public import MandelbrotArea.DiskZero
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


/-!
# Two contacts survive holomorphic perturbations on a logarithmic section
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

open Complex (exp)
open Periods.Renorm

open Periods.Return
variable {U : Set ℂ}

public lemma exponential_gap (e : exp w = 1) (b : dist y w ≤ 1/4) :
    dist y w ≤ 2 * ‖exp y-1‖ := by
  rw [dist_eq_norm] at b ⊢
  have k := Complex.norm_exp_sub_one_sub_id_le (show ‖y-w‖ ≤ 1 by linarith)
  rw [Complex.exp_sub,e,div_one] at k
  have t := norm_sub_norm_le (y-w) (exp y-1)
  rw [norm_sub_rev (y-w) (exp y-1)] at t
  nlinarith only [t,k,mul_le_mul_of_nonneg_left b (norm_nonneg (y-w)),norm_nonneg (y-w)]

namespace Window
variable (s : Window h a R z U)
    (p : AnalyticOnNhd ℂ f (sectionOf h U z)) (q : AnalyticOnNhd ℂ g (sectionOf h U z))
    (e : ∀ y ∈ sectionOf h U z, exp (h y) = 1 → g y = 0)
    (b : ∀ y ∈ sectionOf h U z, 1/16 ≤ ‖exp (h y)-1‖ → ‖f y-g y‖ < ‖g y‖)
include s p q e b

public lemma hit (m : w ∈ ball z 20) (j : exp w = 1) :
    ∃ y ∈ sectionOf h U z, f y = 0 ∧ dist (h y) w ≤ 1/8 := by
  let L := invFunOn h U
  have d := inside m j
  have k (v) (a : v ∈ closedBall w (1/8)) := s.pull (d a)
  have t := k w (mem_closedBall_self (by norm_num))
  have a : ∃ v ∈ closedBall w (1/8), (f ∘ L) v = 0 := by
    refine local_zero_of_positive (G:=g ∘ L) (by norm_num) (fun v r ↦ ?_)
      (fun v r ↦ ?_) (mem_closedBall_self (by norm_num))
      (e _ t.1 ((congrArg exp t.2.1).trans j)) ?_
    · exact ((p _ (k v r).1).comp (k v r).2.2).differentiableAt
    · exact ((q _ (k v r).1).comp (k v r).2.2).differentiableAt
    intro v r
    have i := k v (sphere_subset_closedBall r)
    apply Periods.Return.quotient
    apply b _ i.1
    rw [i.2.1]
    have l := mem_sphere.mp r
    linarith only [l,exponential_gap j (show dist v w ≤ 1/4 by linarith)]
  obtain ⟨v,r,t⟩ := a
  exact ⟨_,(k v r).1,t,by rw [(k v r).2.1]; exact mem_closedBall.mp r⟩

public theorem two :
    ∃ v ∈ sectionOf h U z, ∃ y ∈ sectionOf h U z, f v = 0 ∧ f y = 0 ∧ v ≠ y := by
  obtain ⟨u,w,m,t,r,k,d⟩ := pair s.level
  obtain ⟨v,a,i,l⟩ := s.hit p q e b m r
  obtain ⟨y,c,j,o⟩ := s.hit p q e b t k
  refine ⟨v,a,y,c,i,j,?_⟩
  rintro rfl
  have g := exponential_gap k (show dist u w ≤ 1/4 by
    linarith only [l,o,dist_triangle_left u w (h v)])
  rw [r,sub_self,norm_zero,mul_zero] at g
  exact d (dist_le_zero.mp g)

end Window

end
end MandelbrotArea.LevelLog
