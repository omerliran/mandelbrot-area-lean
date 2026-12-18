module

public import MandelbrotArea.LogWindow
import Mathlib.Analysis.Complex.ExponentialBounds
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
# A connected section of the logarithm that reaches a prescribed small scale
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.LevelLog
noncomputable section


variable {a b c z w y : ℂ} {r R d t B x M P : ℝ} {f g h : ℂ → ℂ}

open Periods.Renorm.Visits

open Complex (exp)
open Periods.Renorm

variable {U : Set ℂ}

@[expose] public def face (z : ℂ) := ball z 128 ∩ {x : ℂ | x.re < 1}
@[expose] public def sectionOf (h : ℂ → ℂ) (U : Set ℂ) (z : ℂ) := U ∩ h ⁻¹' face z

namespace Window
variable (s : Window h a R z U)
include s

public theorem section_props : IsOpen (sectionOf h U z) ∧ IsPreconnected (sectionOf h U z) := by
  have o : IsOpen (face z) := isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
  have f : Convex ℝ (face z) := (convex_ball _ _).inter
    (convex_halfSpace_lt Complex.reCLM.isLinear 1)
  exact domain s.op o f.isPreconnected s.hol s.inj (inter_subset_left.trans s.covers)

omit s in
public lemma upper (q : y ∈ sectionOf h U z) : ‖exp (h y)‖ ≤ 3 := by
  rw [Complex.norm_exp]
  exact (Real.exp_lt_exp.mpr q.2.2).le.trans (by linarith only [Real.exp_one_lt_d9])

public theorem small : ∃ y ∈ sectionOf h U z, 10^24 * ‖exp (h y)‖ < 1 := by
  have b : z - 100 ∈ ball z 128 := by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    norm_num
  obtain ⟨y,q,t⟩ := s.covers b
  have e : (h y).re = -100 := by rw [t,Complex.sub_re,s.level]; norm_num
  refine ⟨y,⟨q,show h y ∈ ball z 128 by rwa [t],show (h y).re < 1 by rw [e]; norm_num⟩,?_⟩
  rw [Complex.norm_exp,e,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
  have k : (2:ℝ)^100 ≤ Real.exp 100 := by
    rw [show (100:ℝ) = (100:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  exact lt_of_lt_of_le (by norm_num) k

omit s in
public lemma inside (m : w ∈ ball z 20) (e : exp w = 1) :
    closedBall w (1/8) ⊆ face z := by
  intro v t
  have d := mem_closedBall.mp t
  refine ⟨mem_ball.mpr (by linarith only [mem_ball.mp m,d,dist_triangle v w z]),?_⟩
  have b := Complex.re_le_norm (v-w)
  rw [Complex.sub_re,real_zero e,← dist_eq_norm] at b
  change v.re < 1
  linarith only [b,d]

public lemma pull (t : y ∈ face z) : invFunOn h U y ∈ sectionOf h U z ∧
    h (invFunOn h U y) = y ∧ AnalyticAt ℂ (invFunOn h U) y := by
  obtain ⟨w,q,rfl⟩ := s.covers t.1
  exact ⟨by rw [s.inj.leftInvOn_invFunOn q]; exact ⟨q,t⟩,
    by rw [s.inj.leftInvOn_invFunOn q],inverse_analytic s.op s.inj q (s.hol w q)⟩

end Window

end
end MandelbrotArea.LevelLog
