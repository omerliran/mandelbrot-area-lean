module

public import MandelbrotArea.PassageStrip
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A logarithmic bound inside the vertical strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Passage
noncomputable section

open Periods Interior
variable {c x y z w v : ℂ} {n i j k m N : ℕ}
  {r R t s a ε δ σ : ℝ} {S U E : Set ℂ} {f g : ℂ → ℂ}

public lemma caratheodory (d : DifferentiableOn ℂ f (ball 0 1)) (b : f 0 = 0)
    (a : ∀ x ∈ ball (0:ℂ) 1, |(f x).im| ≤ 1) (m : ‖z‖ < 1) :
    (f z).re ≤ Real.log (2/(1-‖z‖)) := by
  let E := fun z ↦ Complex.exp (f z)
  have p (x : ℂ) (u : x ∈ ball (0:ℂ) 1) : 0 < (E x).re := by
    rw [show E x = Complex.exp _ from rfl,Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (by
      constructor <;> linarith only [abs_le.mp (a x u),Real.pi_gt_three]))
  have n (x : ℂ) (u : x ∈ ball (0:ℂ) 1) : E x+1 ≠ 0 := by
    intro h
    have j := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at j
    linarith [p x u]
  let F := fun x ↦ (E x-1)/(E x+1)
  have D : DifferentiableOn ℂ F (ball 0 1) :=
    (d.cexp.sub (differentiableOn_const 1)).div
      (d.cexp.add (differentiableOn_const 1)) n
  have H : MapsTo F (ball (0:ℂ) 1) (closedBall 0 1) := by
    intro x u
    rw [mem_closedBall_zero_iff,show F x = (E x-1)/(E x+1) from rfl,norm_div,
      div_le_one (norm_pos_iff.mpr (n _ u))]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
      Complex.add_im,Complex.sub_im,Complex.one_im,Complex.one_re]
    linarith only [p _ u]
  have T := Complex.norm_le_norm_of_mapsTo_ball D H (by simp [F,E,b]) m
  unfold F at T
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (n z (mem_ball_zero_iff.mpr m)))] at T
  have t : ‖E z‖ ≤ 2/(1-‖z‖) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-‖z‖)]
    have Y := norm_sub_norm_le (E z) 1
    have K := norm_add_le (E z) 1
    rw [norm_one] at Y K
    linarith only [Y,T,m,mul_le_mul_of_nonneg_left K (norm_nonneg z)]
  rw [show E z = Complex.exp _ from rfl,Complex.norm_exp] at t
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) t

public lemma magnitude (d : DifferentiableOn ℂ f (ball 0 1)) (b : f 0 = 0)
    (a : ∀ x ∈ ball (0:ℂ) 1, |(f x).re| ≤ 2) (m : ‖z‖ < 1) :
    ‖f z‖ ≤ 2+2*Real.log (2/(1-‖z‖)) := by
  let g := fun x ↦ Complex.I * f x / 2
  have D : DifferentiableOn ℂ g (ball 0 1) :=
    ((differentiableOn_const _).mul d).div_const _
  have E : g 0 = 0 := by simp [g,b]
  have P (x : ℂ) (u : x ∈ ball (0:ℂ) 1) : |(g x).im| ≤ 1 := by
    have Q : (g x).im = (f x).re/2 := by norm_num [g,div_eq_mul_inv,Complex.mul_im]
    rw [Q,abs_le]
    constructor <;> linarith [abs_le.mp (a x u)]
  have s := caratheodory D E P m
  have t := caratheodory D.neg (by simp [E]) (fun x u ↦ by simpa using P x u) m
  norm_num [g,div_eq_mul_inv,Complex.mul_re] at s t
  rw [div_eq_mul_inv (2:ℝ)]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact add_le_add (a z (mem_ball_zero_iff.mpr m))
    (abs_le.mpr (by constructor <;> linarith only [s,t]))

end
end MandelbrotArea.Passage
