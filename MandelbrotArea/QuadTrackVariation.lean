module

public import MandelbrotArea.QuadTrackPoint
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
# Logarithmic variation along an inverse disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
public lemma variation (p : 0 < r) (q : r ≤ 1) (d : AnalyticOnNhd ℂ g (ball 0 r))
    (u : ∀ z ∈ ball (0:ℂ) r, AnalyticAt ℂ F (g z))
    (a : ∀ z ∈ ball (0:ℂ) r, F (g z) ≠ 0)
    (t : ∀ z ∈ ball (0:ℂ) r, ‖deriv F (g z) / F (g z)‖ * ‖deriv g z‖ ≤ B)
    (w : z ∈ ball (0:ℂ) r) :
    |Real.log ‖F (g z)‖ - Real.log ‖F (g 0)‖| ≤ B := by
  have j : AnalyticOnNhd ℂ (F ∘ g) (ball 0 r) :=
    fun y m ↦ (u y m).comp (d y m)
  obtain ⟨f,h,_,e⟩ := j.exists_log a
  have k (y : ℂ) (m : y ∈ ball (0:ℂ) r) : ‖deriv f y‖ ≤ B := by
    have l : F ∘ g =ᶠ[𝓝 y] (fun x ↦ Complex.exp (f x)) := eventuallyEq_of_mem
      (isOpen_ball.mem_nhds m) (fun z hz ↦ e z hz)
    have v := l.deriv_eq
    rw [deriv_comp y (u y m).differentiableAt (d y m).differentiableAt,
      (h y m).differentiableAt.hasDerivAt.cexp.deriv,← e y m,comp_apply] at v
    have b : deriv f y = deriv F (g y)/F (g y)*deriv g y := by
      have m₀ := a _ m
      field_simp
      linear_combination -v
    rw [b,norm_mul]
    exact t y m
  have o : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self p
  have b := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun y m ↦ (h y m).differentiableAt) k o w
  rw [sub_zero] at b
  have l : ‖f z - f 0‖ ≤ B :=
    b.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (k _ o)) ((mem_ball_zero_iff.mp w).le.trans q))
  change |Real.log ‖(F ∘ g) z‖ - Real.log ‖(F ∘ g) 0‖| ≤ B
  rw [e z w,e 0 o,Complex.norm_exp,Complex.norm_exp,Real.log_exp,Real.log_exp,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans l

public lemma ratio_deriv (p : Scale a n d K) (j : i < n) :
    deriv (critical i / critical n) a / (critical i / critical n) a =
      Prefix.velocity a i - Prefix.velocity a n := by
  have v := state_regular p j.le
  have t := p.nz
  rw [((critical_entire i a).hasDerivAt.div (critical_entire n a).hasDerivAt t).deriv,
    Pi.div_apply,Prefix.velocity,Prefix.velocity]
  field_simp

public lemma change_deriv (c a : ℂ) (n : ℕ) :
    deriv (change c n) a = deriv (model n) a / model n c :=
  (((model_analytic n a).differentiableAt.hasDerivAt.div_const (model n c)).sub_const 1).deriv

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
