module

public import MandelbrotArea.QuadWindowCore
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
# Uniform injectivity in a small multiplier chart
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
namespace Window
variable {H H' : ↑components}
public theorem core_inj (e : period H = n+1) :
    InjOn (core H n) (ball 0 (1/8192)) := by
  let f := fun z : ℂ ↦ (64:ℂ)⁻¹ * core H n ((2:ℂ)⁻¹*z)
  have m {z : ℂ} (h : z ∈ disk) : ‖(2:ℂ)⁻¹*z‖ < 1/2 := by
    rw [norm_mul,norm_inv,Complex.norm_two]
    linarith only [mem_ball_zero_iff.mp h]
  have p {z : ℂ} (h : z ∈ disk) : (2:ℂ)⁻¹*z ∈ disk := half_disk (mem_ball_zero_iff.mpr (m h))
  have a : AnalyticOnNhd ℂ f disk := fun _ h ↦ analyticAt_const.mul
    ((core_analytic H n _ (p h)).comp (analyticAt_const.mul analyticAt_id))
  have t : MapsTo f disk disk := by
    intro z l
    apply mem_ball_zero_iff.mpr
    unfold f
    rw [norm_mul,norm_inv,Complex.norm_ofNat]
    linarith only [core_bound e (m l)]
  have d := ((core_analytic H n _ (p Charts.center_mem)).differentiableAt.hasDerivAt.comp 0
    ((hasDerivAt_id' (𝕜:=ℂ) 0).const_mul (2:ℂ)⁻¹)).const_mul (64:ℂ)⁻¹
  have y : deriv f 0 = (64:ℂ)⁻¹*(1/2*(2:ℂ)⁻¹) := by
    simpa only [mul_zero,mul_one,core_derivative e,comp_apply] using d.deriv
  have h := LocalCubic.Rate.inner_inj a t (by norm_num : (0:ℝ) < 1/4096)
    (by norm_num) (by rw [y,norm_mul,norm_inv,norm_mul,norm_div,norm_inv]; norm_num)
  have q (x : ℂ) (l : x ∈ ball (0:ℂ) (1/8192)) : 2*x ∈ ball (0:ℂ) (1/4096) := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_two]
    linarith only [mem_ball_zero_iff.mp l]
  intro x l z b v
  apply mul_left_cancel₀ (two_ne_zero (α:=ℂ))
  apply h (q x l) (q z b)
  simp only [f,inv_mul_cancel_left₀ (two_ne_zero (α:=ℂ)),v]

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
