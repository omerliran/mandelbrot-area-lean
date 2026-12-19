module

public import MandelbrotArea.QuadTaylorLaurent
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
# Asymptotically opposite values along a ray determined by the degree
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
namespace Jet
variable {b₁ b₂ : Fin (N+1) → ℂ} {q₁ q₂ : ℝ} {α β : ℂ}
variable {j₀ : Fin (N+1)} {z t : ℕ → ℂ} {s θ : ℂ}

@[expose] public def send (s : ℂ) (F : ℂ → ℂ) (z : ℂ) :=
  (2*(s*z))^2 * F (1+s*z^2)

public theorem terminal (a v : ℂ) (u : ∀ i, j₀ < i → b₁ i = 0)
    (p : θ ≠ 0) (q : s ≠ 0) (d : (s*θ)^((j₀:ℕ)+2) = -1)
    (h : Tendsto (fun m ↦ z m/t m) atTop (𝓝 θ))
    (w : Tendsto (fun m ↦ (t m)⁻¹) atTop (𝓝 0))
    (o : ∀ᶠ m in atTop, t m ≠ 0) :
    Tendsto (fun m ↦ send s (series a v b₁) (z m) /
      ((t m)^2 * ((t m)^2)^(j₀:ℕ))) atTop (𝓝 (-4*(b₁ j₀*θ^(j₀:ℕ)))) := by
  have b : Tendsto (fun m ↦ (1+s*(z m)^2)/(t m)^2) atTop (𝓝 (s*θ^2)) := by
    have y := (w.pow 2).add ((h.pow 2).const_mul s)
    rw [zero_pow (by decide : 2 ≠ 0),zero_add] at y
    apply y.congr'
    filter_upwards with i
    simp only [div_eq_mul_inv]
    ring
  have i : Tendsto (fun m ↦ ((t m)^2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,zero_pow (by decide : 2 ≠ 0)] using w.pow 2
  have l := principal a v u (mul_ne_zero q (pow_ne_zero 2 p)) b i
    (o.mono fun _ f ↦ pow_ne_zero _ f)
  rw [← opposite (b₁ j₀) s θ d]
  apply ((((h.const_mul s).const_mul 2).pow 2).mul l).congr'
  filter_upwards with m
  rw [send,mul_div_mul_comm,← div_pow]
  simp only [mul_div_assoc]

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
