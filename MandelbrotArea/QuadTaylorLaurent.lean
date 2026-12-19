module

public import MandelbrotArea.QuadTaylorAngle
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
import Mathlib.Analysis.Complex.Polynomial.Basic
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
# The polar terms do not affect the leading direction at infinity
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
@[expose] public def series (a v : ℂ) (b : Fin (N+1) → ℂ) (z : ℂ) :=
  2*a/z^2 + v/z + poly b z

variable {j₀ : Fin (N+1)} {z t : ℕ → ℂ}

public lemma vanishes (p : α ≠ 0)
    (v : Tendsto (fun m ↦ z m/t m) atTop (𝓝 α))
    (w : Tendsto (fun m ↦ (t m)⁻¹) atTop (𝓝 0))
    (o : ∀ᶠ m in atTop, t m ≠ 0) :
    Tendsto (fun m ↦ (z m)⁻¹) atTop (𝓝 0) := by
  have y := w.div v p
  rw [zero_div] at y
  apply y.congr'
  filter_upwards [o] with i e
  rw [Pi.div_apply,div_div_eq_mul_div,inv_mul_cancel₀ e,one_div]

public theorem principal (a v : ℂ) (s : ∀ i, j₀ < i → b₁ i = 0)
    (p : α ≠ 0) (h : Tendsto (fun m ↦ z m/t m) atTop (𝓝 α))
    (w : Tendsto (fun m ↦ (t m)⁻¹) atTop (𝓝 0))
    (o : ∀ᶠ m in atTop, t m ≠ 0) :
    Tendsto (fun m ↦ series a v b₁ (z m)/(t m)^(j₀:ℕ))
      atTop (𝓝 (b₁ j₀*α^(j₀:ℕ))) := by
  have u := vanishes p h w o
  have y := ((((u.pow 2).const_mul (2*a)).add (u.const_mul v)).mul
    (w.pow (j₀:ℕ))).add (leading s h w)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,zero_add,zero_mul,zero_add] at y
  apply y.congr'
  filter_upwards with m
  unfold series
  simp only [div_eq_mul_inv,inv_pow]
  ring

public lemma direction (s : ℂ) (h : s ≠ 0) (k : ℕ) :
    ∃ θ : ℂ, θ ≠ 0 ∧ (s*θ)^(k+2) = -1 := by
  obtain ⟨a,i⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ) (by omega : 0 < k+2)
  refine ⟨a/s,div_ne_zero ?_ h,by rw [mul_div_cancel₀ _ h,i]⟩
  intro e
  rw [e,zero_pow (by omega)] at i
  norm_num at i

public lemma opposite (a s θ : ℂ) (h : (s*θ)^(k+2) = -1) :
    (2*(s*θ))^2*(a*(s*θ^2)^k) = -4*(a*θ^k) := by
  rw [show (s*θ^2)^k = (s*θ)^k*θ^k by rw [←mul_pow]; congr 1; ring]
  linear_combination 4*a*θ^k*h

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
