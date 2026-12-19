module

public import MandelbrotArea.QuadTaylorRay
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
# A fixed positive cost everywhere sufficiently far along one direction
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
public lemma inverse_time : Tendsto (fun m : ℕ ↦ (m:ℂ)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ ↦ (m:ℝ)) atTop atTop)).ofReal
  simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero] using h

public theorem separation (a v s : ℂ) (q : s ≠ 0) (b : b₁ ≠ 0) :
    ∃ θ : ℂ, θ ≠ 0 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℕ → ℂ,
      Tendsto (fun m ↦ z m/(m:ℂ)) atTop (𝓝 θ) →
      ∀ᶠ m in atTop, δ < deficit (series a v b₁ (z m)) (send s (series a v b₁) (z m)) := by
  obtain ⟨k,l,d⟩ := top b₁ b
  obtain ⟨θ,t,u⟩ := direction s q k
  have y := mul_ne_zero l (pow_ne_zero (k:ℕ) t)
  refine ⟨θ,t,_,half_pos (norm_pos_iff.mpr y),?_⟩
  intro z f
  have e : ∀ᶠ m : ℕ in atTop, (m:ℂ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun m h ↦ Nat.cast_ne_zero.mpr h.ne'
  have x := principal a v d t f inverse_time e
  have g := terminal a v d t q u f inverse_time e
  let r := fun m : ℕ ↦ (m:ℝ)^(k:ℕ)
  let T := fun m : ℕ ↦ (m:ℝ)^2*((m:ℝ)^2)^(k:ℕ)
  refine opposed_limit (r:=r) (t:=T) y ?_ ?_ ?_ ?_
  · simpa only [r,Complex.ofReal_pow,Complex.ofReal_natCast] using x
  · simpa only [T,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast] using g
  · filter_upwards [eventually_ge_atTop 1] with m h
    exact one_le_pow₀ (by exact_mod_cast h)
  filter_upwards [eventually_gt_atTop 0] with m h
  unfold T
  positivity

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
