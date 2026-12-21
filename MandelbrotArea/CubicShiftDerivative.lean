module

public import MandelbrotArea.CubicShiftLimit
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The complex scaled logarithmic derivative of a strong return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shift

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Punctured.Moment Exchange Exchange.Duration Exchange.Duration.Duo Exchange.Duration.Duo.Revisit
open Punctures.Contacts
open Gap
variable {T θ γ : ℝ} {ι : Type} {I J U₀ V₀ K₀ : ι → ℕ}

open Revisit.Separator.WeakReturn
open Rescaling Rescaling.Span Schottky
open Surgery.FlightPressure

variable {𝒰 : Ultrafilter ι}

public theorem scaled_rate (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : Near 𝒰 c K₀ I J B T η) :
    ∃ G : ℂ → ℂ,
      (∀ z ∈ ball (0:ℂ) 1, Tendsto (fun i ↦ lagSlope c (K₀ i) (I i) (J i) z)
        (𝒰:Filter ι) (𝓝 (G z))) ∧
      Tendsto (fun i ↦ (proximity c (K₀ i):ℂ) * (rate c (J i)-rate c (I i)))
        (𝒰:Filter ι) (𝓝 (deriv G 0/G 0)) := by
  obtain ⟨G,g,H,X⟩ := exterior_slope 𝒰 s f b t e w
  have U := revisit_flat 𝒰 s f b t e w
  have M := mem_ball_self (x:=(0:ℂ)) one_pos
  have V : TendstoLocallyUniformlyOn (fun v ↦ modelRatio c (K₀ v) (I v) (J v))
      G (𝒰:Filter ι) (ball 0 1) := by
    have Q := H.mul₀ U g.continuousOn continuousOn_const
    apply (Q.congr_right (g:=G) (fun y _ ↦ mul_one _)).congr_inseparable
    filter_upwards [w _ one_pos] with i h y r
    exact Inseparable.of_eq (slope_identity s h.2.first.le h.2.last r).1.symm
  have D := V.deriv ((w _ one_pos).mono fun _ y ↦
    (ratio_regular s (y.2.first.le.trans y.2.last) _).differentiableOn) isOpen_ball
  refine ⟨G,fun _ r ↦ H.tendsto_at r,?_⟩
  exact ((D.tendsto_at M).div (V.tendsto_at M)
    (norm_pos_iff.mp (one_pos.trans_le (X _ M)))).congr'
      (Eventually.of_forall fun _ ↦ model_derivative s _ _ _)
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
