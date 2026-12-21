module

public import MandelbrotArea.CubicRepelCount
public import MandelbrotArea.RimReturnPlaneMotionLimitRate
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
# The expansion ratio at adjacent orbit indices
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Together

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
open Surgery.FlightWindow
open Punctured
variable {N : ℕ} {d μ : ℝ}
open Gap.Rotor Gap.RigidReturn.Extension Gap.RigidReturn.Sweep.NearlyNeutral
variable {h J₀ : ℕ} {ρ ν : ℝ}

open Gap.RigidReturn.Sweep
variable {M₀ : ℕ}

/-- The sharp asymptotic rate estimate in terms of the ratio
of the two exit derivatives. -/
public theorem ratio (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : Shift.Near 𝒰 c K₀ I J B T η) :
    ∃ u v : ℝ, 1 ≤ u ∧ v ≤ 2*Real.log u ∧
      Tendsto (fun i ↦ ‖dyn c (J i+1)‖/‖dyn c (I i+1)‖) (𝒰:Filter ι) (𝓝 u) ∧
      Tendsto (fun i ↦ proximity c (K₀ i)*‖rate c (J i)-rate c (I i)‖)
        (𝒰:Filter ι) (𝓝 v) := by
  obtain ⟨u,v,a,d,P,Q⟩ := limit_rate 𝒰 s f b t e w
  have H := ((revisit_flat 𝒰 s f b t e w).tendsto_at
    (mem_ball_self (x:=(0:ℂ)) one_pos)).norm
  simp only [norm_one] at H
  have Z := P.mul H
  rw [mul_one] at Z
  refine ⟨u,v,a,d,Z.congr' ?_,Q⟩
  filter_upwards [w 1 one_pos] with i r
  have D := congrArg norm (slope_identity s r.2.first.le r.2.last
    (mem_ball_self (x:=(0:ℂ)) one_pos)).1.symm
  simpa only [modelRatio,lagSlope,atScale,mul_zero,add_zero,GuardedLag.model_dyn,
    norm_div,norm_mul] using D
end Together

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
