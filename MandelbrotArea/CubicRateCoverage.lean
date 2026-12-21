module

public import MandelbrotArea.CubicRateOwn
public import MandelbrotArea.RimReturnPlaneLagAutomatic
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
# A coverage criterion without the logarithmic multiplier penalty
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

/-- No margin, return-speed, count, small-scale or multiplier
assumption is needed to control the rate difference. -/
public theorem uniform (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ}, Shielded c k B →
      Revisit c k i j T η d → proximity c j*‖rate c j-rate c i‖ < ε := by
  obtain ⟨r,p,F⟩ := own s f b t e u
  obtain ⟨a,q,H⟩ := Ordered.ExpansionGap.automatic s b T η p
  refine ⟨min r a,lt_min p q,?_⟩
  intro k i j h J
  exact F (H h (J.relax (min_le_right ..))) h (J.relax (min_le_left ..))

public theorem coverage (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (u : 0 < ε)
    (w : ∀ d : ℝ, 0 < d → ∃ k i j : ℕ, Shielded c k B ∧
      Revisit c k i j T η d ∧ ε ≤ proximity c j*‖rate c j-rate c i‖) : Ample c := by
  by_contra f
  obtain ⟨d,r,F⟩ := uniform s f b t e u
  obtain ⟨k,i,j,H,J,X⟩ := w d r
  exact X.not_gt (F H J)

public theorem vanishes (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : Shift.Near 𝒰 c K₀ I J B T η) :
    Tendsto (fun i ↦ proximity c (J i)*‖rate c (J i)-rate c (I i)‖)
      (𝒰:Filter ι) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  obtain ⟨d,r,F⟩ := uniform s f b t e p
  filter_upwards [w d r] with i h
  rw [dist_zero_right,Real.norm_of_nonneg (mul_nonneg
    (proximity_pos s.exceptional_mem.2 _).le (norm_nonneg _))]
  exact F h.1 h.2
end Together

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
