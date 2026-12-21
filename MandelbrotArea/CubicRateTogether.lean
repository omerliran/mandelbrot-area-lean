module

public import MandelbrotArea.CubicRateSlow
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
# The difference estimate without a multiplier hypothesis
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

public theorem together (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ}, ‖critical k c‖ < d →
      Shielded c k B → Revisit c k i j T η d →
      proximity c k*‖rate c j-rate c i‖ < ε := by
  obtain ⟨a,p,H⟩ := slow s f b t e u
  obtain ⟨r,q,F⟩ := Repel.rates s f b t p e (half_pos u)
  refine ⟨min a r,lt_min p q,?_⟩
  intro k i j z h J
  rcases le_total ‖dyn c (j+1)‖ ((1+a)*‖dyn c (i+1)‖) with W | W
  · exact H h { J with gap := J.gap.trans (min_le_left ..) } W
  obtain ⟨X,Y⟩ := F (z.trans_le (min_le_right ..)) h
    (show Revisit c k i j T η r from { J with gap := J.gap.trans (min_le_right ..) }) W
  unfold Shift.cost at X Y
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (proximity_mono c J.last) (norm_nonneg _))
  linarith only [X,Y,mul_le_mul_of_nonneg_left (norm_sub_le (rate c j) (rate c i))
    (proximity_pos s.exceptional_mem.2 j).le]
end Together

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
