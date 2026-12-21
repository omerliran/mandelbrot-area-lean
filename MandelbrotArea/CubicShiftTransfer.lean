module

public import MandelbrotArea.CubicShiftDerivative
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
# Agreement of parameter responses at the same lag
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

public theorem transfer (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (p : Near 𝒰 c K₀ I J B T η) (q : Near 𝒰 c K₀ I U₀ B T 0)
    (r : Near 𝒰 c K₀ U₀ V₀ B T η)
    (d : ∀ᶠ v in (𝒰:Filter ι), J v-I v = V₀ v-U₀ v) :
    Tendsto (fun i ↦ proximity c (K₀ i) *
      ‖(rate c (V₀ i)-rate c (U₀ i))-(rate c (J i)-rate c (I i))‖)
        (𝒰:Filter ι) (𝓝 0) := by
  obtain ⟨G,A,X⟩ := scaled_rate s f b t e p
  obtain ⟨H,D,Y⟩ := scaled_rate s f b t e r
  have E : EqOn H G (ball 0 1) := by
    intro z m
    exact dist_eq_zero.mp (tendsto_nhds_unique ((D _ m).dist (A _ m))
      (same_limit s f b t e p q d m))
  have L := (Y.sub X).norm
  have O := mem_ball_self (x:=(0:ℂ)) one_pos
  rw [E.deriv isOpen_ball O,E O,sub_self,norm_zero] at L
  refine L.congr' (Eventually.of_forall fun i ↦ ?_)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (proximity_pos s.exceptional_mem.2 _).le]
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
