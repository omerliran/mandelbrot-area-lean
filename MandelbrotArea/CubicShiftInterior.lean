module

public import MandelbrotArea.CubicShiftEndpoint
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
# A strong interior visit or only a prior count suffices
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
open Surgery.FlightWindow
open Punctured
variable {N : ℕ} {d μ : ℝ}

/-- One sufficiently strong interior visit replaces all assumptions
on return speed, weighted energies and visit counts. -/
public theorem interior (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (m : ℕ) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j l : ℕ}, ‖critical k c‖ < d → Shielded c k B →
      i < j → j ≤ k → ‖Moment.point c k l‖ ≤ T →
      (m+1)*(l+1) ≤ m*(k+1) → η ≤ ‖dyn c (l+1)‖ →
      dist (Moment.point c k i) (Moment.point c k l) ≤ d →
      dist (Moment.point c k j) (Moment.point c k l) ≤ d →
      cost c j i < ε ∧ cost c j j < ε := by
  obtain ⟨R,_,N,p,_,F⟩ := local_count b t e m
  obtain ⟨d,q,G⟩ := endpoint s f b t p N u
  refine ⟨d,q,?_⟩
  intro k i j l h g v w X L D Y Z
  exact G h g v w X (F s g w (Surgery.FlightInterior.Interior.of_mul L) D X).1 Y Z

public theorem prior_count (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R) (N : ℕ) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j l : ℕ}, ‖critical k c‖ < d → Shielded c k B →
      i < j → j ≤ k → l ≤ k → ‖Moment.point c k l‖ ≤ T →
      (Moment.visits c k l (Moment.point c k l) R).card ≤ N →
      dist (Moment.point c k i) (Moment.point c k l) ≤ d →
      dist (Moment.point c k j) (Moment.point c k l) ≤ d →
      cost c j i < ε ∧ cost c j j < ε := by
  obtain ⟨r,_,J,P,_,F⟩ := Ordered.prefix_floor b t p N
  obtain ⟨d,q,G⟩ := endpoint s f b t P J u
  refine ⟨d,q,?_⟩
  intro k i j l h g v w a X L Y Z
  exact G h g v w X ((Finset.card_le_card (early w)).trans (F s g a X L).1) Y Z
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
