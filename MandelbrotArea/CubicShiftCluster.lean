module

public import MandelbrotArea.CubicShiftTriple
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
# Both rates at every collision in a bounded cluster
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

public theorem bounded_count (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R) (N : ℕ) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ Small c B T R N ε d := by
  induction N generalizing ε with
  | zero =>
    obtain ⟨d,P,E⟩ := two s f b t p u
    exact ⟨d,P,fun h g l k y w a b ↦ E h g l k y (w.trans (by decide)) a b⟩
  | succ N ih =>
    obtain ⟨δ,q,E⟩ := ih (show 0 < ε/4 by positivity)
    obtain ⟨d,P,F⟩ := triple s f b t p u q E
    obtain ⟨r,Q,H⟩ := two s f b t P u
    refine ⟨min d r,lt_min P Q,?_⟩
    intro k i j x h g l m y w a z
    by_cases C : (Moment.visits c k j x d).card ≤ 2
    · exact H (h.trans_le (min_le_right ..)) g l m y C (a.trans (min_le_right ..))
        (z.trans (min_le_right ..))
    have A : ∃ n ∈ Moment.visits c k j x d, n ≠ i ∧ n ≠ j := by
      by_contra! M
      apply C
      have L : Moment.visits c k j x d ⊆ {i,j} := by
        intro n e
        by_cases B₁ : n = i
        · simp [B₁]
        simp [M n e B₁]
      exact (Finset.card_le_card L).trans (by simp [l.ne])
    obtain ⟨n,O,D,G⟩ := A
    have v := (mem_visits.mp O).1.lt_of_ne G
    have o := h.trans_le (min_le_left ..)
    have J := z.trans (min_le_left ..)
    have I := a.trans (min_le_left ..)
    have Z := (mem_visits.mp O).2
    rcases D.lt_or_gt with L|L
    · exact (F o g L l m y w Z I J).2
    have X := F o g L v m y w I Z J
    exact ⟨X.1,X.2.2⟩
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
