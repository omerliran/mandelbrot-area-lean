module

public import MandelbrotArea.CubicShiftUniform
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
# Derivative floors and removal of the final visit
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

public lemma early (u : i ≤ j) : Moment.visits c k i x R ⊆ Moment.visits c k j x R := by
  intro n m
  exact mem_visits.mpr ⟨(mem_visits.mp m).1.trans u,(mem_visits.mp m).2⟩

public lemma decrement (u : i < j) (p : dist (Moment.point c k j) x ≤ R)
    (w : (Moment.visits c k j x R).card ≤ N+1) :
    (Moment.visits c k i x R).card ≤ N := by
  have e : Moment.visits c k i x R ⊂ Moment.visits c k j x R := by
    rw [Finset.ssubset_iff_of_subset (early u.le)]
    exact ⟨j,mem_visits.mpr ⟨le_rfl,p⟩,fun v ↦ u.not_ge (mem_visits.mp v).1⟩
  exact Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card e) w)

public lemma floor (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R) (N : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {k j : ℕ} {x : ℂ}, InfiniteReturns c →
      Shielded c k B → j ≤ k → ‖x‖ ≤ T → (Moment.visits c k j x R).card ≤ N →
      ∀ i ∈ Moment.visits c k j x (min 1 (R/2)), η ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨r,η,_,q,e,F⟩ := Ordered.prefix_floor b
    (show 1 ≤ T+1 by linarith) (half_pos p) N
  refine ⟨η,e,?_⟩
  intro c k j x s h l y w i v
  have u := (mem_visits.mp v).1
  have D : Moment.visits c k i (Moment.point c k i) (R/2) ⊆ Moment.visits c k j x R := by
    intro n z
    obtain ⟨L,E⟩ := mem_visits.mp z
    exact mem_visits.mpr ⟨L.trans u,(dist_triangle _ (Moment.point c k i) _).trans
      (by linarith only [E,(mem_visits.mp v).2.trans (min_le_right ..)])⟩
  exact (F s h (u.trans l) (post_size v y (min_le_left ..))
    ((Finset.card_le_card D).trans w)).2 _ (mem_visits.mpr
      ⟨u.trans l,(dist_self _).le.trans q.le⟩)
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
