module

public import MandelbrotArea.CubicRepelUniform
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
# Counting visits and controlling both rates at an expanding collision
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Repel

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

public theorem count (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) (y : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ {c : ℂ} {k i j : ℕ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η d →
      (1+ε)*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ →
      (Moment.visits c k k (Moment.point c k i) d).card ≤ N := by
  obtain ⟨d,θ,v,u,w,F⟩ := strong_visits b t e y
  obtain ⟨N,G⟩ := Gap.RigidReturn.Sweep.count b (show 1 ≤ T+1 by linarith) w
  refine ⟨d,v,N,?_⟩
  intro c k i j s h J L
  apply G s h
  intro l m
  have P := post_size m J.bounded u
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))] at P
  exact ⟨(mem_visits.mp m).1,P,(F s h J L m).le⟩

/-- Both logarithmic derivatives vanish in the second return's units
when the lag expands by a fixed amount. -/
public theorem rates (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < ε) (y : 0 < η) (u : 0 < σ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ}, ‖critical k c‖ < d →
      Shielded c k B → Revisit c k i j T η d →
      (1+ε)*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ →
      Shift.cost c j i < σ ∧ Shift.cost c j j < σ := by
  obtain ⟨r,v,N,H⟩ := count b t e y
  obtain ⟨a,w,F⟩ := Shift.endpoint s f b t v N u
  refine ⟨min r a,lt_min v w,?_⟩
  intro k i j z h J L
  have P := H s h ⟨J.first,J.last,J.strong,J.bounded,J.next,J.gap.trans (min_le_left ..)⟩ L
  exact F (z.trans_le (min_le_right ..)) h J.first J.last J.bounded
    ((Finset.card_le_card (Shift.early J.last)).trans P)
    ((dist_self _).le.trans w.le) (J.gap.trans (min_le_right ..))
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
