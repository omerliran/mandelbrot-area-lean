module

public import MandelbrotArea.CubicWindowBeyond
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
# The bounds in the original orbit coordinates
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace WindowLaw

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


open Ordered Ordered.Flatness

/-- The old reference time and scale are retained. -/
@[expose] public def Past (c : ℂ) (k l : ℕ) (P : ℝ) :=
  ∀ n ≤ l, ∀ K : ℝ, 1 ≤ K → ‖Moment.point c k n‖ ≤ K →
    ‖velocity c n - velocity c k‖ ≤ P*(1+Real.log K) ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 → θ ≤ ‖dyn c (n+1)‖ →
      ‖rate c n‖ ≤ P*(1+Real.log K+Real.log (1/θ))

public lemma translate (s : InfiniteReturns c) (a : 1 ≤ A)
    (r : ‖critical k c‖ ≤ A*‖critical l c‖) (v : k ≤ l)
    (q : 0 < P) (h : Flatness.Bounds c l P) :
    Past c k l ((2+2*Real.log A)*P) := by
  have g := one_pos.trans_le a
  have d := Real.log_nonneg a
  have y := norm_pos_iff.mpr (s.no_center l)
  have U := (h k v A a (by rwa [Moment.point,norm_div,div_le_iff₀ y])).1
  intro n t K p u
  have W := one_pos.trans_le p
  have D := Real.log_nonneg p
  have X : ‖Moment.point c l n‖ ≤ K*A := by
    rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))] at u
    rw [Moment.point,norm_div,div_le_iff₀ y,mul_assoc]
    exact u.trans (mul_le_mul_of_nonneg_left r W.le)
  obtain ⟨I,J⟩ := h n t _ (one_le_mul_of_one_le_of_one_le p a) X
  rw [Real.log_mul W.ne' g.ne'] at I J
  constructor
  · apply (norm_sub_le_norm_sub_add_norm_sub (velocity c n) (velocity c l) (velocity c k)).trans
    rw [norm_sub_rev (velocity c l)]
    linarith only [I,U,show 0 ≤ P*Real.log K by positivity,
      show 0 ≤ P*Real.log K*Real.log A by positivity]
  intro θ e w i
  have V := Real.log_nonneg ((one_le_div e).mpr w)
  apply (J θ e w i).trans
  have Z : 0 ≤ (1+Real.log K+Real.log (1/θ)) := by positivity
  linarith only [show 0 ≤ P*(1+Real.log K+Real.log (1/θ)) by positivity,
    show 0 ≤ P*Real.log A by positivity,
    show 0 ≤ P*Real.log K*Real.log A by positivity,
    show 0 ≤ P*Real.log A*Real.log (1/θ) by positivity]
end WindowLaw

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
