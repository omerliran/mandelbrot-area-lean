module

public import MandelbrotArea.CubicShiftInterior
public import MandelbrotArea.RimReturnGapNearMultiple
public import MandelbrotArea.RimReturnGapNearCycle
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
# The multipliers of any two periods at a common point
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

public lemma iterate_multiplier (w : (quad c)^[q] x = x) (n : ℕ) :
    mulAt c x (n*q) = mulAt c x q ^ n := by
  induction n with
  | zero => simp [mulAt,orbit]
  | succ n e =>
    rw [Nat.succ_mul,NeutralCycle.weight_add]
    have P : Periods.point c x q = x := w
    rw [P,e,pow_succ]

public theorem common (s : InfiniteReturns c)
    (a : (quad c)^[q] x = x) (p : 0 < q) (b : (quad c)^[h] x = x) (l : h ≤ M₀*q) :
    ‖mulAt c x h‖ ≤ ‖mulAt c x q‖^M₀ := by
  have v := (all_repelling s p a).le
  apply le_of_pow_le_pow_left₀ p.ne' (by positivity)
  rw [← norm_pow,← iterate_multiplier b,Nat.mul_comm,iterate_multiplier a,norm_pow,← pow_mul]
  exact pow_le_pow_right₀ v l

public lemma fix_image (a : (quad c)^[h] x = x) (q : ℕ) :
    (quad c)^[h] ((quad c)^[q] x) = (quad c)^[q] x := by
  rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,a]
end Repel

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
