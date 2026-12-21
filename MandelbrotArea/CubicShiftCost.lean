module

public import MandelbrotArea.CubicShiftCounting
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
# Combining the four logarithmic derivative bounds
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

@[expose] public def cost (c : ℂ) (k i : ℕ) := proximity c k * ‖rate c i‖

public lemma add_cost (s : InfiniteReturns c)
    (A : cost c k i < ε/4) (C : cost c k j < ε/4) (D : cost c k l < ε/4)
    (E : proximity c k * ‖(rate c n-rate c l)-(rate c j-rate c i)‖ < ε/4) :
    cost c k n < ε := by
  let d := (rate c n-rate c l)-(rate c j-rate c i)
  have a : rate c n = d + (rate c j-rate c i) + rate c l := by
    unfold d
    abel
  have H : ‖rate c n‖ ≤ ‖d‖ + (‖rate c j‖ + ‖rate c i‖) + ‖rate c l‖ := by
    calc
      _ = ‖d+(rate c j-rate c i)+rate c l‖ := congrArg norm a
      _ ≤ _ := (norm_add_le ..).trans (add_le_add_left ((norm_add_le ..).trans
        (add_le_add_right (norm_sub_le ..) _)) _)
  have Q := mul_le_mul_of_nonneg_left H (proximity_pos s.exceptional_mem.2 k).le
  unfold cost at A C D ⊢
  unfold d at Q
  linarith only [A,C,D,E,Q]

public lemma close_pair (u : i < j) (l : m ≤ k)
    (w : i ∈ Moment.visits c k m x r) (z : j ∈ Moment.visits c k m x r)
    (y : ‖x‖ ≤ T) (p : r ≤ 1) (q : 2*r ≤ d) (v : η ≤ ‖dyn c (i+1)‖) :
    Revisit c k i j (T+1) η d :=
  ⟨u,(mem_visits.mp z).1.trans l,v,post_size w y p,post_size z y p,
    (dist_triangle_right _ _ x).trans
      (by linarith only [q,(mem_visits.mp w).2,(mem_visits.mp z).2])⟩
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
