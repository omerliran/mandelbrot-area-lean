module

public import MandelbrotArea.CubicShiftCluster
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
# Moving from a later return to the collision endpoint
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

@[expose] public def change (c : ℂ) (k j : ℕ) (x : ℂ) :=
  (critical k c/critical j c)*x

public lemma distance (s : InfiniteReturns c) (k j i : ℕ) (x : ℂ) :
    dist (Moment.point c j i) (change c k j x) =
      ‖critical k c‖/‖critical j c‖ * dist (Moment.point c k i) x := by
  have A : Moment.point c j i = critical k c/critical j c * Moment.point c k i := by
    rw [Moment.point,Moment.point]
    have b := s.no_center j
    have a := s.no_center k
    field_simp
  rw [A,change,dist_eq_norm,← mul_sub,norm_mul,norm_div,dist_eq_norm]

public lemma rescale_count (s : InfiniteReturns c)
    (t : 0 < T) (g : ‖critical j c‖ ≤ T*‖critical k c‖) :
    Moment.visits c j j (change c k j x) (R/T) ⊆ Moment.visits c k j x R := by
  intro i y
  obtain ⟨l,v⟩ := mem_visits.mp y
  rw [distance s] at v
  refine mem_visits.mpr ⟨l,?_⟩
  have P := norm_pos_iff.mpr (s.no_center j)
  have A : 1/T ≤ ‖critical k c‖/‖critical j c‖ := by
    rw [div_le_div_iff₀ t P,one_mul,mul_comm]
    exact g
  have W := (mul_le_mul_of_nonneg_right A dist_nonneg).trans v
  rwa [one_div,inv_mul_eq_div,div_le_div_iff_of_pos_right t] at W

public lemma factor (s : InfiniteReturns c) (a : 0 < α)
    (d : α*‖critical k c‖ ≤ ‖critical j c‖) (g : ‖x‖ ≤ T) :
    ‖change c k j x‖ ≤ T/α ∧
      ∀ {i : ℕ}, dist (Moment.point c k i) x ≤ r*α →
        dist (Moment.point c j i) (change c k j x) ≤ r := by
  have Y := norm_pos_iff.mpr (s.no_center j)
  have E : ‖critical k c‖/‖critical j c‖ ≤ 1/α := by
    rw [div_le_div_iff₀ Y a,one_mul,mul_comm]
    exact d
  have H {m n : ℝ} (z : 0 ≤ m) (w : m ≤ n) :
      ‖critical k c‖/‖critical j c‖*m ≤ n/α := by
    rw [show n/α = 1/α*n by ring]
    exact mul_le_mul E w z (by positivity)
  constructor
  · rw [change,norm_mul,norm_div]
    exact H (norm_nonneg _) g
  intro i l
  rw [distance s]
  exact (H dist_nonneg l).trans_eq (mul_div_cancel_right₀ r a.ne')
end Shift

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
