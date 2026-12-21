module

public import MandelbrotArea.CubicGuardSeparation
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
# One strict-prefix moment controls the terminal derivative and all earlier moments of that order
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Shield

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}
  {α β w κ η B₀ : ℝ} {U : Set ℂ}

open Trimmed


open QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Surgery.FlightPressure.Chart.Plane
open Surgery.FlightPressure.Chart.Plane.Punctured.Moment
open Punctures.Contacts
variable {T θ ω : ℝ}

/-- A bounded moment on the strict prefix also controls the last term. -/
public theorem final_floor (b : 1 ≤ B) (k₀ : 1 ≤ K) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Gap.Shielded c k B →
      High.energy c k (N+1) ≤ K → δ ≤ ‖dyn c (k+1)‖ := by
  have p := one_pos.trans_le k₀
  obtain ⟨δ,y,U⟩ := Punctured.Moment.terminal b
    (show (0:ℝ) < (1/2)^(N+1)/K by positivity)
  refine ⟨δ,y,?_⟩
  intro c k s h E
  apply U s h
  intro i l m
  have e := norm_pos_iff.mpr (s.nonzero (i+1))
  have q := norm_pos_iff.mpr (s.no_center i)
  have a : 1/2 ≤ ‖critical k c‖/‖critical i c‖ := by
    rw [le_div_iff₀ q]
    linarith only [m]
  have F := (High.single l c (N+1)).trans E
  rw [High.atom,div_le_iff₀ e] at F
  exact (div_le_iff₀' p).mpr ((pow_le_pow_left₀ (by norm_num) a (N+1)).trans F)

public lemma prefix_bounds (h : Gap.Shielded c k B) (u : n ≤ k)
    (t : 1 ≤ T) (x : ‖critical n c‖ ≤ T*‖critical k c‖) (m : ℕ) :
    Gap.Shielded c n (T^2*B) ∧
    High.energy c n m ≤ T^m * High.energy c k m := by
  have q := one_pos.trans_le t
  constructor
  · intro j l z w
    have g := mul_le_mul_of_nonneg_left (h j (l.trans u) z w) (sq_nonneg T)
    rw [mul_assoc]
    exact (pow_le_pow_left₀ (norm_nonneg _) x 2).trans ((mul_pow ..).le.trans g)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (High.part c u m) (pow_nonneg q.le _))
  rw [Finset.mul_sum,High.energy]
  apply Finset.sum_le_sum
  intro i _
  rw [High.atom,High.atom,← mul_div_assoc,← mul_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right x (norm_nonneg _)) _) (norm_nonneg _)
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
