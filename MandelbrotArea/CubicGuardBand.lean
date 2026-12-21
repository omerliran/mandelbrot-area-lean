module

public import MandelbrotArea.CubicGuardPrefix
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
# Uniform control at every later visit of comparable size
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

/-- A collision forces a small logarithmic derivative at every later
visit to the same band, using each later visit's own center distance. -/
public theorem quiet (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (N : ℕ) (k₀ : 1 ≤ K) (a₀ : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k i j n : ℕ}, ‖critical k c‖ < ε → Gap.Shielded c k B →
      High.energy c k (N+1) ≤ K → i < j → j ≤ n → n ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical n c‖ ≤ T*‖critical k c‖ →
      dist (critical j c) (critical i c) ≤ ε*‖critical k c‖ →
      proximity c n * ‖rate c n‖ < η := by
  have P := one_pos.trans_le t
  have G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b
  have W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=N+1)) k₀
  obtain ⟨α,d,e,F⟩ := Gap.RigidReturn.Extension.base b
  have g : 1 ≤ T/α := (one_le_div d).mpr (e.trans t)
  obtain ⟨δ,q,U⟩ := final_floor G W N
  obtain ⟨r,a,J⟩ := separation s f G g q N W a₀
  let ε := min (r/T) (r*α)
  refine ⟨ε,lt_min (div_pos a P) (mul_pos a d),?_⟩
  intro k i j n H S E l m o X Y Z
  obtain ⟨A,D⟩ := prefix_bounds S o t Y (N+1)
  have M := D.trans (mul_le_mul_of_nonneg_left E (pow_nonneg P.le _))
  have v := (F s.exceptional_mem.2 S).earlier n o
  refine J (Y.trans_lt ((lt_div_iff₀' P).mp (H.trans_le (min_le_left ..)))) A
    (U s A M) M l m (X.trans ?_) (Z.trans ?_)
  · exact (show T*‖critical k c‖ = T/α*(α*‖critical k c‖) by field_simp).le.trans
      (mul_le_mul_of_nonneg_left v (by positivity))
  have z := mul_le_mul_of_nonneg_right (show ε ≤ r*α from min_le_right ..)
    (norm_nonneg (critical k c))
  rw [mul_assoc] at z
  exact z.trans (mul_le_mul_of_nonneg_left v a.le)
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
