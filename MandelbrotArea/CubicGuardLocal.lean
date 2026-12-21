module

public import MandelbrotArea.CubicGuardSelect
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
# A power law for earlier inverse derivatives at a record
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


/-- Power law from the time of first bounded return to each
relative disk. No lower bound outside the disk is needed. -/
public theorem reciprocal (d : Carve.Budget C) (b : 65536*limit C ≤ K)
    (s : InfiniteReturns c) (h : Chosen c K q n) (l : i ≤ n)
    (p : 1 ≤ t) (v : ‖critical i c‖ ≤ t*‖critical n c‖) :
    ‖dyn c (i+1)‖⁻¹ ≤ 256 * (16384*t)^((q:ℝ)*OrbitPower.exponent) := by
  have a := norm_pos_iff.mpr (s.no_center n)
  have E := norm_pos_iff.mpr (no_short s (i+1)).nonzero
  have u := OrbitPower.exponent_pos
  have t₀ := zero_lt_one.trans_le p
  rw [inv_le_iff_one_le_mul₀ E]
  by_cases e : ‖dyn c (i+1)‖ ≤ K
  · obtain ⟨j,y,Y,W⟩ := chosen_share d b s h l e
    have M : 16384*‖critical i c‖/‖critical n c‖ ≤ 16384*t := by
      rw [div_le_iff₀ a]
      linarith only [v]
    have f := (share_pos (Nat.succ_pos j) (Nat.succ_pos i)).le
    have G := W.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) M q) f)
    have Z := Real.one_le_rpow G u.le
    rw [Real.mul_rpow f (by positivity)] at Z
    rw [Real.rpow_natCast_mul (show 0 ≤ 16384*t by positivity)]
    exact Z.trans ((mul_le_mul_of_nonneg_right Y
      (Real.rpow_nonneg (by positivity) _)).trans_eq (by ring))
  have R := Real.one_le_rpow (show 1 ≤ 16384*t by linarith only [p])
    (show 0 ≤ (q:ℝ)*OrbitPower.exponent by positivity)
  have H : 1 ≤ K := by unfold limit at b; linarith only [b,d.1]
  linarith only [H,lt_of_not_ge e,mul_le_mul_of_nonneg_left R E.le]

public theorem floor (d : Carve.Budget C) (b : 65536*limit C ≤ K) (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Chosen c K q n →
      ∀ j ≤ n, ‖critical j c‖ ≤ 2048*‖critical n c‖ → δ ≤ ‖dyn c (j+1)‖ := by
  refine ⟨(256*((16384:ℝ)*2048)^((q:ℝ)*OrbitPower.exponent))⁻¹,by positivity,?_⟩
  intro c n s h j l v
  have g := reciprocal d b s h l (by norm_num : (1:ℝ) ≤ 2048) v
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le
    (inv_pos.mpr (norm_pos_iff.mpr (no_short s (j+1)).nonzero)) g
end Shield

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
