module

public import MandelbrotArea.CubicCarveWindow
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
# The first return with bounded exit derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Trimmed

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}


/-- The early visits tested here may have arbitrarily small radii if
their exit derivatives exceed the absolute threshold. -/
public theorem rate (d : Carve.Budget C) {θ : ℝ} (s : Rate.Safe c (n+1) θ)
    (u : 0 < m) (l : m ≤ n+1)
    (t : ∀ j : ℕ, j+1 < m → ‖critical j c‖ < 16384*‖critical n c‖ →
      65536*limit C < ‖dyn c (j+1)‖) :
    share m (n+1)^OrbitPower.exponent ≤ 256*Rate.speed c θ (n+1) :=
  OrbitPower.delay_rate s (window d (norm_pos_iff.mpr s.avoids) s.pos s.one t)
    (sq_pos_of_pos (norm_pos_iff.mpr s.avoids)) u l (Gap.square_distance c n).le

public theorem returns (d : Carve.Budget C) (s : NoShort c (n+1))
    (u : 0 < m) (l : m ≤ n+1)
    (t : ∀ j : ℕ, j+1 < m → ‖critical j c‖ < 16384*‖critical n c‖ →
      65536*limit C < ‖dyn c (j+1)‖) :
    share m (n+1)^OrbitPower.exponent ≤ 256*‖dyn c (n+1)‖ := by
  simpa only [Rate.speed_one] using rate d (Rate.safe_one s) u l t

/-- The radius and derivative thresholds are independent of the
fraction of the orbit and of the parameter. -/
public theorem fraction (d : Carve.Budget C) (s : NoShort c (n+1)) (u : 0 < m)
    (b : 256*(m:ℝ)^OrbitPower.exponent*‖dyn c (n+1)‖ < 1) :
    ∃ i : ℕ, m*(i+1) < n+1 ∧ ‖critical i c‖ < 16384*‖critical n c‖ ∧
      ‖dyn c (i+1)‖ ≤ 65536*limit C := by
  classical
  have H : 1 ≤ limit C := by unfold limit; linarith only [d.1]
  have M := Real.one_le_rpow (show (1:ℝ) ≤ m by exact_mod_cast u) OrbitPower.exponent_pos.le
  have w : ‖critical n c‖ < 16384*‖critical n c‖ ∧
      ‖dyn c (n+1)‖ ≤ 65536*limit C := by
    refine ⟨by linarith only [radius_pos s],?_⟩
    linarith only [b,H,norm_nonneg (dyn c (n+1)),
      mul_le_mul_of_nonneg_right M (norm_nonneg (dyn c (n+1)))]
  have W : ∃ i, ‖critical i c‖ < 16384*‖critical n c‖ ∧
      ‖dyn c (i+1)‖ ≤ 65536*limit C := ⟨n,w⟩
  let i := Nat.find W
  have L : i ≤ n := Nat.find_min' W w
  refine ⟨i,?_,Nat.find_spec W⟩
  have G := returns d s (Nat.succ_pos i) (Nat.succ_le_succ L)
    (fun j y z ↦ lt_of_not_ge fun w ↦ Nat.find_min W (by omega : j < i) ⟨z,w⟩)
  by_contra! h
  have V : 1 ≤ share (i+1) (n+1)*(m:ℝ) := by
    rw [share,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast h
  have J := Real.one_le_rpow V OrbitPower.exponent_pos.le
  rw [Real.mul_rpow (share_pos (Nat.succ_pos _) (Nat.succ_pos _)).le (by positivity)] at J
  linarith only [J,b,mul_le_mul_of_nonneg_right G
    (Real.rpow_nonneg (Nat.cast_nonneg m) OrbitPower.exponent)]
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
