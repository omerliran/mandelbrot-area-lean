module

public import MandelbrotArea.CubicCarveReturn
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
# Short gaps force visits with bounded derivative in the initial interval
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


variable {b t₀ : ℕ} {T : ℝ}

/-- A short gap between visits at comparable scale forces a
comparable visit with bounded derivative in the initial interval. -/
public theorem pair (b : ℕ) (p : 0 < b) (k : 1 ≤ K) (q : 1 ≤ T) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ {c : ℂ} {i n t : ℕ}, c ∉ attracting →
      i < n → n+1 ≤ b*t → n-i ≤ t → ‖dyn c (n+1)‖ ≤ K →
      ‖critical i c‖ ≤ T*‖critical n c‖ →
      ∃ j < t, ‖critical j c‖ ≤ U*‖critical n c‖ ∧ ‖dyn c (j+1)‖ ≤ U := by
  classical
  obtain ⟨C,d⟩ := Carve.budget
  let A := 256*(b:ℝ)^OrbitPower.exponent*K
  have H : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow (by exact_mod_cast p) OrbitPower.exponent_pos.le)) k
  let U := max (max (16384*T) (65536*limit C))
    (max (2048*A*T^2) (8192*A^2*T^2*limit C))
  refine ⟨U,(show 1 ≤ 16384*T by linarith only [q]).trans
    ((le_max_left ..).trans (le_max_left ..)),?_⟩
  intro c i n t s l v e r y
  let I := (Finset.range n).filter (fun j ↦ ‖critical j c‖ ≤ T*‖critical n c‖)
  have a : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,y⟩
  let h := I.max' ⟨i,a⟩
  have W : i ≤ h := I.le_max' i a
  obtain ⟨w,z⟩ := Finset.mem_filter.mp (show h ∈ I from I.max'_mem ⟨i,a⟩)
  have L := Finset.mem_range.mp w
  by_cases B : 256*(b:ℝ)^OrbitPower.exponent*‖dyn c (h+1)‖ < 1
  · obtain ⟨j,f,g,o⟩ := fraction d (no_short_of_out s _) p B
    have J : j < t := lt_of_not_ge fun u ↦
      (show b*(j+1) < b*t by omega).not_ge (Nat.mul_le_mul_left b (by omega))
    refine ⟨j,J,?_,o.trans ((le_max_right ..).trans (le_max_left ..))⟩
    have u : 16384*T ≤ U := (le_max_left ..).trans (le_max_left ..)
    linarith only [g,z,mul_le_mul_of_nonneg_right u (norm_nonneg (critical n c))]
  have D : ‖dyn c (n+1)‖ ≤ A * ‖dyn c (h+1)‖ := by
    unfold A
    linarith only [r,mul_le_mul_of_nonneg_left (le_of_not_gt B) (zero_le_one.trans k)]
  have X : dist (critical (h+1) c) c ≤ T^2 * dist (critical (n+1) c) c := by
    rw [Gap.square_distance,Gap.square_distance,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) z _
  have V : ∀ j, h+1 < j → j < n+1 →
      T^2 * dist (critical (n+1) c) c ≤ dist (critical j c) c := by
    rintro (_|j) u F
    · omega
    rw [Gap.square_distance,Gap.square_distance,← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans q) (norm_nonneg _))
    exact le_of_not_gt fun Y ↦ (show h < j by omega).not_ge
      (I.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Y.le⟩))
  obtain ⟨j,J,P,_,Q⟩ := segment d (Rate.safe_one (no_short_of_out s _))
    (by omega : h+1 < n+1) H (one_le_pow₀ q) X V D
  exact ⟨j,by omega,P.le.trans (mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans (le_max_right ..)) (norm_nonneg _)),
    Q.le.trans ((le_max_right ..).trans (le_max_right ..))⟩
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
